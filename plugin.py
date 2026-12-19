# -*- coding: utf-8 -*-
"""川泽步进插件（接口 1.1）：事故排放 / 突发水污染应急情景（v2.0.1）。

作者：金金金金周　｜　反馈：jinjinjinjinzhou@foxmail.com　｜　许可：见随包 LICENSE.md

v2.0.0 在 v1.1.1 全部参数、结果键保留的基础上迭代（详见随包 README 版本记录）：
  1. 数值：一级衰减由显式欧拉改为指数解析步 c_post = c * exp(-k*dt)，仍以 rate 动作
     表达（先衰减、后叠加源项）；事故河段单步换水率 |Q|*dt/vol 过大时给出诊断警告；
  2. 可信度：超标范围触顶（上/下游边界）警告、模拟时段不足/污染团未过境警告、
     源强速率上限截断警告、质量账补「超存档未模拟投放量」「质量守恒残差」；
  3. 应急表征：最大超标河长/最大预警河长/最大超标距离补时刻；临界时刻补「自排放开始」
     偏移；断面补质心时刻、峰值滞后、下泄/上溯累计通过质量、扣除背景的事故增量通过质量；
     事故河段最大超标距离分解为上游侧/下游侧；控制断面首超预警、首超阈值相对末端断面的延迟；
  4. 配置体验：生效/未生效参数清单、配置指纹（版本+全部参数 SHA-256 前 12 位）；
  5. 模型可选能力（默认关闭，不改变默认结果口径）：控制断面浓度线性插值并列输出、
     温度校正 k(T)=k_ref*theta^(T-T_ref)、两段式源强（前期 tau 小时全量、后期按倍数）、
     时空矩阵导出；
  6. 图表：末端/控制断面浓度过程线叠加阈值参考线（仅单污染物时）、超标河长图并入
     预警河长；嵌套结果新增「报告摘录」文本。

边界（与 v1.1.1 相同）
--------------------
* 只算污染物浓度场，不改水流；事故废水的水量冲击不在本插件范围内。
* 不内置任何标准限值，阈值须由用户按受纳水体类别、执行标准与特征污染物自填。
* 默认参数只是演示值，不是任何项目的源强。
* 断面浓度默认仍取所在计算段浓度（段均值），不插值到桩号；通量按所在计算段
  |Q|×C 估算；超标河长与最大超标距离只统计事故河段，下游河段看控制断面。
"""
import bisect
import hashlib
import json
import math

from devkit import Plugin, chart_profile, chart_series

VERSION = '2.0.1'
VAR_NAMES = ('事故污染物', '事故污染物2', '事故污染物3')
SEC_PER_DAY = 86400.0
MAX_RATE = 1000.0           # 公开契约 RATE_LIMIT：单个 rate 绝对值上限（单位/秒）
FLUSH_WARN = 0.5            # 事故河段单步换水率 |Q|·dt/V 超过该值给出诊断警告
TAIL_FRAC_WARN = 0.05       # 末端末时刻浓度 / 峰值 超过该比例视为污染团未完全过境
MAX_FIELD_FRAMES = 1200     # 时空矩阵最多保留的帧数（超出时等间隔抽稀）

# 与 plugin.json 的 config_schema 默认值保持一致；界面传参缺失时兜底。
DEFAULTS = {
    'reach_no': 1.0,
    'chainage_m': 0.0,
    'q_acc': 0.5,
    'c_acc': 100.0,
    't_start_h': 0.0,
    'duration_h': 0.5,
    'k_decay_d': 0.0,
    'threshold_mg_l': 0.0,
    'sec1_reach_no': 0.0,
    'sec1_chainage_m': 0.0,
    'sec2_reach_no': 0.0,
    'sec2_chainage_m': 0.0,
    'sec3_reach_no': 0.0,
    'sec3_chainage_m': 0.0,
    # ---- v1.1.0 新增
    'warn_threshold_mg_l': 0.0,
    'n_pollutants': 1.0,
    'q_acc2': 0.5,
    'c_acc2': 100.0,
    'k_decay_d2': 0.0,
    'warn_threshold_mg_l2': 0.0,
    'threshold_mg_l2': 0.0,
    'q_acc3': 0.5,
    'c_acc3': 100.0,
    'k_decay_d3': 0.0,
    'warn_threshold_mg_l3': 0.0,
    'threshold_mg_l3': 0.0,
    # ---- v2.0.0 新增（默认均不改变既有口径）
    'interp_section': 0.0,      # 1 = 控制断面浓度线性插值并列输出
    'temp_corr': 0.0,           # 1 = 启用温度校正
    'temp_c': 20.0,             # 校正水温 ℃
    'temp_theta': 1.0,          # 温度系数 θ（k(T)=k_ref·θ^(T−T_ref)）
    'temp_ref_c': 20.0,         # 参考温度 ℃
    'stage_tau_h': 0.0,         # 两段式源强：前期时长 h（0 表示不启用）
    'stage_ratio': 1.0,         # 两段式源强：后期倍数（0~1）
    'export_field': 0.0,        # 1 = 导出事故河段时空矩阵
}


class ConfigError(ValueError):
    """用户参数不合法，给出可以直接看懂的中文原因。"""


def _r(x, nd=4):
    """四舍五入并把 -0.0 规整为 0.0，保证 JSON 输出干净。"""
    return round(float(x), nd) + 0.0


def _segment_of(chainage, x, ns):
    """桩号落在哪一计算段：chainage[k] <= x < chainage[k+1]；河段末端归末段。"""
    if x >= chainage[-1] - 1e-9:
        return ns - 1
    k = bisect.bisect_right(chainage, x + 1e-9) - 1
    return min(max(k, 0), ns - 1)


def _interp_at(x, centers, vals):
    """把段中心浓度线性插值到桩号 x（超出最外侧段中心时取端点段值，不外推）。"""
    m = min(len(centers), len(vals)) if vals else 0
    if m <= 0:
        return 0.0
    if m == 1 or x <= centers[0]:
        return float(vals[0])
    if x >= centers[m - 1]:
        return float(vals[m - 1])
    k = bisect.bisect_right(centers, x) - 1
    k = min(max(k, 0), m - 2)
    x0, x1 = centers[k], centers[k + 1]
    if x1 - x0 <= 1e-12:
        return float(vals[k])
    w = (x - x0) / (x1 - x0)
    return float(vals[k]) * (1.0 - w) + float(vals[k + 1]) * w


class AccidentSpill(Plugin):
    """事故排放应急情景（接口 1.1，自带变量 + rate 动作；v2.0.0）。"""

    def __init__(self, config=None):
        super().__init__(config)
        self._reset()

    # ------------------------------------------------------------------ 生命周期
    def _reset(self):
        self.error = None
        self.warnings = []
        self.internal_errors = []
        self.ready = False
        self.monitors = []
        self.polls = []
        self.n_pollutants = 0
        self.times = []
        self.dts = []
        self.series = []            # [污染物序号][断面key] -> 浓度过程（默认口径）
        self.q_series = {}          # 断面key -> 带符号流量 Q 过程
        self.flux_series = []       # [污染物序号][断面key] -> |通量|过程 kg/s
        self.flux_down = []         # [污染物序号][断面key] -> 下泄(Q>0)通量过程 kg/s
        self.flux_up = []           # [污染物序号][断面key] -> 上溯(Q<0)通量过程 kg/s
        self.inc_flux = []          # [污染物序号][断面key] -> 扣除背景的事故增量通量过程 kg/s
        self.bg0 = []               # [污染物序号][断面key] -> 首帧断面浓度（背景）mg/L
        self.bg_t0 = 0.0            # 首帧时刻 h
        self.interp_series = []     # [污染物序号][断面key] -> 线性插值浓度过程（可选）
        self.interp_q = {}          # 断面key -> 插值后的 |Q| 过程
        self.peak_along = []
        self.last_post = []
        self.last_t = None
        self.exceed_len_hist = []
        self.warn_len_hist = []
        self.max_exceed_len = []
        self.max_warn_len = []
        self.max_exceed_dist = []
        self.t_max_exceed_len = []
        self.t_max_warn_len = []
        self.t_max_exceed_dist = []
        self.dist_up = []
        self.dist_down = []
        self.touch_up = []
        self.touch_down = []
        self.st_frames = []         # 时空矩阵帧（可选）：[(t_h, [各污染物事故河段浓度])]
        self.n_react = 0
        self.n_rate_actions = 0
        self._warned_q = False
        self._warned_flush = False
        self.sec_enabled = set()
        self.span_h = 0.0
        self.cfg_raw = {}
        self.fp = ''
        self.t_start_h = 0.0
        self.duration_h = 0.0
        self.stage_tau_h = 0.0
        self.stage_ratio = 1.0
        self.stage_on = False
        self.interp_flag = 0
        self.temp_flag = 0
        self.temp_theta = 1.0
        self.temp_ref_c = 20.0
        self.temp_c = 20.0
        self.export_flag = 0
        self.param_eff = []
        self.param_ign = []

    def on_attach(self, network):
        super().on_attach(network)
        self._reset()
        try:
            self._setup(network or {})
            self.ready = True
        except ConfigError as exc:
            self.error = str(exc)
        except Exception as exc:                                # noqa: BLE001
            # 任何未预料的结构问题都不让宿主在安装检查/开始计算时抛错
            self.error = '初始化失败（流场河网描述异常）：%s: %s' % (type(exc).__name__, exc)

    def _prefix(self, pi):
        p = self.polls[pi]
        return '' if pi == 0 else '%s（%s）' % (p['label'], p['var'])

    def _planned_mass_kg(self, p):
        """设定源强总量 kg（含两段式源强的等效全量时长）。"""
        dur = self.duration_h
        if self.stage_on:
            head = min(self.stage_tau_h, dur)
            tail = dur - head
            eq = head + tail * self.stage_ratio
        else:
            eq = dur
        return p['q_acc'] * p['c_acc'] * eq * 3600.0 / 1000.0

    def _setup(self, network):
        reaches = list(network.get('reaches') or [])
        if not reaches:
            raise ConfigError('河网描述里没有河段，无法布置事故源。')
        cfg = dict(DEFAULTS)
        cfg.update(self.config or {})
        self.cfg_raw = cfg

        def num(key, label):
            try:
                v = float(cfg.get(key))
            except (TypeError, ValueError):
                raise ConfigError('%s（%s）不是数值：%r' % (label, key, cfg.get(key)))
            if not math.isfinite(v):
                raise ConfigError('%s（%s）不是有限数。' % (label, key))
            return v

        def integer(v, label):
            if abs(v - round(v)) > 1e-6:
                raise ConfigError('%s必须是整数，收到 %g。' % (label, v))
            return int(round(v))

        def flag(key, label):
            v = integer(num(key, label), label)
            if v not in (0, 1):
                raise ConfigError('%s（%s）只能填 0 或 1，收到 %d。' % (label, key, v))
            return v

        # ---- 事故源位置与公共时段（三种污染物共用）
        self.acc_no = integer(num('reach_no', '事故河段序号'), '事故河段序号')
        if self.acc_no < 1 or self.acc_no > len(reaches):
            raise ConfigError('事故河段序号 %d 超出范围：本流场共 %d 条河段（按河段顺序从 1 编号）。'
                              % (self.acc_no, len(reaches)))
        r_acc = reaches[self.acc_no - 1]
        self.acc_reach = r_acc['name']
        self.acc_length = float(r_acc['length_m'])
        self.chainage_m = num('chainage_m', '事故排放点桩号')
        if self.chainage_m < -1e-6 or self.chainage_m > self.acc_length + 1e-6:
            raise ConfigError('事故排放点桩号 %.1f m 超出河段「%s」长度 %.1f m 的范围。'
                              % (self.chainage_m, self.acc_reach, self.acc_length))
        self.chainage_m = min(max(self.chainage_m, 0.0), self.acc_length)
        self.t_start_h = num('t_start_h', '事故发生时刻')
        if self.t_start_h < 0:
            raise ConfigError('事故发生时刻 t_start_h 不能为负（自流场 0 时刻起算）。')
        self.duration_h = num('duration_h', '排放持续时间')
        if self.duration_h <= 0:
            raise ConfigError('排放持续时间 duration_h 必须大于 0 h。')

        # ---- v2.0.0 可选能力开关
        self.interp_flag = flag('interp_section', '控制断面线性插值开关')
        self.temp_flag = flag('temp_corr', '温度校正开关')
        self.temp_theta = num('temp_theta', '温度校正系数 theta')
        self.temp_ref_c = num('temp_ref_c', '温度校正参考温度')
        self.temp_c = num('temp_c', '校正水温')
        if self.temp_flag:
            # 温度校正的取值只在开关打开时校验；关闭时这些参数不参与计算（见「未生效或忽略参数」）
            if self.temp_theta <= 0:
                raise ConfigError('温度校正系数 theta（temp_theta）必须大于 0（常用 1.02~1.10）。')
            if self.temp_ref_c < -50 or self.temp_ref_c > 100:
                raise ConfigError('温度校正参考温度（temp_ref_c）应在 -50~100 ℃ 之间。')
            if self.temp_c < -50 or self.temp_c > 100:
                raise ConfigError('校正水温（temp_c）应在 -50~100 ℃ 之间。')
        self.export_flag = flag('export_field', '时空矩阵导出开关')
        self.stage_tau_h = num('stage_tau_h', '两段式源强前期时长')
        if self.stage_tau_h < 0:
            raise ConfigError('两段式源强前期时长 stage_tau_h 不能为负（0 表示不启用两段式）。')
        self.stage_ratio = num('stage_ratio', '两段式源强后期流量倍数')
        if self.stage_ratio < 0 or self.stage_ratio > 1:
            raise ConfigError('两段式源强后期倍数 stage_ratio 应在 0~1 之间（1 表示与前期相同即不衰减，0 表示前期结束后停止泄漏）。')
        self.stage_on = self.stage_tau_h > 0.0 and abs(self.stage_ratio - 1.0) > 1e-12
        if self.temp_flag:
            if abs(self.temp_theta - 1.0) <= 1e-12:
                self.warnings.append('温度校正开关已开启，但温度系数 theta=1，校正前后衰减系数相同（无效果）；请依据资料填写 theta。')
            elif abs(self.temp_c - self.temp_ref_c) <= 1e-12:
                self.warnings.append('温度校正开关已开启，但校正水温与参考温度相同，校正前后衰减系数相同（无效果）。')
        if self.stage_tau_h > 0.0:
            if abs(self.stage_ratio - 1.0) <= 1e-12:
                self.warnings.append('两段式源强：后期倍数 stage_ratio=1，两段式未生效（全程按前期全量源强）。')
            elif self.stage_tau_h >= self.duration_h:
                self.warnings.append('两段式源强：前期时长 stage_tau_h 不小于排放持续时间，全程按前期全量源强，后期段未进入。')

        # ---- 污染物种类数
        self.n_pollutants = integer(num('n_pollutants', '污染物种类数'), '污染物种类数')
        if self.n_pollutants < 1 or self.n_pollutants > 3:
            raise ConfigError('污染物种类数 n_pollutants 必须在 1~3 之间，收到 %d。' % self.n_pollutants)

        # ---- 逐种污染物参数
        self.polls = []
        for idx in range(self.n_pollutants):
            order = idx + 1
            if idx == 0:
                tag = ''
                pname = '第1种污染物「%s」' % VAR_NAMES[0]
            else:
                tag = str(order)
                pname = '第%d种污染物「%s」' % (order, VAR_NAMES[idx])
            q = num('q_acc' + tag, pname + '事故废水排放流量')
            if q <= 0:
                raise ConfigError('%s事故废水排放流量（q_acc%s）必须大于 0 m³/s。' % (pname, tag))
            c = num('c_acc' + tag, pname + '事故废水特征污染物浓度')
            if c <= 0:
                raise ConfigError('%s事故废水特征污染物浓度（c_acc%s）必须大于 0 mg/L。' % (pname, tag))
            k = num('k_decay_d' + tag, pname + '一级衰减系数')
            if k < 0:
                raise ConfigError('%s一级衰减系数（k_decay_d%s）不能为负（0 表示不衰减）。' % (pname, tag))
            w = num('warn_threshold_mg_l' + tag, pname + '预警阈值')
            if w < 0:
                raise ConfigError('%s预警阈值（warn_threshold_mg_l%s）不能为负（0 表示不判定预警）。' % (pname, tag))
            t = num('threshold_mg_l' + tag, pname + '超标判定阈值')
            if t < 0:
                raise ConfigError('%s超标判定阈值（threshold_mg_l%s）不能为负（0 表示不判定）。' % (pname, tag))
            if w > 0 and t > 0 and w > t + 1e-12:
                raise ConfigError('%s预警阈值 %.4g mg/L 高于超标阈值 %.4g mg/L；预警阈值不得高于超标阈值'
                                  '（预警应先于或同时于超标；不需要预警时填 0）。' % (pname, w, t))
            self.polls.append({
                'idx': idx, 'var': VAR_NAMES[idx], 'label': '污染物%d' % order,
                'q_acc': q, 'c_acc': c, 'k_decay_d': k, 'warn': w, 'threshold': t,
                'intended_g': 0.0, 'applied_g': 0.0, 'rate_loss_g': 0.0,
                'decay_g': 0.0, 'net_g': 0.0, 'n_decay_clamp': 0,
                'n_inject_calls': 0, 'n_dry_calls': 0,
                'k_eff_d': 0.0, '_temp_factor': 1.0,
                '_warned_decay_clamp': False, '_warned_rate_trunc': False,
            })
        # 有效衰减系数：k_eff = k_ref · θ^(T − T_ref)（仅在启用温度校正时生效）
        for p in self.polls:
            fac = 1.0
            if self.temp_flag:
                try:
                    fac = self.temp_theta ** (self.temp_c - self.temp_ref_c)
                except OverflowError:
                    raise ConfigError('温度校正系数 theta^(T−T_ref) 超出数值范围，请检查 temp_theta、temp_c、temp_ref_c 取值。')
                if not math.isfinite(fac) or fac > 1e6:
                    raise ConfigError('温度校正后的衰减系数倍数 %.3g 过大，请检查 temp_theta、temp_c、temp_ref_c 取值。' % fac)
                if not self.temp_theta == 1.0 and abs(self.temp_c - self.temp_ref_c) > 1e-12 and abs(fac - 1.0) < 1e-9:
                    self.warnings.append('温度校正后的衰减系数与未校正时几乎相同（倍数 %.6f），请确认 temp_theta 与温度取值是否有依据。' % fac)
            p['k_eff_d'] = p['k_decay_d'] * fac
            p['_temp_factor'] = fac

        # ---- 事故河段几何
        chain = [float(x) for x in r_acc['chainage_m']]
        ns = max(int(r_acc.get('nx', len(chain))) - 1, 1)
        if len(chain) < 2:
            raise ConfigError('事故河段「%s」缺少链距 chainage_m，无法定位计算段。' % self.acc_reach)
        ns = min(ns, len(chain) - 1)
        self.acc_ns = ns
        self.src_idx = _segment_of(chain, self.chainage_m, ns)
        self.s_centers = [0.5 * (chain[j] + chain[j + 1]) for j in range(ns)]
        self.seg_lengths = [chain[j + 1] - chain[j] for j in range(ns)]

        np_ = len(self.polls)
        self.series = [{} for _ in range(np_)]
        self.flux_series = [{} for _ in range(np_)]
        self.flux_down = [{} for _ in range(np_)]
        self.flux_up = [{} for _ in range(np_)]
        self.inc_flux = [{} for _ in range(np_)]
        self.bg0 = [{} for _ in range(np_)]
        self.interp_series = [{} for _ in range(np_)]
        self.peak_along = [[0.0] * ns for _ in range(np_)]
        self.last_post = [None] * np_
        self.exceed_len_hist = [[] for _ in range(np_)]
        self.warn_len_hist = [[] for _ in range(np_)]
        self.max_exceed_len = [0.0] * np_
        self.max_warn_len = [0.0] * np_
        self.max_exceed_dist = [0.0] * np_
        self.t_max_exceed_len = [None] * np_
        self.t_max_warn_len = [None] * np_
        self.t_max_exceed_dist = [None] * np_
        self.dist_up = [0.0] * np_
        self.dist_down = [0.0] * np_
        self.touch_up = [False] * np_
        self.touch_down = [False] * np_

        # ---- 监测断面
        self.monitors = [{'key': 'end', 'label': '%s末端' % self.acc_reach, 'short': '末端',
                          'reach': self.acc_reach, 'index': ns - 1, 'chainage': self.acc_length,
                          'center': self.s_centers[ns - 1], 'centers': list(self.s_centers)}]
        span_h = float(network.get('duration_h') or 0.0)
        self.span_h = span_h
        if span_h > 0 and self.t_start_h >= span_h - 1e-9:
            self.warnings.append('事故发生时刻 %.3f h 不早于流场存档结束时刻 %.3f h，本次计算没有投放污染物。'
                                 % (self.t_start_h, span_h))
        elif span_h > 0 and self.t_start_h + self.duration_h > span_h + 1e-9:
            self.warnings.append('事故排放时段超出流场存档结束时刻 %.3f h，只模拟到存档末时刻；'
                                 '超出部分的设定源强未进入水体，见质量账「超存档未模拟投放量_kg」。' % span_h)

        for i in (1, 2, 3):
            rr = num('sec%d_reach_no' % i, '控制断面%d所在河段序号' % i)
            if abs(rr - round(rr)) > 1e-6:
                self.warnings.append('控制断面%d未启用：河段序号 %g 不是整数。' % (i, rr))
                continue
            ri = int(round(rr))
            if ri == 0:
                continue
            if ri < 1 or ri > len(reaches):
                self.warnings.append('控制断面%d未启用：河段序号 %d 超出范围（共 %d 条河段）。'
                                     % (i, ri, len(reaches)))
                continue
            r = reaches[ri - 1]
            ch = num('sec%d_chainage_m' % i, '控制断面%d桩号' % i)
            length = float(r['length_m'])
            if ch < -1e-6 or ch > length + 1e-6:
                self.warnings.append('控制断面%d未启用：桩号 %.1f m 超出河段「%s」长度 %.1f m。'
                                     % (i, ch, r['name'], length))
                continue
            ch = min(max(ch, 0.0), length)
            cchain = [float(x) for x in r['chainage_m']]
            cns = max(int(r.get('nx', len(cchain))) - 1, 1)
            cns = min(cns, len(cchain) - 1)
            idx = _segment_of(cchain, ch, cns)
            centers = [0.5 * (cchain[j] + cchain[j + 1]) for j in range(cns)]
            self.monitors.append({'key': 's%d' % i, 'label': '控制断面%d' % i, 'short': '断面%d' % i,
                                  'reach': r['name'], 'index': idx, 'chainage': ch,
                                  'center': centers[idx], 'centers': centers})
            self.sec_enabled.add(i)
        for pi in range(np_):
            for m in self.monitors:
                self.series[pi][m['key']] = []
                self.flux_series[pi][m['key']] = []
                self.flux_down[pi][m['key']] = []
                self.flux_up[pi][m['key']] = []
                self.inc_flux[pi][m['key']] = []
                self.bg0[pi][m['key']] = 0.0
                self.interp_series[pi][m['key']] = []
        for m in self.monitors:
            self.q_series[m['key']] = []

        # ---- 配置指纹（版本 + 全部参数，忽略取值随版本的默认值差异时也能看出来）
        fp_src = {'version': VERSION}
        for k in sorted(DEFAULTS):
            try:
                fp_src[k] = round(float(cfg.get(k)), 10)
            except (TypeError, ValueError):
                fp_src[k] = str(cfg.get(k))
        self.fp = hashlib.sha256(json.dumps(fp_src, sort_keys=True, ensure_ascii=False)
                                 .encode('utf-8')).hexdigest()[:12]
        self._build_param_report(cfg)

    def _build_param_report(self, cfg):
        """列出哪些参数参与了本次计算、哪些被忽略，避免「填了却没生效」。"""
        eff, ign = [], []
        eff.extend(['reach_no', 'chainage_m', 't_start_h', 'duration_h', 'n_pollutants',
                    'q_acc', 'c_acc', 'k_decay_d', 'warn_threshold_mg_l', 'threshold_mg_l'])
        for idx in range(1, self.n_pollutants):
            tag = str(idx + 1)
            eff.extend(['q_acc' + tag, 'c_acc' + tag, 'k_decay_d' + tag,
                        'warn_threshold_mg_l' + tag, 'threshold_mg_l' + tag])
        for pi in range(self.n_pollutants, 3):
            tag = str(pi + 1)
            names = ['q_acc' + tag, 'c_acc' + tag, 'k_decay_d' + tag,
                     'warn_threshold_mg_l' + tag, 'threshold_mg_l' + tag]
            changed = any(abs(float(cfg.get(k, DEFAULTS[k])) - float(DEFAULTS[k])) > 1e-12 for k in names)
            ign.append('第%d种污染物参数（%s）：n_pollutants=%d 未启用该污染物%s'
                       % (pi + 1, '、'.join(names), self.n_pollutants,
                          '（已修改但被忽略）' if changed else ''))
        for i in (1, 2, 3):
            kk = ['sec%d_reach_no' % i, 'sec%d_chainage_m' % i]
            if i in self.sec_enabled:
                eff.extend(kk)
            else:
                changed = any(abs(float(cfg.get(k, DEFAULTS[k])) - float(DEFAULTS[k])) > 1e-12 for k in kk)
                ign.append('控制断面%d参数（%s）：未启用或无效%s'
                           % (i, '、'.join(kk), '（已填但被忽略，原因见警告）' if changed else ''))
        if self.interp_flag:
            eff.append('interp_section（已启用：控制断面浓度线性插值并列输出）')
        else:
            ign.append('interp_section：未启用，断面取所在计算段均值')
        if self.temp_flag:
            eff.extend(['temp_corr', 'temp_c', 'temp_theta', 'temp_ref_c'])
            if abs(self.temp_theta - 1.0) <= 1e-12 or abs(self.temp_c - self.temp_ref_c) <= 1e-12:
                ign.append('温度校正：temp_corr=1 但未产生实际校正效果（theta=1 或 T=T_ref，见警告）')
        else:
            ign.append('temp_c、temp_theta、temp_ref_c：temp_corr=0 未启用温度校正')
        if self.stage_on:
            if self.stage_tau_h >= self.duration_h or abs(self.stage_ratio - 1.0) <= 1e-12:
                eff.extend(['stage_tau_h', 'stage_ratio'])
                ign.append('stage_tau_h、stage_ratio：开关已设但两段式未实际生效（见警告）')
            else:
                eff.extend(['stage_tau_h', 'stage_ratio'])
        else:
            ign.append('stage_tau_h、stage_ratio：未启用两段式源强（全程恒定源强）')
        if self.export_flag:
            eff.append('export_field（已启用：导出事故河段时空矩阵）')
        else:
            ign.append('export_field：未启用')
        self.param_eff = eff
        self.param_ign = ign

    # ------------------------------------------------------------------ 反应阶段
    def react(self, state):
        if not self.ready:
            return None
        try:
            return self._react(state)
        except Exception as exc:                                # noqa: BLE001
            if len(self.internal_errors) < 5:
                self.internal_errors.append('%s: %s' % (type(exc).__name__, exc))
            return None

    def _window_frac(self, a, b, t_h, dt_h):
        """区间 [a, b] 与本次调用 (t_h-dt_h, t_h] 的重叠长度占 dt_h 的比例（贴边归整）。"""
        if b <= a:
            return 0.0
        ov = min(t_h, b) - max(t_h - dt_h, a)
        if ov <= 0.0:
            return 0.0
        f = ov / dt_h
        if f > 1.0 - 1e-4:
            return 1.0
        if f < 1e-4:
            return 0.0
        return max(0.0, min(1.0, f))

    def _source_frac(self, t_h, dt_h):
        """本次调用内「等效全量源强」的占比：恒定源强为时段重叠比例；
        两段式为 前期重叠 + 后期重叠×后期倍数。"""
        t0 = self.t_start_h
        t1 = self.t_start_h + self.duration_h
        if not self.stage_on:
            return self._window_frac(t0, t1, t_h, dt_h)
        t_sw = t0 + min(self.stage_tau_h, self.duration_h)
        fh = self._window_frac(t0, t_sw, t_h, dt_h)
        ft = self._window_frac(t_sw, t1, t_h, dt_h)
        return fh + ft * self.stage_ratio

    def _react(self, state):
        t_h = float(state.get('t_h'))
        dt = float(state.get('dt_s'))
        if not (math.isfinite(t_h) and math.isfinite(dt)) or dt <= 0:
            return None
        reaches = state.get('reaches') or {}
        if not reaches:
            return None

        dt_h = dt / 3600.0
        frac = self._source_frac(t_h, dt_h)
        if frac < 0.0:
            frac = 0.0

        acts = []
        post_all = {}                   # 河段名 -> {污染物序号: 反应后浓度列表}
        for name, r in reaches.items():
            try:
                vars_ = r['vars']
                vol = r['volume']
            except (KeyError, TypeError):
                continue
            # 单步换水率诊断（事故河段，只给一次）
            if name == self.acc_reach and not self._warned_flush:
                self._warned_flush = True
                try:
                    qlist = r.get('Q') or []
                    if 0 <= self.src_idx < len(qlist) and self.src_idx < len(vol) and float(vol[self.src_idx]) > 0:
                        flush = abs(float(qlist[self.src_idx])) * dt / float(vol[self.src_idx])
                        if flush > FLUSH_WARN:
                            self.warnings.append(
                                '事故点所在计算段单步换水率 |Q|·dt/V=%.2f（|Q|=%.3g m³/s，dt=%.0f s，V=%.4g m³），'
                                '反应间隔相对输运时间偏粗，峰值浓度、峰值时刻与历时可能失真；'
                                '建议减小反应间隔后复算。' % (flush, abs(float(qlist[self.src_idx])), dt, float(vol[self.src_idx])))
                except (TypeError, ValueError):
                    pass
            post_map = {}
            for pi, p in enumerate(self.polls):
                c_before = vars_.get(p['var']) if hasattr(vars_, 'get') else None
                if c_before is None:
                    continue
                n = min(len(c_before), len(vol))
                if n <= 0:
                    continue
                rates = [0.0] * n
                k_s = p['k_eff_d'] / SEC_PER_DAY
                decay_factor = math.exp(-k_s * dt) if k_s > 0.0 else 1.0

                # ---- 一级衰减：指数解析步，等效 rate = (c·e^{-k·dt} − c)/dt
                if k_s > 0.0:
                    for j in range(n):
                        c = float(c_before[j])
                        if c <= 0.0:
                            continue
                        c_dec = c * decay_factor
                        rate_j = (c_dec - c) / dt
                        if rate_j < -MAX_RATE:
                            rate_j = -MAX_RATE
                            p['n_decay_clamp'] += 1
                            p['_warned_decay_clamp'] = True
                        rates[j] = rate_j

                # ---- 事故源项：仅事故河段的事故点所在计算段（先衰减、后叠加入源）
                inj_mass_seg = 0.0
                src_j = -1
                if frac > 0.0 and name == self.acc_reach and self.src_idx < n:
                    src_j = self.src_idx
                    j = src_j
                    v = float(vol[j])
                    if v > 0.0:
                        want_rate = frac * p['q_acc'] * p['c_acc'] / v     # (g/s)/m³ = mg/L/s
                        p['intended_g'] += frac * p['q_acc'] * p['c_acc'] * dt
                        room = MAX_RATE - rates[j]
                        use = want_rate if want_rate <= room else max(room, 0.0)
                        rates[j] += use
                        inj_mass_seg = use * dt * v
                        p['applied_g'] += inj_mass_seg
                        loss = (want_rate - use) * dt * v
                        if loss > 0.0:
                            p['rate_loss_g'] += loss
                            if not p['_warned_rate_trunc']:
                                p['_warned_rate_trunc'] = True
                                _ = loss
                        p['n_inject_calls'] += 1
                    else:
                        p['n_dry_calls'] += 1

                if any(x != 0.0 for x in rates):
                    acts.append({'type': 'rate', 'variable': p['var'], 'reach': name, 'values': rates})
                    self.n_rate_actions += 1

                # 记录本时刻反应后的浓度（与宿主口径一致：max(c + rate*dt, 0)）
                post = [0.0] * n
                for j in range(n):
                    c = float(c_before[j])
                    v_raw = c + rates[j] * dt
                    c_post = v_raw if v_raw > 0.0 else 0.0
                    post[j] = c_post
                    mass_before = c * float(vol[j])
                    mass_after = c_post * float(vol[j])
                    seg_inj = inj_mass_seg if j == src_j else 0.0
                    p['net_g'] += mass_after - mass_before
                    p['decay_g'] += mass_before + seg_inj - mass_after
                post_map[pi] = post
            if post_map:
                post_all[name] = post_map

        # ---- 监测断面取值（所在计算段浓度；可选同时给线性插值浓度）与通量
        first_frame = (self.n_react == 0)
        if first_frame:
            # 首帧背景浓度是「第一反应步之后」的值，对应时刻为 t_h（而不是窗起点）
            self.bg_t0 = t_h
        self.times.append(t_h)
        self.dts.append(dt)
        for m in self.monitors:
            post_map = post_all.get(m['reach']) or {}
            r = reaches.get(m['reach'])
            Q = r.get('Q') if isinstance(r, dict) else None
            idx = m['index']
            try:
                qs = float(Q[idx]) if (Q is not None and idx < len(Q)) else 0.0
            except (TypeError, ValueError):
                qs = 0.0
            if not math.isfinite(qs):
                qs = 0.0
            if first_frame:
                self.q_series[m['key']].append(qs)
            q_abs = abs(qs)
            if q_abs <= 0.0 and not self._warned_q:
                self._warned_q = True
                self.warnings.append('监测断面所在计算段流量读数为 0 或缺失，断面通量与累计通过质量按 0 计；'
                                     '请确认该断面在当前流场时段内是否有流量。')
            for pi in range(len(self.polls)):
                post = post_map.get(pi)
                val = post[idx] if (post is not None and idx < len(post)) else 0.0
                self.series[pi][m['key']].append(val)
                # 可选插值浓度（越界取端点段，不外推）
                if post is not None:
                    ival = _interp_at(m['chainage'], m.get('centers') or [], post)
                else:
                    ival = 0.0
                self.interp_series[pi][m['key']].append(ival)
                if first_frame:
                    self.bg0[pi][m['key']] = val
                fl = q_abs * val / 1000.0                    # kg/s（绝对值，双向均累加）
                self.flux_series[pi][m['key']].append(fl)
                self.flux_down[pi][m['key']].append(qs * val / 1000.0 if qs > 0.0 else 0.0)
                self.flux_up[pi][m['key']].append(-qs * val / 1000.0 if qs < 0.0 else 0.0)
                # 扣除背景估算的事故增量通量：背景浓度按首帧值经同一衰减系数外推
                p = self.polls[pi]
                k_s = p['k_eff_d'] / SEC_PER_DAY
                bg = self.bg0[pi][m['key']]
                if k_s > 0.0 and bg > 0.0:
                    bg_t = bg * math.exp(-k_s * max(0.0, (t_h - self.bg_t0) * 3600.0))
                else:
                    bg_t = bg
                self.inc_flux[pi][m['key']].append(q_abs * max(0.0, val - bg_t) / 1000.0)

        # ---- 事故河段沿程峰值、超标/预警河长、最大超标距离（分上游侧/下游侧）与触顶判断
        acc_map = post_all.get(self.acc_reach) or {}
        for pi, p in enumerate(self.polls):
            post_acc = acc_map.get(pi)
            ex_len = 0.0
            w_len = 0.0
            if post_acc is not None:
                m_peak = self.peak_along[pi]
                T = p['threshold']
                W = p['warn']
                reach_exceed = False
                reach_warn = False
                for j in range(len(post_acc)):
                    if j >= len(m_peak):
                        break
                    c = post_acc[j]
                    if c > m_peak[j]:
                        m_peak[j] = c
                    if T > 0.0 and c > T:
                        reach_exceed = True
                        ex_len += self.seg_lengths[j]
                        d_signed = self.s_centers[j] - self.chainage_m
                        if d_signed >= 0.0:
                            if d_signed > self.dist_down[pi]:
                                self.dist_down[pi] = d_signed
                        else:
                            if -d_signed > self.dist_up[pi]:
                                self.dist_up[pi] = -d_signed
                    if W > 0.0 and c > W:
                        reach_warn = True
                        w_len += self.seg_lengths[j]
                dist_now = max(self.dist_up[pi], self.dist_down[pi])
                if reach_exceed:
                    if ex_len > self.max_exceed_len[pi]:
                        self.max_exceed_len[pi] = ex_len
                        self.t_max_exceed_len[pi] = t_h
                    if dist_now > self.max_exceed_dist[pi]:
                        self.max_exceed_dist[pi] = dist_now
                        self.t_max_exceed_dist[pi] = t_h
                    if post_acc[0] > T:
                        self.touch_up[pi] = True
                    if post_acc[len(post_acc) - 1] > T:
                        self.touch_down[pi] = True
                if reach_warn and w_len > self.max_warn_len[pi]:
                    self.max_warn_len[pi] = w_len
                    self.t_max_warn_len[pi] = t_h
                self.last_post[pi] = list(post_acc)
            self.exceed_len_hist[pi].append(ex_len)
            self.warn_len_hist[pi].append(w_len)
        if acc_map:
            self.last_t = t_h
        # 时空矩阵（可选）
        if self.export_flag:
            self.st_frames.append((t_h, [list(acc_map.get(pi) or []) for pi in range(len(self.polls))]))
            if len(self.st_frames) > MAX_FIELD_FRAMES:
                # 等间隔抽稀一半，保留末帧
                nf = len(self.st_frames)
                keep = [self.st_frames[i] for i in range(0, nf - 1, 2)]
                keep.append(self.st_frames[-1])
                self.st_frames = keep
        self.n_react += 1
        return acts

    # ------------------------------------------------------------------ 统计辅助
    @staticmethod
    def _series_stats(vals, times, dts, thr):
        """按阈值统计单条序列：峰值/峰值时刻/首末时刻/历时。thr<=0 时只给峰值。"""
        out = {'peak': 0.0, 't_peak': None, 'first': None, 'last': None, 'dur_h': None, 'ratio': None}
        if not vals:
            return out
        peak = max(vals)
        out['peak'] = peak
        if peak > 0.0:
            out['t_peak'] = times[vals.index(peak)]
        if thr > 0.0:
            dur = 0.0
            first = last = None
            for i, v in enumerate(vals):
                if v > thr:
                    dur += dts[i]
                    if first is None:
                        first = times[i]
                    last = times[i]
            out['first'] = first
            out['last'] = last
            out['dur_h'] = dur / 3600.0
            out['ratio'] = peak / thr
        return out

    def _monitor_stats(self, pi, mkey, series=None):
        """单个污染物、单个监测断面的全过程统计（默认口径或指定浓度序列）。"""
        p = self.polls[pi]
        vals = list(series if series is not None else (self.series[pi].get(mkey) or []))
        flux = self.flux_series[pi].get(mkey) or []
        down = self.flux_down[pi].get(mkey) or []
        up = self.flux_up[pi].get(mkey) or []
        inc = self.inc_flux[pi].get(mkey) or []
        times = self.times
        dts = self.dts
        k_s = p['k_eff_d'] / SEC_PER_DAY
        out = {'峰值_mg/L': 0.0, '峰值时刻_h': None, '末时刻浓度_mg/L': 0.0,
               '预警阈值': p['warn'], '首次超预警_h': None, '末次超预警_h': None, '预警历时_h': None,
               '超标阈值': p['threshold'], '首次超阈值_h': None, '末次超阈值_h': None, '超标历时_h': None,
               '超标倍数': None, '峰值通量_kg_s': 0.0, '峰值通量时刻_h': None, '累计通过质量_kg': 0.0,
               # ---- v2.0.0 追加
               '质心通过时刻_h': None, '超阈值质心通过时刻_h': None,
               '峰值滞后首超预警_h': None, '峰值滞后首超阈值_h': None,
               '下泄累计通过质量_kg': 0.0, '上溯累计通过质量_kg': 0.0,
               '扣除背景增量累计质量_kg': 0.0, '背景首帧浓度_mg/L': 0.0,
               '首超预警偏移_h': None, '首超阈值偏移_h': None,
               '末时刻剩余比例': None}
        if not vals:
            return out
        st_w = self._series_stats(vals, times, dts, p['warn'])
        st_t = self._series_stats(vals, times, dts, p['threshold'])
        peak = st_w['peak']
        out['峰值_mg/L'] = peak
        out['末时刻浓度_mg/L'] = vals[-1]
        out['峰值时刻_h'] = st_w['t_peak']
        if peak > 0.0:
            out['末时刻剩余比例'] = vals[-1] / peak
        # 浓度质心通过时刻：Σ(t_i·C_i·dt_i)/Σ(C_i·dt_i)，全时段取 C>0 的采样（不依赖阈值）
        num = 0.0
        den = 0.0
        for i, v in enumerate(vals):
            if v > 0.0:
                num += times[i] * v * dts[i]
                den += v * dts[i]
        if den > 0.0:
            out['质心通过时刻_h'] = num / den
        if p['warn'] > 0.0:
            out['首次超预警_h'] = st_w['first']
            out['末次超预警_h'] = st_w['last']
            out['预警历时_h'] = st_w['dur_h']
            if st_w['first'] is not None:
                out['首超预警偏移_h'] = st_w['first'] - self.t_start_h
            if st_w['first'] is not None and st_w['t_peak'] is not None:
                out['峰值滞后首超预警_h'] = st_w['t_peak'] - st_w['first']
        if p['threshold'] > 0.0:
            out['首次超阈值_h'] = st_t['first']
            out['末次超阈值_h'] = st_t['last']
            out['超标历时_h'] = st_t['dur_h']
            out['超标倍数'] = st_t['ratio']
            if st_t['first'] is not None:
                out['首超阈值偏移_h'] = st_t['first'] - self.t_start_h
            if st_t['first'] is not None and st_t['t_peak'] is not None:
                out['峰值滞后首超阈值_h'] = st_t['t_peak'] - st_t['first']
            # 超阈值部分质心：仅取 C>阈值的采样（超标主体通过时刻）
            num = 0.0
            den = 0.0
            for i, v in enumerate(vals):
                if v > p['threshold']:
                    num += times[i] * v * dts[i]
                    den += v * dts[i]
            if den > 0.0:
                out['超阈值质心通过时刻_h'] = num / den
        if flux:
            pf = max(flux)
            out['峰值通量_kg_s'] = pf
            if pf > 0.0:
                out['峰值通量时刻_h'] = times[flux.index(pf)]
            out['累计通过质量_kg'] = sum(f * dts[i] for i, f in enumerate(flux))
        if down:
            out['下泄累计通过质量_kg'] = sum(f * dts[i] for i, f in enumerate(down))
        if up:
            out['上溯累计通过质量_kg'] = sum(f * dts[i] for i, f in enumerate(up))
        bg0 = self.bg0[pi].get(mkey, 0.0)
        out['背景首帧浓度_mg/L'] = bg0
        if inc:
            out['扣除背景增量累计质量_kg'] = sum(f * dts[i] for i, f in enumerate(inc))
        return out

    @staticmethod
    def _fmt_time(x):
        return '-' if x is None else round(x, 4)

    @staticmethod
    def _fmt_dur(x, empty='未设阈值'):
        return empty if x is None else round(x, 4)

    @staticmethod
    def _fmt_none_time(x):
        return None if x is None else round(x, 4)

    @staticmethod
    def _fmt_h(x, nd=4):
        return None if x is None else round(x, nd)

    def _monitor_detail(self, pi, m, st):
        p = self.polls[pi]
        d = {'名称': m['label'], '河段': m['reach'], '桩号_m': round(m['chainage'], 2),
             '取值计算段中心_m': round(m['center'], 2),
             '峰值_mg/L': round(st['峰值_mg/L'], 6),
             '峰值时刻_h': self._fmt_none_time(st['峰值时刻_h']),
             '首次超阈值_h': self._fmt_none_time(st['首次超阈值_h']),
             '末次超阈值_h': self._fmt_none_time(st['末次超阈值_h']),
             '超标历时_h': None if st['超标历时_h'] is None else round(st['超标历时_h'], 4),
             '末时刻浓度_mg/L': round(st['末时刻浓度_mg/L'], 6),
             # ---- v1.1.0 追加
             '预警阈值_mg_L': p['warn'],
             '首次超预警_h': self._fmt_none_time(st['首次超预警_h']),
             '末次超预警_h': self._fmt_none_time(st['末次超预警_h']),
             '预警历时_h': None if st['预警历时_h'] is None else round(st['预警历时_h'], 4),
             '超标阈值_mg_L': p['threshold'],
             '超标倍数': None if st['超标倍数'] is None else round(st['超标倍数'], 3),
             '峰值通量_kg_s': round(st['峰值通量_kg_s'], 6),
             '峰值通量时刻_h': self._fmt_none_time(st['峰值通量时刻_h']),
             '累计通过质量_kg': round(st['累计通过质量_kg'], 4),
             # ---- v2.0.0 追加
             '首次超预警自排放开始_h': self._fmt_h(st['首超预警偏移_h']),
             '首次超阈值自排放开始_h': self._fmt_h(st['首超阈值偏移_h']),
             '首次超预警自排放开始_min': None if st['首超预警偏移_h'] is None else round(st['首超预警偏移_h'] * 60.0, 1),
             '首次超阈值自排放开始_min': None if st['首超阈值偏移_h'] is None else round(st['首超阈值偏移_h'] * 60.0, 1),
             '峰值滞后首超预警_h': self._fmt_h(st['峰值滞后首超预警_h']),
             '峰值滞后首超阈值_h': self._fmt_h(st['峰值滞后首超阈值_h']),
             '质心通过时刻_h': self._fmt_h(st['质心通过时刻_h']),
             '超阈值质心通过时刻_h': self._fmt_h(st['超阈值质心通过时刻_h']),
             '末时刻剩余比例': None if st['末时刻剩余比例'] is None else round(st['末时刻剩余比例'], 4),
             '下泄累计通过质量_kg': round(st['下泄累计通过质量_kg'], 4),
             '上溯累计通过质量_kg': round(st['上溯累计通过质量_kg'], 4),
             '背景首帧浓度_mg_L': round(st['背景首帧浓度_mg/L'], 6),
             '扣除背景事故增量累计质量_kg': round(st['扣除背景增量累计质量_kg'], 4),
             }
        return d

    def _ledger(self, p):
        """单个污染物的质量账（kg）。插件自计，权威质量账以川泽结果页为准。"""
        planned = self._planned_mass_kg(p)
        intended = p['intended_g'] / 1000.0
        applied = p['applied_g'] / 1000.0
        decay = p['decay_g'] / 1000.0
        net = p['net_g'] / 1000.0
        return {'设定源强总量_kg': _r(planned),
                '投放总量_kg': _r(intended), '进入水体总量_kg': _r(applied),
                '源强速率截断损失_kg': _r(p['rate_loss_g'] / 1000.0), '衰减去除量_kg': _r(decay),
                '插件净加质量_kg': _r(net),
                # v2.0.0 追加：设定了但流场存档已结束、未进入水体的投放量；三项闭合残差
                '超存档未模拟投放量_kg': _r(max(planned - intended, 0.0)),
                '质量守恒残差_kg': _r(applied - decay - net)}

    # ------------------------------------------------------------------ 报告
    @staticmethod
    def _num(x, nd=4):
        """文本摘要用数值格式：保留 nd 位有效数字，不用科学计数法，去掉多余的 0。

        先按原口径 '%.{nd}g' 取有效数字；若结果落到科学计数法（如 1000、1950 在 nd=1 时
        会写成 1e+03、2e+03），再展开成定点数字，避免摘要里出现“1e+03 m”这类不像正文的写法。
        """
        if x is None:
            return '—'
        s = ('%.' + str(nd) + 'g') % round(float(x), nd)
        if 'e' in s or 'E' in s:
            from decimal import Decimal
            s = format(Decimal(s), 'f')
            if '.' in s:
                s = s.rstrip('0').rstrip('.')
        return s

    def _summary_text(self, p1, end1, stats0):
        """一段可直接粘贴进报告/汇报的中文情景摘要（只陈述本次计算结果，不代替达标结论）。"""
        m0 = self.monitors[0]
        parts = []
        parts.append('本次事故排放应急情景（插件 v%s，参数指纹 %s）：第1种污染物「%s」源强为事故废水流量 %s m³/s、浓度 %s mg/L，'
                     '排放起止时刻 %s~%s h，事故河段「%s」上的一级衰减系数 %s 1/d%s。'
                     % (VERSION, self.fp, p1['var'], self._num(p1['q_acc']), self._num(p1['c_acc']),
                        self._num(self.t_start_h), self._num(self.t_start_h + self.duration_h),
                        self.acc_reach, self._num(p1['k_eff_d']),
                        ('（经温度校正，基准 %s 1/d）' % self._num(p1['k_decay_d'])) if abs(p1['k_eff_d'] - p1['k_decay_d']) > 1e-12 else ''))
        parts.append('事故河段末端断面峰值浓度 %s mg/L，出现于 %s h。' % (self._num(end1['峰值_mg/L'], 6), self._num(end1['峰值时刻_h'])))
        if p1['threshold'] > 0.0:
            tmax = self.t_max_exceed_len[0]
            tu, td = bool(self.touch_up[0]), bool(self.touch_down[0])
            if tu and td:
                touch_txt = '；超标范围已同时触及事故河段上、下游边界，河段内统计值仅为下限'
            elif tu:
                touch_txt = '；超标范围已触及事故河段上游边界，河段内统计值仅为下限'
            elif td:
                touch_txt = '；超标范围已触及事故河段下游边界，河段内统计值仅为下限'
            else:
                touch_txt = '；超标范围未触及事故河段边界'
            parts.append('按超标阈值 %s mg/L 判定，末端超标倍数 %s、超标历时 %s h；事故河段内最大超标河长 %s m（出现于 %s h），'
                         '最大超标距离 %s m（下游侧 %s m、上游侧 %s m）%s。'
                         % (self._num(p1['threshold']), self._num(end1['超标倍数']), self._num(end1['超标历时_h']),
                            self._num(self.max_exceed_len[0], 1), self._num(tmax),
                            self._num(self.max_exceed_dist[0], 1), self._num(self.dist_down[0], 1), self._num(self.dist_up[0], 1),
                            touch_txt))
        else:
            parts.append('未设置超标判定阈值，不给出超标倍数、超标历时、超标河长与最大超标距离。')
        if p1['warn'] > 0.0:
            parts.append('按预警阈值 %s mg/L，末端首次超预警 %s h，预警历时 %s h。'
                         % (self._num(p1['warn']), self._num(end1['首次超预警_h']), self._num(end1['预警历时_h'])))
        sects = []
        for m in self.monitors[1:]:
            st = stats0[m['key']]
            seg = '%s峰值 %s mg/L（%s h）' % (m['label'], self._num(st['峰值_mg/L'], 6), self._num(st['峰值时刻_h']))
            if p1['warn'] > 0.0:
                if st['首次超预警_h'] is not None:
                    seg += '，首次超预警 %s h（距事故发生 %s min）' % (self._num(st['首次超预警_h']), self._num((st['首次超预警_h'] - self.t_start_h) * 60.0, 4))
                else:
                    seg += '，未超预警阈值'
            if p1['threshold'] > 0.0:
                if st['首次超阈值_h'] is not None:
                    seg += '，首次超阈值 %s h' % self._num(st['首次超阈值_h'])
                else:
                    seg += '，未超超标阈值'
            sects.append(seg)
        if sects:
            parts.append('控制断面：' + '；'.join(sects) + '。')
        led = self._ledger(p1)
        parts.append('质量账（插件自计）：设定源强总量 %s kg，投放 %s kg，进入水体 %s kg，衰减去除 %s kg%s。'
                     % (self._num(led['设定源强总量_kg']), self._num(led['投放总量_kg']), self._num(led['进入水体总量_kg']),
                        self._num(led['衰减去除量_kg']),
                        ('，其中超存档未模拟投放 %s kg' % self._num(led['超存档未模拟投放量_kg'])) if led['超存档未模拟投放量_kg'] > 1e-9 else ''))
        if end1['末时刻剩余比例'] is not None and end1['末时刻剩余比例'] > TAIL_FRAC_WARN:
            parts.append('需注意：末端断面末时刻浓度仍为峰值的 %s，污染团尚未完全过境，模拟时段可能不足，累计通过质量偏小。'
                         % ('%.0f%%' % (end1['末时刻剩余比例'] * 100.0)))
        parts.append('以上为基于冻结流场的数值模拟结果，仅反映特征污染物输运与一级衰减，不含事故废水水量冲击；'
                     '阈值由用户自填，是否超标及应急结论须结合受纳水体类别、执行标准与现状背景另行判定。')
        return ''.join(parts)

    def report(self):
        if self.error:
            return {'配置问题': self.error, 'charts': []}
        if not self.ready or self.n_react == 0:
            return {'说明': '本次计算未进入物质输运阶段（react 未被调用），没有事故模拟结果。', 'charts': []}

        times = list(self.times)
        n_p = len(self.polls)
        stats = []
        for pi in range(n_p):
            stats.append({m['key']: self._monitor_stats(pi, m['key']) for m in self.monitors})
        p1 = self.polls[0]
        end1 = stats[0]['end']

        rep = {}
        # ================= 统计表抬头（精简列，完整明细见「污染物统计」「断面统计」） =================
        # 宿主插件中心把 report 的每个顶层标量画成一列，且表格不带横向滚动；
        # 因此顶层只保留最常用的污染物 1 关键指标，其余全部放嵌套明细（导出 JSON 可见）。
        # v2.0.0 保持 v1.1.1 顶层字段名称与口径不变，新增内容一律进嵌套结构。
        rep['末端峰值_mg/L'] = round(end1['峰值_mg/L'], 4)
        rep['末端峰值时刻_h'] = self._fmt_time(end1['峰值时刻_h'])
        rep['末端超标历时_h'] = self._fmt_dur(end1['超标历时_h'])
        rep['末端峰值通量_kg_s'] = round(end1['峰值通量_kg_s'], 6)
        rep['末端累计通过质量_kg'] = round(end1['累计通过质量_kg'], 4)
        if p1['warn'] > 0.0:
            rep['末端预警历时_h'] = '未设预警' if end1['预警历时_h'] is None else round(end1['预警历时_h'], 4)
        if p1['threshold'] > 0.0:
            rep['末端超标倍数'] = '未设阈值' if end1['超标倍数'] is None else round(end1['超标倍数'], 3)
            rep['超标河长_m'] = round(self.max_exceed_len[0], 1)
            rep['最大超标距离_m'] = round(self.max_exceed_dist[0], 1)

        # ================= 图表 =================
        charts = []
        if n_p == 1:
            end_series = {'末端断面（%s）' % self.acc_reach: list(self.series[0]['end'])}
            # v2.0.0：单污染物时叠加阈值参考线（多污染物阈值各不相同，不叠加以免误读）
            if p1['threshold'] > 0.0:
                end_series['超标阈值 %s mg/L' % self._num(p1['threshold'])] = [p1['threshold']] * len(times)
            if p1['warn'] > 0.0:
                end_series['预警阈值 %s mg/L' % self._num(p1['warn'])] = [p1['warn']] * len(times)
        else:
            end_series = {self.polls[pi]['var']: list(self.series[pi]['end']) for pi in range(n_p)}
        charts.append(chart_series('事故河段末端浓度过程线', times, end_series, unit='mg/L', x_label='时间 h'))

        sec_mon = [m for m in self.monitors if m['key'] != 'end']
        if sec_mon:
            ctrl_series = {}
            if n_p == 1:
                for m in sec_mon:
                    ctrl_series[m['label']] = list(self.series[0][m['key']])
                if p1['threshold'] > 0.0:
                    ctrl_series['超标阈值 %s mg/L' % self._num(p1['threshold'])] = [p1['threshold']] * len(times)
                if p1['warn'] > 0.0:
                    ctrl_series['预警阈值 %s mg/L' % self._num(p1['warn'])] = [p1['warn']] * len(times)
            else:
                for pi in range(n_p):
                    for m in sec_mon:
                        ctrl_series['%s-%s' % (self.polls[pi]['label'], m['label'])] = list(self.series[pi][m['key']])
            charts.append(chart_series('控制断面浓度过程线', times, ctrl_series, unit='mg/L', x_label='时间 h'))

        if n_p == 1:
            along = {'最大浓度': [round(x, 6) for x in self.peak_along[0]]}
        else:
            along = {self.polls[pi]['label']: [round(x, 6) for x in self.peak_along[pi]] for pi in range(n_p)}
        charts.append(chart_profile('事故河段沿程最大浓度', self.s_centers, along, unit='mg/L', x_label='桩号 m'))

        if self.last_t is not None and any(lp is not None for lp in self.last_post):
            if n_p == 1:
                last_s = {VAR_NAMES[0]: [round(x, 6) for x in self.last_post[0]]}
            else:
                last_s = {self.polls[pi]['label']: [round(x, 6) for x in (self.last_post[pi] or [0.0] * self.acc_ns)]
                          for pi in range(n_p)}
            charts.append(chart_profile('末时刻沿程浓度（t=%.3f h）' % self.last_t, self.s_centers, last_s,
                                        unit='mg/L', x_label='桩号 m'))

        # v2.0.0：超标河长图并入预警河长（有预警阈值的污染物才画预警河长）
        ex_series = {}
        for pi, p in enumerate(self.polls):
            pre = (p['label'] + '-') if n_p > 1 else ''
            if p['threshold'] > 0.0:
                ex_series[pre + '超标河长'] = [round(x, 2) for x in self.exceed_len_hist[pi]]
            if p['warn'] > 0.0:
                ex_series[pre + '预警河长'] = [round(x, 2) for x in self.warn_len_hist[pi]]
        if ex_series:
            charts.append(chart_series('事故河段超标与预警河长过程线', times, ex_series, unit='m', x_label='时间 h'))

        flux_s = {}
        if n_p == 1:
            flux_s['末端通量'] = list(self.flux_series[0]['end'])
        else:
            for pi in range(n_p):
                flux_s[self.polls[pi]['label'] + '末端通量'] = list(self.flux_series[pi]['end'])
        charts.append(chart_series('事故河段末端通量过程线', times, flux_s, unit='kg/s', x_label='时间 h'))
        rep['charts'] = charts

        # ================= 嵌套明细：污染物统计 =================
        p_detail = []
        for pi, p in enumerate(self.polls):
            e = stats[pi]['end']
            mon_detail = []
            for m in self.monitors:
                d = self._monitor_detail(pi, m, stats[pi][m['key']])
                if self.interp_flag:
                    si = self._monitor_stats(pi, m['key'], self.interp_series[pi][m['key']])
                    d['线性插值统计'] = {
                        '说明': '把事故河段/断面所在河段的计算段中心浓度线性插值到断面桩号；超出最外侧段中心取端点段值，不外推。',
                        '峰值_mg/L': round(si['峰值_mg/L'], 6), '峰值时刻_h': self._fmt_none_time(si['峰值时刻_h']),
                        '首次超预警_h': self._fmt_none_time(si['首次超预警_h']), '末次超预警_h': self._fmt_none_time(si['末次超预警_h']),
                        '预警历时_h': None if si['预警历时_h'] is None else round(si['预警历时_h'], 4),
                        '首次超阈值_h': self._fmt_none_time(si['首次超阈值_h']), '末次超阈值_h': self._fmt_none_time(si['末次超阈值_h']),
                        '超标历时_h': None if si['超标历时_h'] is None else round(si['超标历时_h'], 4),
                        '超标倍数': None if si['超标倍数'] is None else round(si['超标倍数'], 3),
                        '质心通过时刻_h': self._fmt_h(si['质心通过时刻_h']),
                    }
                mon_detail.append(d)
            led = self._ledger(p)
            t_touch = (None if p['threshold'] <= 0.0 else bool(self.touch_up[pi] or self.touch_down[pi]))
            pd = {
                '序号': pi + 1, '变量': p['var'], '名称': p['label'],
                '事故废水流量_m3_s': p['q_acc'], '事故废水浓度_mg_L': p['c_acc'],
                '一级衰减系数_1_d': p['k_decay_d'], '预警阈值_mg_L': p['warn'], '超标阈值_mg_L': p['threshold'],
                '有效衰减系数_1_d': round(p['k_eff_d'], 6),
                '温度校正倍数': round(p.get('_temp_factor', 1.0), 6),
                '事故河段沿程最大浓度_mg_L': round(max(self.peak_along[pi]) if self.peak_along[pi] else 0.0, 4),
                '末端峰值_mg_L': round(e['峰值_mg/L'], 6),
                '末端峰值时刻_h': self._fmt_none_time(e['峰值时刻_h']),
                '末端预警历时_h': None if e['预警历时_h'] is None else round(e['预警历时_h'], 4),
                '末端超标历时_h': None if e['超标历时_h'] is None else round(e['超标历时_h'], 4),
                '末端超标倍数': None if e['超标倍数'] is None else round(e['超标倍数'], 3),
                '末端峰值通量_kg_s': round(e['峰值通量_kg_s'], 6),
                '末端峰值通量时刻_h': self._fmt_none_time(e['峰值通量时刻_h']),
                '末端累计通过质量_kg': round(e['累计通过质量_kg'], 4),
                '超标河长_m': None if p['threshold'] <= 0.0 else round(self.max_exceed_len[pi], 1),
                '预警河长_m': None if p['warn'] <= 0.0 else round(self.max_warn_len[pi], 1),
                '最大超标距离_m': None if p['threshold'] <= 0.0 else round(self.max_exceed_dist[pi], 1),
                '设定源强总量_kg': led['设定源强总量_kg'],
                '投放总量_kg': led['投放总量_kg'], '进入水体总量_kg': led['进入水体总量_kg'],
                '源强速率截断损失_kg': led['源强速率截断损失_kg'], '衰减去除量_kg': led['衰减去除量_kg'],
                '插件净加质量_kg': led['插件净加质量_kg'],
                '实际投放调用次数': p['n_inject_calls'],
                # ---- v2.0.0 追加
                '超存档未模拟投放量_kg': led['超存档未模拟投放量_kg'],
                '质量守恒残差_kg': led['质量守恒残差_kg'],
                '衰减速率截断次数': p['n_decay_clamp'],
                '最大超标河长时刻_h': self._fmt_none_time(self.t_max_exceed_len[pi]),
                '最大超标河长相对事故发生_h': self._fmt_h(None if self.t_max_exceed_len[pi] is None else self.t_max_exceed_len[pi] - self.t_start_h),
                '最大预警河长时刻_h': self._fmt_none_time(self.t_max_warn_len[pi]),
                '最大预警河长相对事故发生_h': self._fmt_h(None if self.t_max_warn_len[pi] is None else self.t_max_warn_len[pi] - self.t_start_h),
                '最大超标距离时刻_h': self._fmt_none_time(self.t_max_exceed_dist[pi]),
                '最大超标距离相对事故发生_h': self._fmt_h(None if self.t_max_exceed_dist[pi] is None else self.t_max_exceed_dist[pi] - self.t_start_h),
                '最大超标距离_下游侧_m': None if p['threshold'] <= 0.0 else round(self.dist_down[pi], 1),
                '最大超标距离_上游侧_m': None if p['threshold'] <= 0.0 else round(self.dist_up[pi], 1),
                '超标范围已触及事故河段边界': t_touch,
                '超标范围触及上游边界': None if p['threshold'] <= 0.0 else bool(self.touch_up[pi]),
                '超标范围触及下游边界': None if p['threshold'] <= 0.0 else bool(self.touch_down[pi]),
                '末端末时刻剩余比例': None if e['末时刻剩余比例'] is None else round(e['末时刻剩余比例'], 4),
                '末端质心通过时刻_h': self._fmt_h(e['质心通过时刻_h']),
                '末端下泄累计通过质量_kg': round(e['下泄累计通过质量_kg'], 4),
                '末端上溯累计通过质量_kg': round(e['上溯累计通过质量_kg'], 4),
                '末端扣除背景事故增量累计质量_kg': round(e['扣除背景增量累计质量_kg'], 4),
                '断面统计': mon_detail,
            }
            p_detail.append(pd)

        along_peak = max(self.peak_along[0]) if self.peak_along[0] else 0.0
        rep['断面统计'] = p_detail[0]['断面统计']
        rep['污染物统计'] = p_detail

        # ================= 计算设置 =================
        calc = {
            '事故河段序号': self.acc_no, '事故河段': self.acc_reach, '事故点桩号_m': self.chainage_m,
            '事故点所在计算段序号_从1起': self.src_idx + 1, '该段中心桩号_m': self.s_centers[self.src_idx],
            '排放时段_h': '%.3f~%.3f' % (self.t_start_h, self.t_start_h + self.duration_h),
            '事故河段沿程最大浓度_mg_L': round(along_peak, 4),
            '事故废水流量_m3_s': p1['q_acc'], '事故废水浓度_mg_L': p1['c_acc'],
            '事故发生时刻_h': self.t_start_h, '排放持续时间_h': self.duration_h,
            '一级衰减系数_1_d': p1['k_decay_d'], '超标阈值_mg_L': p1['threshold'],
            '设定源强总量_kg': self._ledger(p1)['设定源强总量_kg'],
            '流场时段_h': [_r(times[0] - self.dts[0] / 3600.0), times[-1]],
            '反应调用次数': self.n_react, '实际投放调用次数': self.polls[0]['n_inject_calls'],
            '返回rate动作数': self.n_rate_actions,
            '时间口径': ('每次调用覆盖 (t_h - dt_s/3600, t_h]；rate 立即计入该时刻。v2.0.0 起一级衰减按解析步 '
                         'rate=(c·exp(-k·dt)-c)/dt 给出（k 为秒单位衰减系数，dt=dt_s），并叠加源项；宿主按 dC=rate*dt、下限 0 执行。'),
            '污染物种类数': n_p,
            '预警阈值_mg_L': p1['warn'],
            '各污染物': [{'序号': pi + 1, '变量': p['var'], '事故废水流量_m3_s': p['q_acc'],
                          '事故废水浓度_mg_L': p['c_acc'], '一级衰减系数_1_d': p['k_decay_d'],
                          '有效衰减系数_1_d': round(p['k_eff_d'], 6),
                          '预警阈值_mg_L': p['warn'], '超标阈值_mg_L': p['threshold']}
                         for pi, p in enumerate(self.polls)],
            # ---- v2.0.0 追加
            '插件版本': VERSION,
            '参数指纹': self.fp,
            '参数指纹说明': '版本号 + 全部配置参数（含未启用参数）的 SHA-256 前 12 位，用于记录与比对两次计算的配置。',
            '生效参数': list(self.param_eff),
            '未生效或忽略参数': list(self.param_ign),
            '温度校正': {
                '是否启用': bool(self.temp_flag),
                '公式': 'k(T) = k_ref × θ^(T − T_ref)',
                '校正水温_C': self.temp_c, '参考温度_C': self.temp_ref_c, '温度系数theta': self.temp_theta,
                '说明': '一阶反应温度经验式；θ 与参考温度须依据资料/文献填写。v2.0.0 不预置 θ 经验值（默认 θ=1 即不校正），避免无依据取值。',
            },
            '两段式源强': {
                '是否启用': bool(self.stage_on),
                '前期时长_h': self.stage_tau_h, '后期倍数': self.stage_ratio,
                '说明': '启用后：排放开始后前期时长内按事故废水流量 q_acc 全量泄漏，之后按 q_acc×stage_ratio 泄漏至排放结束；设定源强总量按等效全量时长计算。',
            },
            '控制断面插值': {
                '是否启用': bool(self.interp_flag),
                '说明': '启用后，断面统计每项增列「线性插值统计」、过程线数据增列「线性插值断面_mg_L」；默认统计值仍为所在计算段浓度（段均值），口径不变。',
            },
            '指标口径': {
                '断面浓度': ('默认取控制断面所在计算段的浓度（段均值），不插值到桩号；可选 interp_section=1 时另按段中心浓度线性插值到断面桩号并列输出（越界取端点段值、不外推）。'),
                '峰值与历时': '按反应间隔离散采样统计；历时为超过阈值的采样间隔 dt_s 之和，分辨率等于反应间隔。',
                '预警与超标': 'C>预警阈值为预警，C>超标阈值为超标；预警历时统计全部 C>W（含超标时段）；任一阈值为0则该项不判定。',
                '超标倍数': '峰值浓度÷超标阈值，大于1即超过阈值。',
                '超标河长': '同一时刻事故河段内浓度>超标阈值的计算段长度之和（同时超标河长）；指标取全过程最大值，过程线见「事故河段超标与预警河长过程线」。',
                '最大超标距离': ('全过程中事故河段内超阈值计算段中心距事故排放点桩号的最大距离；按计算段中心计，仅统计事故河段。'
                                 'v2.0.0 另给出下游侧（中心桩号≥事故点）与上游侧分解，以及首次达到最大值的时刻。'),
                '一级衰减': ('v2.0.0 起每一反应间隔内按解析解 c→c·exp(-k·dt) 衰减，再叠加源项，仍以 rate 动作表达；'
                             '与 v1.1.1 显式欧拉 c−c·k·dt 的差为 O((k·dt)²)，默认参数与常见间隔下可忽略。'
                             '当某段衰减等效速率低于 −1000 mg/L/s（接口上限）时被截断并在「警告」提示。'),
                '断面通量': ('|所在计算段流量Q|×浓度C÷1000，即 kg/s（1 m³/s × 1 mg/L = 1 g/s）；峰值通量取全过程最大值；'
                             '累计通过质量=各反应间隔通量×dt_s 累加（kg），按绝对值计使往复流双向通过均累加，并含该变量初始背景浓度的贡献。'
                             'v2.0.0 另按流量正负拆分为下泄（Q>0）与上溯（Q<0）累计通过质量，并给出扣除背景的事故增量累计质量：'
                             '增量通量=|Q|×max(0, C−C_bg(t))/1000，背景取该断面首帧浓度（首帧反应后值，对应时刻为首帧 t_h）经同一衰减系数外推。'
                             '注意：该增量为逐时刻正部截断后的下界估计（往复流混合或背景高于事故前浓度时可能低估）。'),
                '质心与峰值滞后（v2.0.0）': ('「质心通过时刻_h」=Σ(t_i·C_i·dt_i)/Σ(C_i·dt_i)，取全时段 C>0 的采样，与是否设阈值无关；'
                                         '「超阈值质心通过时刻_h」仅取 C>超标阈值的采样；「峰值滞后首超预警_h / 峰值滞后首超阈值_h」=峰值时刻−首次超相应阈值的时刻。'
                                         '首次超预警/超阈值可早于事故发生时刻（上游来水背景），因此「自排放开始_h/min」为负值时表示排放前该断面已超阈值，不代表应急提前量。'),
                '时刻与触顶诊断（v2.0.0）': ('「最大超标河长时刻_h / 最大超标距离时刻_h / 最大预警河长时刻_h」为全过程内首次达到该最大值的反应时刻 t_h，'
                                        '「相对事故发生_h」= 该时刻 − t_start_h；「超标范围触及上游/下游边界」与「超标范围已触及事故河段边界」表明河段内统计值仅为下限。'
                                        '「末时刻剩余比例」= 末端末时刻浓度 ÷ 峰值浓度，超过 0.05 时给出「污染团尚未完全过境」警告。'),
                '质量账': ('插件自计：设定源强总量=q_acc·c_acc·等效全量时长；衰减去除量=反应前质量+本步入源−反应后质量（含界面截断到 0 的贡献）；'
                           '超存档未模拟投放量=max(设定源强总量−投放总量, 0)；质量守恒残差=进入水体总量−衰减去除量−插件净加质量（应≈0）。权威质量账以川泽结果页为准。'),
            },
            '模型说明': ('仅模拟特征污染物在冻结流场上的输运与一级衰减，不含事故废水水量对水位/流量的影响；'
                         '超标历时按反应间隔离散采样统计，分辨率等于反应间隔；默认参数为演示值，不是任何项目的源强。'
                         'v2.0.0 新增能力（插值、温度校正、两段式、时空矩阵）默认关闭；开启温度校正后 k 按 k_ref·θ^(T−T_ref) 变为有效衰减系数，'
                         '两段式源强后期按 stage_ratio 折减流量（浓度不变）。'),
        }
        rep['计算设置'] = calc

        # ================= 质量账 =================
        led1 = self._ledger(p1)
        rep['质量账_插件自计'] = {
            '说明': '按宿主公开口径 c_post = max(c + rate*dt, 0) 自计；权威质量账以川泽结果页为准。',
            '投放总量_kg': led1['投放总量_kg'], '进入水体总量_kg': led1['进入水体总量_kg'],
            '源强速率截断损失_kg': led1['源强速率截断损失_kg'], '衰减去除量_kg': led1['衰减去除量_kg'],
            '插件净加质量_kg': led1['插件净加质量_kg'],
            '设定源强总量_kg': led1['设定源强总量_kg'],
            '超存档未模拟投放量_kg': led1['超存档未模拟投放量_kg'],
            '质量守恒残差_kg': led1['质量守恒残差_kg'],
            '分污染物': {p['var']: self._ledger(p) for p in self.polls},
        }

        # ================= 过程线数据 =================
        def _proc_block(pi):
            b = {'序号': pi + 1, '变量': self.polls[pi]['var'],
                 '断面': {m['label']: list(self.series[pi][m['key']]) for m in self.monitors},
                 '通量_kg_s': {m['label']: [round(x, 9) for x in self.flux_series[pi][m['key']]] for m in self.monitors},
                 '下泄通量_kg_s': {m['label']: [round(x, 9) for x in self.flux_down[pi][m['key']]] for m in self.monitors},
                 '上溯通量_kg_s': {m['label']: [round(x, 9) for x in self.flux_up[pi][m['key']]] for m in self.monitors},
                 '扣除背景增量通量_kg_s': {m['label']: [round(x, 9) for x in self.inc_flux[pi][m['key']]] for m in self.monitors},
                 '超标河长_m': [round(x, 3) for x in self.exceed_len_hist[pi]],
                 '预警河长_m': [round(x, 3) for x in self.warn_len_hist[pi]]}
            if self.interp_flag:
                b['线性插值断面_mg_L'] = {m['label']: [round(x, 6) for x in self.interp_series[pi][m['key']]] for m in self.monitors}
            return b

        proc = {'t_h': times, '断面': {m['label']: list(self.series[0][m['key']]) for m in self.monitors},
                '通量_kg_s': {m['label']: [round(x, 9) for x in self.flux_series[0][m['key']]] for m in self.monitors},
                '下泄通量_kg_s': {m['label']: [round(x, 9) for x in self.flux_down[0][m['key']]] for m in self.monitors},
                '上溯通量_kg_s': {m['label']: [round(x, 9) for x in self.flux_up[0][m['key']]] for m in self.monitors},
                '扣除背景增量通量_kg_s': {m['label']: [round(x, 9) for x in self.inc_flux[0][m['key']]] for m in self.monitors},
                '超标河长_m': [round(x, 3) for x in self.exceed_len_hist[0]],
                '预警河长_m': [round(x, 3) for x in self.warn_len_hist[0]],
                '分污染物': [_proc_block(pi) for pi in range(n_p)]}
        rep['过程线数据'] = proc

        # ================= 时空矩阵（可选导出） =================
        if self.export_flag:
            frames = self.st_frames
            rep['时空矩阵'] = {
                '说明': '事故河段各计算段中心桩号 × 反应时刻 的浓度场（mg/L），行=时刻、列=计算段；'
                        '按反应间隔采样，帧数超过 %d 时等间隔抽稀一半并保留末帧（末时刻可能不严格等间隔）。' % MAX_FIELD_FRAMES,
                '事故河段': self.acc_reach,
                '桩号中心_m': [round(c, 2) for c in self.s_centers],
                '时刻_h': [round(t, 4) for t, _ in frames],
                '分污染物': {p['label']: {'变量': p['var'],
                                          '浓度_mg_L': [[round(x, 6) for x in v[pi]] for _, v in frames]}
                             for pi, p in enumerate(self.polls)},
            }

        # ================= 警告 =================
        warns = list(self.warnings)
        if p1['n_dry_calls'] > 0:
            warns.append('有 %d 次反应调用时事故点所在计算段的水体积为 0（干河段），这些时段未能投放污染物。'
                         % p1['n_dry_calls'])
        for pi, p in enumerate(self.polls):
            prefix = '' if pi == 0 else '%s（%s）' % (p['label'], p['var'])
            if p['rate_loss_g'] > 1e-6:
                warns.append('%s源强速率超过接口上限 1000 mg/L/s，被截掉 %.4f kg，实际进入水体的量少于设定源强。'
                             % (prefix, p['rate_loss_g'] / 1000.0))
            if p['n_decay_clamp'] > 0:
                warns.append('%s衰减项有 %d 个「河段×计算段×时刻」超过接口速率上限 −1000 mg/L/s 被截断，衰减去除量偏小、浓度可能偏高；建议减小反应间隔后复算。'
                             % (prefix, p['n_decay_clamp']))
            if p['threshold'] > 0.0:
                if self.touch_up[pi]:
                    warns.append('%s超标范围已触及事故河段上游边界（河段起点），河段内超标河长、最大超标距离为下限值，实际影响可能波及上游河段；请结合上游控制断面判断。' % prefix)
                if self.touch_down[pi]:
                    warns.append('%s超标范围已触及事故河段下游边界（河段末端），河段内超标河长、最大超标距离为下限值，污染团可能继续向下游输移；请结合下游控制断面判断。' % prefix)
            e = stats[pi]['end']
            if e['末时刻剩余比例'] is not None and e['末时刻剩余比例'] > TAIL_FRAC_WARN and e['峰值_mg/L'] > 0.0:
                warns.append('%s末端断面末时刻浓度仍为峰值的 %.1f%%（超过 %.0f%%），污染团尚未完全过境，模拟时段可能不足；末端累计通过质量偏小，峰值可能尚未出现，建议延长流场时段后复算。'
                             % (prefix, e['末时刻剩余比例'] * 100.0, TAIL_FRAC_WARN * 100.0))
        rep['警告'] = warns
        rep['内部错误'] = list(self.internal_errors)

        # ================= 应急解读（报告摘录文本） =================
        rep['应急解读'] = {
            '报告摘录': self._summary_text(p1, end1, stats[0]),
            '口径提示': '「报告摘录」仅汇总本次计算输入的源强、阈值与输出指标，供起草应急章节时引用；阈值及其达标判定依据须另行核实，插件不内置标准限值。',
        }
        return rep
