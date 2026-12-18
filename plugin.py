# -*- coding: utf-8 -*-
"""川泽步进插件（接口 1.1）：事故排放 / 突发水污染应急情景（v1.1.1）。

作者：金金金金周　｜　反馈：jinjinjinjinzhou@foxmail.com　｜　许可：见随包 LICENSE.md

v1.1.1 与 v1.1.0 的计算逻辑、参数和结果完全相同，只更新署名、联系方式、许可信息与版本号。

v1.1.0 在 v1.0.0 基础上新增（旧参数、旧结果键全部保留）：
  1. 应急指标增强：事故河段超标河长（随时间过程 + 全过程最大值）、最大超标距离、
     监测断面峰值通量（kg/s）与累计通过质量（kg）、峰值超标倍数；
  2. 双阈值分级：预警阈值 warn_threshold_mg_l 与超标阈值 threshold_mg_l，
     分别给出首次/末次到达时刻与历时（预警历时统计 C>W，含超标时段）；
     0 表示该项不判定；两者均设置时 W 不得高于 T；
  3. 多污染物：最多 3 种自带变量（事故污染物/事故污染物2/事故污染物3），
     各自源强（废水流量、浓度）、一级衰减系数、预警与超标阈值，共用事故河段、
     排放桩号、起止时刻与持续时长。n_pollutants=1（默认）时与 v1.0 行为一致，
     第 2、3 种变量不参与反应（不投放、不衰减）。

边界
----
* 只算污染物浓度场，不改水流；事故废水的水量冲击不在本插件范围内。
* 不内置任何标准限值，阈值须由用户按受纳水体类别、执行标准与特征污染物自填。
* 默认参数只是演示值，不是任何项目的源强。进入环评报告前须复核水文工况、
  源强、衰减系数与适用性。
* 断面浓度取所在计算段浓度（段均值），不插值到桩号；通量按所在计算段
  |Q|×C 估算；超标河长与最大超标距离只统计事故河段，下游河段看控制断面。

时间口径（已在川泽 V2.1.262 实机核实）
--------------------------------------
物质输运阶段每过一个反应间隔 dt_s 调用一次 react(state)，state['t_h']
是本次调用对应的时刻。本次调用返回的 rate 立即计入本时刻：dC = rate * dt_s，
结果不低于 0。排放时段 [t_start, t_start+duration] 与本调用覆盖区间
(t_h - dt_s/3600, t_h] 重叠的部分才投放，重叠不足一个间隔时按比例折算。
"""
import bisect
import math

from devkit import Plugin, chart_profile, chart_series

VAR_NAMES = ('事故污染物', '事故污染物2', '事故污染物3')
SEC_PER_DAY = 86400.0
MAX_RATE = 1000.0           # 公开契约 RATE_LIMIT：单个 rate 绝对值上限（单位/秒）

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


class AccidentSpill(Plugin):
    """事故排放应急情景（接口 1.1，自带变量 + rate 动作；v1.1.1 双阈值/多污染物，署名 金金金金周）。"""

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
        self.series = []            # [污染物序号][断面key] -> 浓度过程
        self.flux_series = []       # [污染物序号][断面key] -> 通量过程 kg/s
        self.peak_along = []        # [污染物序号] -> 事故河段各段历史最大浓度
        self.last_post = []         # [污染物序号] -> 末时刻事故河段浓度
        self.last_t = None
        self.exceed_len_hist = []   # [污染物序号] -> 各时刻超标段长之和 m
        self.warn_len_hist = []     # [污染物序号] -> 各时刻预警段长之和 m
        self.max_exceed_len = []
        self.max_warn_len = []
        self.max_exceed_dist = []
        self.n_react = 0
        self.n_rate_actions = 0
        self._warned_q = False

    def on_attach(self, network):
        super().on_attach(network)
        self._reset()
        try:
            self._setup(network or {})
            self.ready = True
        except ConfigError as exc:
            self.error = str(exc)

    def _setup(self, network):
        reaches = list(network.get('reaches') or [])
        if not reaches:
            raise ConfigError('河网描述里没有河段，无法布置事故源。')
        cfg = dict(DEFAULTS)
        cfg.update(self.config or {})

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
                'decay_g': 0.0, 'net_g': 0.0,
                'n_inject_calls': 0, 'n_dry_calls': 0, '_warned_euler': False,
            })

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
        self.peak_along = [[0.0] * ns for _ in range(np_)]
        self.last_post = [None] * np_
        self.exceed_len_hist = [[] for _ in range(np_)]
        self.warn_len_hist = [[] for _ in range(np_)]
        self.max_exceed_len = [0.0] * np_
        self.max_warn_len = [0.0] * np_
        self.max_exceed_dist = [0.0] * np_

        # ---- 监测断面
        self.monitors = [{'key': 'end', 'label': '%s末端' % self.acc_reach, 'short': '末端',
                          'reach': self.acc_reach, 'index': ns - 1, 'chainage': self.acc_length,
                          'center': self.s_centers[ns - 1]}]
        span_h = float(network.get('duration_h') or 0.0)
        if span_h > 0 and self.t_start_h >= span_h - 1e-9:
            self.warnings.append('事故发生时刻 %.3f h 不早于流场存档结束时刻 %.3f h，本次计算没有投放污染物。'
                                 % (self.t_start_h, span_h))
        elif span_h > 0 and self.t_start_h + self.duration_h > span_h + 1e-9:
            self.warnings.append('事故排放时段超出流场存档结束时刻 %.3f h，只模拟到存档末时刻。' % span_h)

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
            self.monitors.append({'key': 's%d' % i, 'label': '控制断面%d' % i, 'short': '断面%d' % i,
                                  'reach': r['name'], 'index': idx, 'chainage': ch,
                                  'center': 0.5 * (cchain[idx] + cchain[idx + 1])})
        for pi in range(np_):
            for m in self.monitors:
                self.series[pi][m['key']] = []
                self.flux_series[pi][m['key']] = []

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

    def _react(self, state):
        t_h = float(state.get('t_h'))
        dt = float(state.get('dt_s'))
        if not (math.isfinite(t_h) and math.isfinite(dt)) or dt <= 0:
            return None
        reaches = state.get('reaches') or {}
        if not reaches:
            return None

        # ---- 本次调用覆盖 (t_h - dt_h, t_h]，与排放时段的重叠比例
        dt_h = dt / 3600.0
        t0 = self.t_start_h
        t1 = self.t_start_h + self.duration_h
        overlap = min(t_h, t1) - max(t_h - dt_h, t0)
        frac = 0.0
        if overlap > 0.0:
            frac = overlap / dt_h
            if frac > 1.0 - 1e-4:       # t_h 是四舍五入过的，贴边时按整步算
                frac = 1.0
            elif frac < 1e-4:           # 贴边另一侧：只是 t_h 舍入造成的极小重叠，不投放
                frac = 0.0
            frac = max(0.0, min(1.0, frac))

        acts = []
        post_all = {}                   # 河段名 -> {污染物序号: 反应后浓度列表}
        for name, r in reaches.items():
            try:
                vars_ = r['vars']
                vol = r['volume']
            except (KeyError, TypeError):
                continue
            post_map = {}
            for pi, p in enumerate(self.polls):
                c_before = vars_.get(p['var']) if hasattr(vars_, 'get') else None
                if c_before is None:
                    continue
                n = min(len(c_before), len(vol))
                if n <= 0:
                    continue
                rates = [0.0] * n
                k_s = p['k_decay_d'] / SEC_PER_DAY

                # 一级衰减：所有河段、所有段（包括背景浓度）
                if k_s > 0.0:
                    if k_s * dt > 0.1 and not p['_warned_euler']:
                        p['_warned_euler'] = True
                        prefix = '' if pi == 0 else '%s（%s）' % (p['label'], p['var'])
                        self.warnings.append('%s衰减系数与反应间隔的乘积 k*dt=%.3f 较大，显式欧拉衰减步的精度会下降，'
                                             '建议减小反应间隔后复算。' % (prefix, k_s * dt))
                    for j in range(n):
                        c = float(c_before[j])
                        if c <= 0.0:
                            continue
                        want = k_s * c
                        rates[j] = -want if want <= MAX_RATE else -MAX_RATE

                # 事故源项：仅事故河段的事故点所在计算段
                inj_mass_seg = 0.0
                if frac > 0.0 and name == self.acc_reach and self.src_idx < n:
                    j = self.src_idx
                    v = float(vol[j])
                    if v > 0.0:
                        want_rate = frac * p['q_acc'] * p['c_acc'] / v     # (g/s)/m³ = mg/L/s
                        p['intended_g'] += frac * p['q_acc'] * p['c_acc'] * dt
                        room = MAX_RATE - rates[j]
                        use = want_rate if want_rate <= room else max(room, 0.0)
                        rates[j] += use
                        inj_mass_seg = use * dt * v
                        p['applied_g'] += inj_mass_seg
                        p['rate_loss_g'] += (want_rate - use) * dt * v
                        p['n_inject_calls'] += 1
                    else:
                        p['n_dry_calls'] += 1

                if any(x != 0.0 for x in rates):
                    acts.append({'type': 'rate', 'variable': p['var'], 'reach': name, 'values': rates})
                    self.n_rate_actions += 1

                # 记录本时刻反应后的浓度（与宿主存帧口径一致：c + rate*dt，下限 0）
                post = [0.0] * n
                for j in range(n):
                    c = float(c_before[j])
                    v_raw = c + rates[j] * dt
                    c_post = v_raw if v_raw > 0.0 else 0.0
                    post[j] = c_post
                    mass_before = c * float(vol[j])
                    mass_after = c_post * float(vol[j])
                    seg_inj = inj_mass_seg if (name == self.acc_reach and j == self.src_idx) else 0.0
                    p['net_g'] += mass_after - mass_before
                    p['decay_g'] += mass_before + seg_inj - mass_after
                post_map[pi] = post
            if post_map:
                post_all[name] = post_map

        # ---- 监测断面取值（所在计算段浓度）与通量
        self.times.append(t_h)
        self.dts.append(dt)
        for m in self.monitors:
            post_map = post_all.get(m['reach']) or {}
            q_reach = None
            for pi in range(len(self.polls)):
                post = post_map.get(pi)
                idx = m['index']
                val = post[idx] if (post is not None and idx < len(post)) else 0.0
                self.series[pi][m['key']].append(val)
                if q_reach is None:
                    r = reaches.get(m['reach'])
                    Q = r.get('Q') if isinstance(r, dict) else None
                    try:
                        q_reach = abs(float(Q[idx])) if (Q is not None and idx < len(Q)) else 0.0
                    except (TypeError, ValueError):
                        q_reach = 0.0
                    if q_reach <= 0.0 and not self._warned_q:
                        self._warned_q = True
                        self.warnings.append('监测断面所在计算段流量读数为 0 或缺失，断面通量与累计通过质量按 0 计；'
                                             '请确认该断面在当前流场时段内是否有流量。')
                self.flux_series[pi][m['key']].append(q_reach * val / 1000.0)   # kg/s

        # ---- 事故河段超标/预警河长与最大超标距离
        acc_map = post_all.get(self.acc_reach) or {}
        for pi, p in enumerate(self.polls):
            post_acc = acc_map.get(pi)
            ex_len = 0.0
            w_len = 0.0
            if post_acc is not None:
                m_peak = self.peak_along[pi]
                for j in range(len(post_acc)):
                    if j >= len(m_peak):
                        break
                    c = post_acc[j]
                    if c > m_peak[j]:
                        m_peak[j] = c
                    T = p['threshold']
                    W = p['warn']
                    if T > 0.0 and c > T:
                        ex_len += self.seg_lengths[j]
                        dist = abs(self.s_centers[j] - self.chainage_m)
                        if dist > self.max_exceed_dist[pi]:
                            self.max_exceed_dist[pi] = dist
                    if W > 0.0 and c > W:
                        w_len += self.seg_lengths[j]
                self.last_post[pi] = list(post_acc)
                if ex_len > self.max_exceed_len[pi]:
                    self.max_exceed_len[pi] = ex_len
                if w_len > self.max_warn_len[pi]:
                    self.max_warn_len[pi] = w_len
            self.exceed_len_hist[pi].append(ex_len)
            self.warn_len_hist[pi].append(w_len)
        if acc_map:
            self.last_t = t_h
        self.n_react += 1
        return acts

    # ------------------------------------------------------------------ 结果
    def _monitor_stats(self, pi, mkey):
        """单个污染物、单个监测断面的全过程统计。"""
        p = self.polls[pi]
        vals = self.series[pi].get(mkey) or []
        flux = self.flux_series[pi].get(mkey) or []
        times = self.times
        dts = self.dts
        out = {'峰值_mg/L': 0.0, '峰值时刻_h': None, '末时刻浓度_mg/L': 0.0,
               '预警阈值': p['warn'], '首次超预警_h': None, '末次超预警_h': None, '预警历时_h': None,
               '超标阈值': p['threshold'], '首次超阈值_h': None, '末次超阈值_h': None, '超标历时_h': None,
               '超标倍数': None, '峰值通量_kg_s': 0.0, '峰值通量时刻_h': None, '累计通过质量_kg': 0.0}
        if not vals:
            return out
        peak = max(vals)
        out['峰值_mg/L'] = peak
        out['末时刻浓度_mg/L'] = vals[-1]
        if peak > 0.0:
            out['峰值时刻_h'] = times[vals.index(peak)]
        W = p['warn']
        if W > 0.0:
            dur = 0.0
            first = last = None
            for i, v in enumerate(vals):
                if v > W:
                    dur += dts[i]
                    if first is None:
                        first = times[i]
                    last = times[i]
            out['首次超预警_h'] = first
            out['末次超预警_h'] = last
            out['预警历时_h'] = dur / 3600.0
        T = p['threshold']
        if T > 0.0:
            dur = 0.0
            first = last = None
            for i, v in enumerate(vals):
                if v > T:
                    dur += dts[i]
                    if first is None:
                        first = times[i]
                    last = times[i]
            out['首次超阈值_h'] = first
            out['末次超阈值_h'] = last
            out['超标历时_h'] = dur / 3600.0
            out['超标倍数'] = peak / T
        if flux:
            pf = max(flux)
            out['峰值通量_kg_s'] = pf
            if pf > 0.0:
                out['峰值通量时刻_h'] = times[flux.index(pf)]
            out['累计通过质量_kg'] = sum(f * dts[i] for i, f in enumerate(flux))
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
             '累计通过质量_kg': round(st['累计通过质量_kg'], 4)}
        return d

    def _ledger(self, p):
        return {'投放总量_kg': _r(p['intended_g'] / 1000.0), '进入水体总量_kg': _r(p['applied_g'] / 1000.0),
                '源强速率截断损失_kg': _r(p['rate_loss_g'] / 1000.0), '衰减去除量_kg': _r(p['decay_g'] / 1000.0),
                '插件净加质量_kg': _r(p['net_g'] / 1000.0)}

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
        # 旧字段的名称与口径不变，只是部分从顶层移到「污染物统计」「「断面统计」「计算设置」「质量账_插件自计」。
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
        # 第 2、3 种污染物不再各占一列：宿主表格在 1920 宽屏下约 9 个插件列就到头，
        # 多出的列会把整页撑宽。各污染物的峰值、时刻、历时、通量、质量、超标河长等
        # 全部在「污染物统计」里逐种给出，浓度过程线图也同时画出所有已启用污染物。

        # ================= 图表 =================
        charts = []
        if n_p == 1:
            end_series = {'末端断面（%s）' % self.acc_reach: self.series[0]['end']}
        else:
            end_series = {self.polls[pi]['var']: self.series[pi]['end'] for pi in range(n_p)}
        charts.append(chart_series('事故河段末端浓度过程线', times, end_series, unit='mg/L', x_label='时间 h'))

        sec_mon = [m for m in self.monitors if m['key'] != 'end']
        if sec_mon:
            ctrl_series = {}
            if n_p == 1:
                for m in sec_mon:
                    ctrl_series[m['label']] = self.series[0][m['key']]
            else:
                for pi in range(n_p):
                    for m in sec_mon:
                        ctrl_series['%s-%s' % (self.polls[pi]['label'], m['label'])] = self.series[pi][m['key']]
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

        ex_series = {}
        for pi, p in enumerate(self.polls):
            if p['threshold'] > 0.0:
                name = (p['label'] + '超标河长') if n_p > 1 else '超标河长'
                ex_series[name] = [round(x, 2) for x in self.exceed_len_hist[pi]]
        if ex_series:
            charts.append(chart_series('事故河段超标河长过程线', times, ex_series, unit='m', x_label='时间 h'))

        flux_s = {}
        if n_p == 1:
            flux_s['末端通量'] = self.flux_series[0]['end']
        else:
            for pi in range(n_p):
                flux_s[self.polls[pi]['label'] + '末端通量'] = self.flux_series[pi]['end']
        charts.append(chart_series('事故河段末端通量过程线', times, flux_s, unit='kg/s', x_label='时间 h'))
        rep['charts'] = charts

        # ================= 嵌套明细 =================
        p_detail = []
        for pi, p in enumerate(self.polls):
            e = stats[pi]['end']
            mon_detail = [self._monitor_detail(pi, m, stats[pi][m['key']]) for m in self.monitors]
            led = self._ledger(p)
            pd = {
                '序号': pi + 1, '变量': p['var'], '名称': p['label'],
                '事故废水流量_m3_s': p['q_acc'], '事故废水浓度_mg_L': p['c_acc'],
                '一级衰减系数_1_d': p['k_decay_d'], '预警阈值_mg_L': p['warn'], '超标阈值_mg_L': p['threshold'],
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
                '设定源强总量_kg': round(p['q_acc'] * p['c_acc'] * self.duration_h * 3600.0 / 1000.0, 4),
                '投放总量_kg': led['投放总量_kg'], '进入水体总量_kg': led['进入水体总量_kg'],
                '源强速率截断损失_kg': led['源强速率截断损失_kg'], '衰减去除量_kg': led['衰减去除量_kg'],
                '插件净加质量_kg': led['插件净加质量_kg'],
                '实际投放调用次数': p['n_inject_calls'],
                '断面统计': mon_detail,
            }
            p_detail.append(pd)

        along_peak = max(self.peak_along[0]) if self.peak_along[0] else 0.0
        # v1.1.0 起这三项不再放顶层（字符串也会被宿主画成列），改放「计算设置」「污染物统计」。
        rep['断面统计'] = p_detail[0]['断面统计']
        rep['污染物统计'] = p_detail

        calc = {
            '事故河段序号': self.acc_no, '事故河段': self.acc_reach, '事故点桩号_m': self.chainage_m,
            '事故点所在计算段序号_从1起': self.src_idx + 1, '该段中心桩号_m': self.s_centers[self.src_idx],
            '排放时段_h': '%.3f~%.3f' % (self.t_start_h, self.t_start_h + self.duration_h),
            '事故河段沿程最大浓度_mg_L': round(along_peak, 4),
            '事故废水流量_m3_s': p1['q_acc'], '事故废水浓度_mg_L': p1['c_acc'],
            '事故发生时刻_h': self.t_start_h, '排放持续时间_h': self.duration_h,
            '一级衰减系数_1_d': p1['k_decay_d'], '超标阈值_mg_L': p1['threshold'],
            '设定源强总量_kg': round(p1['q_acc'] * p1['c_acc'] * self.duration_h * 3600.0 / 1000.0, 4),
            '流场时段_h': [_r(times[0] - self.dts[0] / 3600.0), times[-1]],
            '反应调用次数': self.n_react, '实际投放调用次数': self.polls[0]['n_inject_calls'],
            '返回rate动作数': self.n_rate_actions,
            '时间口径': '每次调用覆盖 (t_h - dt_s/3600, t_h]；rate 立即计入该时刻，dC = rate*dt_s，下限 0。',
            # ---- v1.1.0
            '污染物种类数': n_p,
            '预警阈值_mg_L': p1['warn'],
            '各污染物': [{'序号': pi + 1, '变量': p['var'], '事故废水流量_m3_s': p['q_acc'],
                          '事故废水浓度_mg_L': p['c_acc'], '一级衰减系数_1_d': p['k_decay_d'],
                          '预警阈值_mg_L': p['warn'], '超标阈值_mg_L': p['threshold']}
                         for pi, p in enumerate(self.polls)],
            '指标口径': {
                '断面浓度': '取控制断面所在计算段的浓度（段均值），不插值到桩号。',
                '峰值与历时': '按反应间隔离散采样统计；历时为超过阈值的采样间隔 dt_s 之和，分辨率等于反应间隔。',
                '预警与超标': 'C>预警阈值为预警，C>超标阈值为超标；预警历时统计全部 C>W（含超标时段）；任一阈值为0则该项不判定。',
                '超标倍数': '峰值浓度÷超标阈值，大于1即超过阈值。',
                '超标河长': '同一时刻事故河段内浓度>超标阈值的计算段长度之和（同时超标河长）；指标取全过程最大值，过程线见「事故河段超标河长过程线」。',
                '最大超标距离': '全过程中事故河段内超阈值计算段中心距事故排放点桩号的最大距离；按计算段中心计，仅统计事故河段。',
                '断面通量': '|所在计算段流量Q|×所在计算段浓度C（m³/s×mg/L=kg/s再÷1000? 见下）',
            },
            '模型说明': ('仅模拟特征污染物在冻结流场上的输运与一级衰减，不含事故废水水量对水位/流量的影响；'
                         '超标历时按反应间隔离散采样统计，分辨率等于反应间隔；默认参数为演示值。'),
        }
        # 通量单位换算：Q(m3/s)*C(mg/L)=Q*C g/s = Q*C/1000 kg/s
        calc['指标口径']['断面通量'] = ('|所在计算段流量Q|×浓度C÷1000，即 kg/s（1 m³/s × 1 mg/L = 1 g/s）；'
                                        '峰值通量取全过程最大值；累计通过质量=各反应间隔通量×dt_s 累加（kg），'
                                        '按绝对值计使往复流双向通过均累加，并含该变量初始背景浓度的贡献。')
        rep['计算设置'] = calc

        led1 = self._ledger(p1)
        rep['质量账_插件自计'] = {
            '说明': '按宿主公开口径 c_post = max(c + rate*dt, 0) 自计；权威质量账以川泽结果页为准。',
            '投放总量_kg': led1['投放总量_kg'], '进入水体总量_kg': led1['进入水体总量_kg'],
            '源强速率截断损失_kg': led1['源强速率截断损失_kg'], '衰减去除量_kg': led1['衰减去除量_kg'],
            '插件净加质量_kg': led1['插件净加质量_kg'],
            '分污染物': {p['var']: self._ledger(p) for p in self.polls},
        }

        proc = {'t_h': times, '断面': {m['label']: self.series[0][m['key']] for m in self.monitors},
                '通量_kg_s': {m['label']: [round(x, 9) for x in self.flux_series[0][m['key']]] for m in self.monitors},
                '超标河长_m': [round(x, 3) for x in self.exceed_len_hist[0]],
                '预警河长_m': [round(x, 3) for x in self.warn_len_hist[0]],
                '分污染物': []}
        for pi, p in enumerate(self.polls):
            proc['分污染物'].append({
                '序号': pi + 1, '变量': p['var'],
                '断面': {m['label']: self.series[pi][m['key']] for m in self.monitors},
                '通量_kg_s': {m['label']: [round(x, 9) for x in self.flux_series[pi][m['key']]] for m in self.monitors},
                '超标河长_m': [round(x, 3) for x in self.exceed_len_hist[pi]],
                '预警河长_m': [round(x, 3) for x in self.warn_len_hist[pi]],
            })
        rep['过程线数据'] = proc

        warns = list(self.warnings)
        if p1['n_dry_calls'] > 0:
            warns.append('有 %d 次反应调用时事故点所在计算段的水体积为 0（干河段），这些时段未能投放污染物。'
                         % p1['n_dry_calls'])
        for pi, p in enumerate(self.polls):
            if p['rate_loss_g'] > 1e-6:
                prefix = '' if pi == 0 else '%s（%s）' % (p['label'], p['var'])
                warns.append('%s源强速率超过接口上限 1000 mg/L/s，被截掉 %.4f kg，实际进入水体的量少于设定源强。'
                             % (prefix, p['rate_loss_g'] / 1000.0))
        rep['警告'] = warns
        rep['内部错误'] = list(self.internal_errors)
        return rep
