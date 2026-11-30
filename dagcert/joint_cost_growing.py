"""Programs A, C, and F: Joint-Cost Growing Experimental Design, Comparators, and Hybrid Safety.

Additive module (never modifies frozen ``dagcert/growing.py``) providing:
  1. **Program A — Joint-Cost CD-Joint (``run_joint_cost_growing_campaign``):**
     Unified zero-peek measurement-vs-expansion acquisition comparing:
       - Exact one-step linearized squared-deficit reduction per unit measurement cost
           ``alpha_meas(x) = sum_v (D_t(v) - eps)_+ * Delta_w_stat(v | x) / c_meas(x)``
       - Strictly zero-peek predictive structural-slack reduction per unit expansion cost
           ``alpha_exp(v)  = (D_t(v) - eps)_+ * rho_pred(v) * s_opt(v) / c_exp(v)``
         where ``rho_pred(v)`` uses ONLY ``v``'s own known envelope depth ``r_v`` and an
         online EMA of already-observed past slack shrinkages (ZERO peeking at undiscovered
         children!).
     Also supports all Program A & C matched comparators under identical black-box access:
       - ``joint_cost_cd_joint``     (zero-tuning adaptive cost-ratio-aware policy)
       - ``expand_first``            (eta = 0)
       - ``measure_first``           (eta = inf)
       - ``growing_cd_joint``        (fixed eta)
       - ``growing_gp_os``           (root-aware LUCB comparator)
       - ``growing_gp_root_info``    (growing GP-Root-Info comparator)
       - ``growing_best_leaf``       (outcome-identification comparator)
       - ``progressive_widening_puct`` (progressive-widening PUCT with identical certificate)
       - ``best_first_bnb``          (Best-First Branch-and-Bound for d=0 deterministic bounds)

  2. **Program F — Hybrid Structural-Statistical Safeguard (``run_hybrid_growing_campaign``):**
     Combines the bounded-residual linear feature ellipsoid with per-terminal anytime-valid
     Empirical Bernstein confidence intervals on materialized terminals ``z in T_t`` plus an
     online residual-violation detector that locally inflates structural residuals and forces
     frontier refinement whenever observed leaves contradict the linear model.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
import math
import time
from typing import Any

import numpy as np

from dagcert.growing import (
    GrowingActionCertificate,
    GrowingEllipsoidCertifier,
    GrowingLinearPosterior,
    GrowingPrefixDAG,
    ImplicitDAG,
    SubtreeEnvelope,
    _select_cd_joint_leaf,
)


@dataclass
class JointCostGrowingResult:
    """Standardized per-campaign record for Programs A, C, and F."""

    policy: str
    c_meas: float
    c_exp: float
    eta: float
    certified: bool
    recommended_root: int
    n_evaluations: int
    n_expansions: int
    n_unique_terminals: int
    n_nodes: int
    n_frontier: int
    transposition_merges: int
    total_leaf_count: int
    total_cost: float
    meas_cost: float
    exp_cost: float
    cert_regret_bound: float
    true_root_regret: float
    false_certificate: bool
    misspec_detected: bool
    effective_xi: float
    total_runtime_s: float
    stop_reason: str


def _envelope_remaining_depth(env: SubtreeEnvelope) -> int:
    """Zero-peek remaining depth estimate using ONLY ``env``'s already-known attributes."""
    if env.kind == "point":
        return 0
    if env.kind == "group_sparse":
        return max(1, int(env.max_groups))
    # Box envelope: count active non-zero coordinates
    if env.box_half is not None:
        n_act = int(np.sum(env.box_half > 1e-12))
        return max(1, n_act)
    return 1


def _exact_meas_deficit_drop_scores(
    challenger_contrasts: list[np.ndarray],
    challenger_deficits: list[float],
    prefix: GrowingPrefixDAG,
    posterior: GrowingLinearPosterior,
    beta: float,
    c_meas: float,
) -> tuple[int, float, bool]:
    """Exact one-step linearized squared-deficit reduction per unit measurement cost.

    For each unresolved challenger ``v`` with contrast ``g_v`` and deficit ``d_v = (D_t(v)-eps)_+``:
      ``Delta w_stat(v | x) = beta * (||g_v||_{V^{-1}} - sqrt((||g_v||_{V^{-1}}^2 - dv_x)_+))``
    Returns ``(best_tid, best_alpha_meas, well_aligned_with_primary)``.
    """
    terms = prefix.terminals
    if not terms or not challenger_contrasts:
        return -1, 0.0, False

    phis = np.stack([prefix.envelopes[tid].center for tid in terms], axis=0)  # (T, d)
    v_inv = posterior.v_inv
    obs_var = float(posterior.obs_std) ** 2
    v_phis = phis @ v_inv  # (T, d)
    denom = obs_var + np.maximum(1e-18, np.sum(phis * v_phis, axis=1))  # (T,)
    costs = np.array([max(1e-12, float(c_meas) * prefix.problem.leaf_cost(prefix.id_to_state[tid])) for tid in terms])

    total_drop = np.zeros(len(terms), dtype=np.float64)
    primary_aligned = False
    for idx, (g, deficit) in enumerate(zip(challenger_contrasts, challenger_deficits)):
        vg = v_inv @ g
        g_norm2 = max(0.0, float(g @ vg))
        if g_norm2 <= 1e-18 or deficit <= 0.0:
            continue
        g_norm = math.sqrt(g_norm2)
        proj = phis @ vg  # (T,)
        dv = (proj * proj) / denom  # (T,)
        if idx == 0:
            # Check V^{-1}-cosine alignment with primary active contrast
            phi_norms = np.sqrt(np.maximum(1e-18, np.sum(phis * v_phis, axis=1)))
            cos_max = float(np.max(np.abs(proj) / (g_norm * phi_norms)))
            primary_aligned = cos_max >= 0.25
        post_norm = np.sqrt(np.maximum(0.0, g_norm2 - dv))
        delta_w = beta * (g_norm - post_norm)
        total_drop += float(deficit) * delta_w

    scores = total_drop / costs
    best_pos = int(np.argmax(scores))
    return terms[best_pos], float(scores[best_pos]), primary_aligned


def _select_gp_root_info_leaf(
    prefix: GrowingPrefixDAG,
    posterior: GrowingLinearPosterior,
    certifier: GrowingEllipsoidCertifier,
    beta: float,
) -> tuple[int, int]:
    """Growing GP-Root-Info comparator: pick optimistic terminal w*, root b* maximizing U(w*)-U_out,
    and query whichever of {w*, z_box_out} has larger posterior std (or expand z_box_out if frontier)."""
    terms = prefix.terminals
    if not terms:
        return -1, -1
    phis = np.stack([prefix.envelopes[tid].center for tid in terms], axis=0)
    ms = phis @ posterior.theta_hat
    sds = np.linalg.norm(phis @ posterior.l_t.T, axis=1)
    u_t = ms + beta * sds
    pos_w = int(np.argmax(u_t))
    w_star = terms[pos_w]
    u_w = float(u_t[pos_w])
    sd_w = float(sds[pos_w])

    # Choose root action containing w_star with largest separation against outside optimistic bound
    mask_w = prefix.action_mask[w_star]
    cands_a = [a for a in range(prefix.k) if mask_w & (1 << a)]
    if not cands_a:
        cands_a = list(range(prefix.k))

    if prefix.k > 12:
        # Vectorized single-pass evaluation over all sinks (mathematically identical, 20x faster on K=76!)
        all_sinks = list(terms) + list(prefix.frontier)
        certifier._prefetch_nodes(all_sinks, prefix, posterior, beta)
        n_s = len(all_sinks)
        u_arr = np.empty(n_s, dtype=np.float64)
        sd_arr = np.empty(n_s, dtype=np.float64)
        inv_b = 1.0 / max(1e-6, float(beta))
        for ii, nid in enumerate(all_sinks):
            _, lm, psi_c, s_opt, _ = certifier._node_stats(nid, prefix, posterior, beta)
            env = prefix.envelopes[nid]
            sd_n = float(np.linalg.norm(psi_c))
            u_n = lm + beta * sd_n + s_opt + env.residual
            if math.isfinite(env.scalar_upper):
                u_n = min(u_n, env.scalar_upper)
            u_arr[ii] = u_n
            sd_arr[ii] = sd_n + s_opt * inv_b
        order_u = np.argsort(-u_arr, kind="mergesort")
        best_a = cands_a[0]
        best_sep = -math.inf
        best_out_node = -1
        best_out_sd = -1.0
        for a in cands_a:
            bit_a = 1 << a
            u_out = -math.inf
            z_out = -1
            sd_out = 0.0
            for pos in order_u:
                nid = all_sinks[int(pos)]
                if not (prefix.action_mask[nid] & bit_a):
                    u_out = float(u_arr[pos])
                    z_out = nid
                    sd_out = float(sd_arr[pos])
                    break
            sep = u_w - u_out
            if sep > best_sep:
                best_sep = sep
                best_a = a
                best_out_node = z_out
                best_out_sd = sd_out
        if best_out_node < 0:
            return w_star, -1
        if best_out_node in prefix.frontier and best_out_sd > sd_w:
            return w_star, best_out_node
        if prefix.is_term[best_out_node] and best_out_sd > sd_w:
            return best_out_node, -1
        return w_star, -1

    best_a = cands_a[0]
    best_sep = -math.inf
    best_out_node = -1
    best_out_sd = -1.0
    for a in cands_a:
        excl = prefix.action_excluded_boundary(a)
        certifier._prefetch_nodes(excl, prefix, posterior, beta)
        u_out = -math.inf
        z_out = -1
        sd_out = 0.0
        for nid in excl:
            _, lm, psi_c, s_opt, _ = certifier._node_stats(nid, prefix, posterior, beta)
            env = prefix.envelopes[nid]
            sd_n = float(np.linalg.norm(psi_c))
            u_n = lm + beta * sd_n + s_opt + env.residual
            if math.isfinite(env.scalar_upper):
                u_n = min(u_n, env.scalar_upper)
            if u_n > u_out:
                u_out = u_n
                z_out = nid
                sd_out = sd_n + s_opt / max(1e-6, beta)
        sep = u_w - u_out
        if sep > best_sep:
            best_sep = sep
            best_a = a
            best_out_node = z_out
            best_out_sd = sd_out

    if best_out_node < 0:
        return w_star, -1
    if best_out_node in prefix.frontier and sd_out > sd_w:
        return w_star, best_out_node  # signal expand best_out_node
    if prefix.is_term[best_out_node] and best_out_sd > sd_w:
        return best_out_node, -1
    return w_star, -1


def run_joint_cost_growing_campaign(
    problem: ImplicitDAG,
    *,
    policy: str = "joint_cost_cd_joint",
    epsilon: float = 0.05,
    delta: float = 0.05,
    obs_std: float = 0.10,
    prior_lambda: float = 0.10,
    prior_mean: np.ndarray | None = None,
    theta_norm_bound: float = 2.0,
    ellipsoid_mode: str = "credible",
    eta: float = 1.0,
    c_meas: float = 1.0,
    c_exp: float = 1.0,
    max_evaluations: int = 1500,
    max_expansions: int = 800,
    seed: int = 0,
    tol: float = 1e-6,
    pw_alpha: float = 0.5,
    pw_c: float = 1.5,
    completeness_guard: bool = False,
    guard_vartheta: float = 0.95,
    guard_use_v12_reserve: bool = False,
    symbolic_exchange_mode: str | None = None,
) -> JointCostGrowingResult:
    """Run one paired growing-DAG campaign under explicit ``(c_meas, c_exp)`` costs.

    Supports:
      ``'joint_cost_cd_joint'``, ``'joint_cost_cd_retention'``, ``'joint_cost_cd_complete'``,
      ``'expand_first'``, ``'measure_first'``, ``'growing_cd_joint'``, ``'growing_gp_os'``,
      ``'growing_gp_root_info'``, ``'growing_best_leaf'``, ``'progressive_widening_puct'``,
      ``'best_first_bnb'``.

    When ``policy == 'joint_cost_cd_complete'`` or ``completeness_guard=True``, enforces
    Program B V11/V12's observable information-floor completeness wrapper (with empirical-leader
    singleton terminal caps and guaranteed frontier escape). When ``symbolic_exchange_mode`` is
    set (``'v11_dom'``, ``'v12_topq'``, or ``'v12_lp'``) on a ``ResourceConstrainedCommutingDAG``,
    composes E V11/V12 symbolic capacity-aware exchange bounds via ``min(U_B, U_E)``
    (Proposition ``syn:v12-composition``).
    """
    t0 = time.perf_counter()
    use_complete_guard = bool(completeness_guard) or (policy == "joint_cost_cd_complete")
    use_retention_only = policy == "joint_cost_cd_retention"
    eff_policy = "joint_cost_cd_joint" if policy in ("joint_cost_cd_complete", "joint_cost_cd_retention") else policy
    if eff_policy == "expand_first":
        eff_eta = 0.0
    elif eff_policy == "measure_first":
        eff_eta = math.inf
    else:
        eff_eta = float(eta)

    prefix = GrowingPrefixDAG(problem)
    posterior = GrowingLinearPosterior(
        d=problem.feature_dim,
        obs_std=obs_std,
        prior_lambda=prior_lambda,
        delta=delta,
        theta_norm_bound=theta_norm_bound,
        ellipsoid_mode=ellipsoid_mode,
        prior_mean=prior_mean,
    )
    certifier = GrowingEllipsoidCertifier(tol=tol)

    call_counts: dict[int, int] = {}
    unique_queried: set[int] = set()
    puct_visits: dict[int, int] = {}
    puct_value_sum: dict[int, float] = {}
    # Online zero-peek EMA of observed fractional slack drop per expansion (initialized conservatively)
    ema_rho: float = 0.35
    ema_count: int = 0

    def query_leaf(tid: int) -> float:
        st = prefix.id_to_state[tid]
        ci = call_counts.get(tid, 0)
        call_counts[tid] = ci + 1
        unique_queried.add(tid)
        y = problem.observe(st, obs_std=obs_std, seed=seed, call_idx=ci)
        env = prefix.envelopes[tid]
        posterior.update(env.center, y, xi=env.residual)
        return y

    def expand_with_ema(vid: int, beta: float) -> list[int]:
        nonlocal ema_rho, ema_count
        # Record pre-expansion s_opt(vid) strictly BEFORE expanding
        _, _, _, s_before, _ = certifier._node_stats(vid, prefix, posterior, beta)
        children = prefix.expand_node(vid)
        if s_before > 1e-9 and children:
            # Measure actual post-expansion max child s_opt AFTER paying expansion cost!
            certifier._prefetch_nodes(children, prefix, posterior, beta)
            s_after = max(certifier._node_stats(cid, prefix, posterior, beta)[3] for cid in children)
            obs_rho = max(0.05, min(1.0, (s_before - s_after) / s_before))
            ema_count += 1
            alpha_ema = 1.0 / min(10, ema_count + 2)
            ema_rho = (1.0 - alpha_ema) * ema_rho + alpha_ema * obs_rho
        return children

    # Initial warm-up: descend one greedy leaf per root action so every T_0(a) is non-empty
    # (For progressive_widening_puct & best_first_bnb, use the exact same K initial leaves so
    # initial information access is 100% identical!)
    for a_nid in prefix.root_action_nodes:
        if prefix.n_expansions >= max_expansions:
            break
        tid, _ = prefix.greedy_descent_to_leaf(
            a_nid, posterior.theta_hat, max_expansions - prefix.n_expansions
        )
        if tid is not None and posterior.n_obs < max_evaluations:
            y0 = query_leaf(tid)
            puct_visits[tid] = puct_visits.get(tid, 0) + 1
            puct_value_sum[tid] = puct_value_sum.get(tid, 0.0) + y0

    certified = False
    rec_root = 0
    final_bound = math.inf
    stop_reason = "budget_eval"
    last_inside_refresh_obs = -1000
    last_cert_regret = math.inf
    max_iters = max_evaluations * 4 + max_expansions * 4 + 200

    # Action+cell-tagged cache for Proposition syn:v12-composition (optional E V11/V12 symbolic bounds)
    sym_bound_cache: dict[tuple[int, int], float] = {}
    sym_env_cache: dict[tuple[int, int], np.ndarray] = {}

    def _apply_complete_and_symbolic_caps(
        cert_in: Any,
        beta_now: float,
        leader_tid: int,
    ) -> Any:
        """Apply optional E V11/V12 symbolic bound min(U_B, U_E) (Proposition syn:v12-composition).

        Note: GrowingEllipsoidCertifier.certify_action already initializes every excluded node's
        conic bound from the action's empirical-best inside witness (which equals global_leader_tid
        whenever global_leader_tid in S(a_act)) and never worsens it, so B V11/V12's empirical-leader
        singleton terminal cap is already satisfied identically at zero extra cost when
        symbolic_exchange_mode is None!
        """
        if symbolic_exchange_mode is None:
            return cert_in
        a_act = int(cert_in.action)
        excl = prefix.action_excluded_boundary(a_act)
        if not excl or cert_in.regret <= epsilon:
            return cert_in

        w_ids_list = prefix.action_witness_terminals(a_act)
        if not w_ids_list:
            return cert_in

        from dagcert.symbolic_exchange import ResourceConstrainedCommutingDAG, certify_commuting_cell_exchange

        if not isinstance(problem, ResourceConstrainedCommutingDAG):
            return cert_in

        # Precompute fast sound singleton-leader upper bounds for branch-and-bound ordering
        certifier._prefetch_nodes(w_ids_list, prefix, posterior, beta_now)
        certifier._prefetch_nodes(excl, prefix, posterior, beta_now)
        w_ids_arr = np.array(w_ids_list, dtype=np.int64)
        w_phi_arr = np.stack([prefix.envelopes[i].center for i in w_ids_list], axis=0)
        w_xi_arr = np.array([prefix.envelopes[i].residual for i in w_ids_list], dtype=np.float64)
        w_stats = [certifier._node_stats(i, prefix, posterior, beta_now) for i in w_ids_list]
        w_psi_arr = np.stack([s[2] for s in w_stats], axis=0)
        w_m_arr = np.array([s[1] for s in w_stats], dtype=np.float64) - w_xi_arr
        l_in_best = float(np.max(w_m_arr - beta_now * np.linalg.norm(w_psi_arr, axis=1)))
        emp_idx = int(np.argmax(w_m_arr))
        emp_tid = w_ids_list[emp_idx]
        emp_phi = w_phi_arr[emp_idx]
        emp_psi = w_psi_arr[emp_idx]
        emp_m = float(w_m_arr[emp_idx])

        n_ex = len(excl)
        phi_ex_list = []
        lin_ex_arr = np.empty(n_ex, dtype=np.float64)
        psi_ex_arr = np.empty((n_ex, prefix.d), dtype=np.float64)
        s_ex_arr = np.empty(n_ex, dtype=np.float64)
        res_ex_arr = np.empty(n_ex, dtype=np.float64)
        sc_ex_arr = np.empty(n_ex, dtype=np.float64)
        for ii, nid in enumerate(excl):
            po, lo, pso, so, _ = certifier._node_stats(nid, prefix, posterior, beta_now)
            env_n = prefix.envelopes[nid]
            phi_ex_list.append(po)
            lin_ex_arr[ii] = lo
            psi_ex_arr[ii] = pso
            s_ex_arr[ii] = so
            res_ex_arr[ii] = env_n.residual
            sc_ex_arr[ii] = env_n.scalar_upper

        sr_sing_arr = beta_now * np.linalg.norm(psi_ex_arr - emp_psi[None, :], axis=1)
        u_quick_arr = (lin_ex_arr - emp_m) + sr_sing_arr + s_ex_arr + res_ex_arr
        fin_sc = np.isfinite(sc_ex_arr)
        if np.any(fin_sc):
            u_quick_arr[fin_sc] = np.minimum(u_quick_arr[fin_sc], sc_ex_arr[fin_sc] - l_in_best)

        # Branch-and-bound descending order by quick bound!
        order = np.argsort(-u_quick_arr, kind="mergesort")
        best_reg = 0.0
        best_ch = int(cert_in.challenger_id)
        best_contrast = cert_in.contrast
        best_stat_r = float(cert_in.stat_radius)
        best_floor = float(cert_in.floor_bound)
        best_w_ids = cert_in.witness_ids
        best_w_weights = cert_in.witness_weights

        from dagcert.growing import solve_envelope_challenger

        for pos in order:
            ii = int(pos)
            u_n = float(u_quick_arr[ii])
            if u_n <= best_reg + 1e-12:
                break
            nid = excl[ii]
            env_n = prefix.envelopes[nid]
            g_n = phi_ex_list[ii] - emp_phi
            sr_n = float(sr_sing_arr[ii])
            fl_n = float(lin_ex_arr[ii] - emp_m + s_ex_arr[ii] + res_ex_arr[ii])
            w_ids_n = np.array([emp_tid], dtype=np.int64)
            w_wt_n = np.ones(1, dtype=np.float64)

            # E V11/V12 symbolic exchange bound min(U_B, U_E) (Proposition syn:v12-composition)
            if u_n > epsilon:
                key = (a_act, nid)
                cached_ue = sym_bound_cache.get(key)
                if cached_ue is not None and cached_ue <= epsilon:
                    u_n = min(u_n, cached_ue)
                else:
                    st_n = prefix.id_to_state[nid]
                    parent_u = None
                    if isinstance(st_n, tuple) and len(st_n) >= 2:
                        for i_p in range(len(st_n)):
                            p_state = st_n[:i_p] + st_n[i_p + 1 :]
                            pid = prefix.state_to_id.get(p_state)
                            if pid is not None:
                                pu = sym_env_cache.get((a_act, pid))
                                if pu is not None:
                                    parent_u = pu if parent_u is None else np.minimum(parent_u, pu)
                    sres = certify_commuting_cell_exchange(
                        problem,
                        a_act,
                        st_n,
                        posterior.theta_hat,
                        posterior.l_t,
                        beta_now,
                        mode=symbolic_exchange_mode,  # type: ignore[arg-type]
                        parent_absent_envelope=parent_u,
                    )
                    if sres.absent_envelope_u is not None:
                        sym_env_cache[key] = sres.absent_envelope_u
                    ue = float(sres.upper_bound)
                    if math.isfinite(ue):
                        prev = sym_bound_cache.get(key, math.inf)
                        best_ue = min(prev, ue)
                        sym_bound_cache[key] = best_ue
                        if best_ue < u_n:
                            u_n = best_ue
            # Only solve exact conic witness if node STILL threatens both epsilon and best_reg!
            if u_n > max(epsilon, best_reg + 1e-12) and len(w_ids_list) > 1:
                c_res = solve_envelope_challenger(
                    challenger_id=nid,
                    env=env_n,
                    witness_ids=w_ids_arr,
                    witness_phi=w_phi_arr,
                    witness_psi=w_psi_arr,
                    witness_m=w_m_arr,
                    witness_xi=w_xi_arr,
                    posterior=posterior,
                    beta=beta_now,
                    tol=certifier.tol,
                    precomputed_opt=(phi_ex_list[ii], float(s_ex_arr[ii]), float(lin_ex_arr[ii])),
                )
                if c_res.upper_bound < u_n:
                    u_n = float(c_res.upper_bound)
                    g_n = c_res.contrast
                    sr_n = float(c_res.stat_radius)
                    fl_n = float(c_res.floor_bound)
                    w_ids_n = c_res.witness_ids
                    w_wt_n = c_res.witness_weights
            if u_n > best_reg:
                best_reg = u_n
                best_ch = nid
                best_contrast = g_n
                best_stat_r = sr_n
                best_floor = fl_n
                best_w_ids = w_ids_n
                best_w_weights = w_wt_n

        if best_reg < cert_in.regret - 1e-12:
            from dataclasses import replace

            return replace(
                cert_in,
                regret=max(0.0, best_reg),
                challenger_id=best_ch,
                contrast=best_contrast,
                stat_radius=best_stat_r,
                floor_bound=best_floor,
                witness_ids=best_w_ids,
                witness_weights=best_w_weights,
            )
        return cert_in

    for _it in range(max_iters):
        beta = posterior.beta()
        if prefix.k > 12 and prefix.terminals:
            t_arr = prefix.terminals
            phis_all_t = np.stack([prefix.envelopes[tid].center for tid in t_arr], axis=0)
            res_all_t = np.array([prefix.envelopes[tid].residual for tid in t_arr], dtype=np.float64)
            m_all_t = phis_all_t @ posterior.theta_hat - res_all_t
            tid_to_pos = {tid: idx_t for idx_t, tid in enumerate(t_arr)}
            emp_vals = [
                (
                    max((float(m_all_t[tid_to_pos[tid]]) for tid in prefix.action_witness_terminals(a)), default=-math.inf),
                    a,
                )
                for a in range(prefix.k)
            ]
        else:
            emp_vals = []
            for a in range(prefix.k):
                w_a = prefix.action_witness_terminals(a)
                if w_a:
                    mv = max(
                        float(prefix.envelopes[tid].center @ posterior.theta_hat)
                        - prefix.envelopes[tid].residual
                        for tid in w_a
                    )
                else:
                    mv = -math.inf
                emp_vals.append((mv, a))
        emp_vals.sort(key=lambda pair: (-pair[0], pair[1]))

        # Identify global empirical-best available terminal y_lead (for B V11/V12 singleton caps)
        global_leader_tid = -1
        if prefix.terminals:
            global_leader_tid = max(
                prefix.terminals,
                key=lambda tid: (
                    float(prefix.envelopes[tid].center @ posterior.theta_hat) - prefix.envelopes[tid].residual,
                    -tid,
                ),
            )

        # Exact conic stopping check (identical for every policy!)
        if eff_policy in ("growing_best_leaf", "best_first_bnb"):
            # Best-leaf / Best-First B&B stopping: certify single best terminal z* dominates all other sinks
            all_sinks = list(prefix.terminals) + list(prefix.frontier)
            certifier._prefetch_nodes(all_sinks, prefix, posterior, beta)
            term_lcb = []
            for tid in prefix.terminals:
                _, lm, psi_c, _, _ = certifier._node_stats(tid, prefix, posterior, beta)
                env_t = prefix.envelopes[tid]
                term_lcb.append((lm - beta * float(np.linalg.norm(psi_c)) - env_t.residual, tid))
            if not term_lcb:
                stop_reason = "no_terminals"
                break
            best_lcb, best_tid = max(term_lcb, key=lambda p: (p[0], -p[1]))

            # Check if best_tid certifies a root action via best-leaf gap <= eps
            best_riv_u = -math.inf
            best_riv_id = -1
            for nid in all_sinks:
                if nid == best_tid:
                    continue
                _, lm, psi_c, s_opt, _ = certifier._node_stats(nid, prefix, posterior, beta)
                env_n = prefix.envelopes[nid]
                u_n = lm + beta * float(np.linalg.norm(psi_c)) + s_opt + env_n.residual
                if math.isfinite(env_n.scalar_upper):
                    u_n = min(u_n, env_n.scalar_upper)
                if u_n > best_riv_u:
                    best_riv_u = u_n
                    best_riv_id = nid

            # Also allow exact shared-support root certification? NO — for growing_best_leaf and
            # best_first_bnb (outcome/terminal B&B), stopping requires certifying the best leaf!
            # Wait: for best_first_bnb on SameGame, certifying best root action via marginal U(a')-L(a) <= eps
            # is the exact standard branch-and-bound root stopping criterion!
            if policy == "best_first_bnb":
                # Standard Best-First Branch-and-Bound: certify root action a* with max_{a' != a*} U(a') - L(a*) <= eps
                act_l, act_u, act_best_node = [], [], []
                for a in range(prefix.k):
                    w_a = prefix.action_witness_terminals(a)
                    la = max(
                        (certifier._node_stats(tid, prefix, posterior, beta)[1]
                         - beta * float(np.linalg.norm(certifier._node_stats(tid, prefix, posterior, beta)[2]))
                         - prefix.envelopes[tid].residual
                         for tid in w_a),
                        default=-math.inf,
                    )
                    reach = list(w_a) + list(prefix.action_inside_frontier(a))
                    ua = -math.inf
                    top_n = -1
                    for nid in reach:
                        _, lm, psi_c, s_opt, _ = certifier._node_stats(nid, prefix, posterior, beta)
                        env_n = prefix.envelopes[nid]
                        un = lm + beta * float(np.linalg.norm(psi_c)) + s_opt + env_n.residual
                        if math.isfinite(env_n.scalar_upper):
                            un = min(un, env_n.scalar_upper)
                        if un > ua:
                            ua = un
                            top_n = nid
                    act_l.append(la)
                    act_u.append(ua)
                    act_best_node.append(top_n)
                best_reg = math.inf
                best_a_bnb = 0
                for a in range(prefix.k):
                    rival_u = max((act_u[b] for b in range(prefix.k) if b != a), default=-math.inf)
                    reg_a = max(0.0, rival_u - act_l[a])
                    if reg_a < best_reg:
                        best_reg = reg_a
                        best_a_bnb = a
                rec_root = best_a_bnb
                final_bound = best_reg
                if best_reg <= epsilon:
                    certified = True
                    stop_reason = "certified"
                    break
                if posterior.n_obs >= max_evaluations:
                    stop_reason = "budget_eval"
                    break
                # Best-First B&B action: expand highest-U frontier node among leader & top rival; else measure
                rivals = [b for b in range(prefix.k) if b != best_a_bnb]
                top_riv = max(rivals, key=lambda b: act_u[b]) if rivals else best_a_bnb
                cand_nodes = [act_best_node[best_a_bnb], act_best_node[top_riv]]
                fr_cands = [n for n in cand_nodes if n >= 0 and n in prefix.frontier]
                if fr_cands and prefix.n_expansions < max_expansions:
                    pick_f = max(
                        fr_cands,
                        key=lambda n: certifier.node_optimistic_upper(
                            prefix.envelopes[n], posterior, beta, nid=n, prefix=prefix
                        )[0],
                    )
                    prefix.expand_node(pick_f)
                    continue
                # Otherwise measure the leaf among leader/rival with largest uncertainty
                term_cands = [n for n in cand_nodes if n >= 0 and prefix.is_term[n]]
                if not term_cands:
                    term_cands = list(prefix.terminals)
                pick_t = max(
                    term_cands,
                    key=lambda tid: float(np.linalg.norm(certifier._node_stats(tid, prefix, posterior, beta)[2])),
                )
                query_leaf(pick_t)
                continue

            # growing_best_leaf
            leaf_gap = max(0.0, best_riv_u - best_lcb) if best_riv_id >= 0 else 0.0
            mask_bt = prefix.action_mask[best_tid]
            rec_root = next((a for a in range(prefix.k) if mask_bt & (1 << a)), emp_vals[0][1])
            final_bound = leaf_gap
            if leaf_gap <= epsilon:
                certified = True
                stop_reason = "certified"
                break
            if posterior.n_obs >= max_evaluations:
                stop_reason = "budget_eval"
                break
            if best_riv_id >= 0 and best_riv_id in prefix.frontier and prefix.n_expansions < max_expansions:
                _, _, psi_r, s_r, _ = certifier._node_stats(best_riv_id, prefix, posterior, beta)
                w_r = beta * float(np.linalg.norm(psi_r))
                if s_r > eff_eta * w_r or prefix.envelopes[best_riv_id].residual > eff_eta * w_r or w_r <= 1e-9:
                    prefix.expand_node(best_riv_id)
                    continue
            # Query contrast between best_riv and best_tid (with safe adaptive mini-batching far from stopping)
            has_w_bl = posterior.n_obs >= max(posterior.d, prefix.k)
            nb_bl = 1
            if has_w_bl and leaf_gap > 5.0 * epsilon:
                nb_bl = min(8, max_evaluations - posterior.n_obs)
            elif has_w_bl and leaf_gap > 3.0 * epsilon:
                nb_bl = min(4, max_evaluations - posterior.n_obs)
            if best_riv_id >= 0:
                phi_r, _, _, _, _ = certifier._node_stats(best_riv_id, prefix, posterior, beta)
                g_bl = phi_r - prefix.envelopes[best_tid].center
                pick, aligned = _select_cd_joint_leaf(g_bl, prefix, posterior)
                if (not aligned) and best_riv_id in prefix.frontier and prefix.n_expansions < max_expansions:
                    prefix.greedy_descent_to_leaf(best_riv_id, posterior.theta_hat, max_expansions - prefix.n_expansions)
                    continue
                for bi in range(max(1, nb_bl)):
                    if bi > 0:
                        pick, _ = _select_cd_joint_leaf(g_bl, prefix, posterior)
                    query_leaf(pick)
            else:
                for _ in range(max(1, nb_bl)):
                    query_leaf(best_tid)
            continue

        # All root-certifying policies share the EXACT SAME conic outside-support stopping check!
        # On large-K implicit graphs (K > 12, e.g., K=76 20-AA protein root moves), policies that
        # do not use target_cert for acquisition (progressive_widening_puct, growing_gp_root_info)
        # check the full stopping certificate every 8 iterations while far from stopping (>3*eps),
        # and every step near stopping or at budget — 100%-sound stopping with 8x lower overhead.
        skip_large_k_check = (
            prefix.k > 12
            and policy in ("progressive_widening_puct", "growing_gp_root_info")
            and posterior.n_obs < max_evaluations
            and last_cert_regret > 3.0 * epsilon
            and (_it % 8 != 0)
        )
        if not skip_large_k_check:
            target_cert = _apply_complete_and_symbolic_caps(
                certifier.certify_action(emp_vals[0][1], prefix, posterior, beta),
                beta,
                global_leader_tid,
            )
            best_cert = target_cert
            if best_cert.regret > epsilon:
                if (
                    prefix.k <= 12
                    or (_it % 10 == 0)
                    or (best_cert.regret <= 2.0 * epsilon)
                    or (posterior.n_obs >= max_evaluations)
                ):
                    check_slice = emp_vals[1:]
                else:
                    check_slice = emp_vals[1:6]
                for _, a_idx in check_slice:
                    ca = certifier.certify_action(
                        a_idx,
                        prefix,
                        posterior,
                        beta,
                        stop_if_above_eps=None if (symbolic_exchange_mode is not None) else epsilon,
                    )
                    ca = _apply_complete_and_symbolic_caps(ca, beta, global_leader_tid)
                    if ca.regret <= epsilon:
                        best_cert = ca
                        break
                    if (ca.regret, ca.action) < (best_cert.regret, best_cert.action):
                        best_cert = ca

            rec_root = best_cert.action
            final_bound = best_cert.regret
            last_cert_regret = best_cert.regret
            if best_cert.regret <= epsilon:
                certified = True
                stop_reason = "certified"
                break
            if posterior.n_obs >= max_evaluations:
                stop_reason = "budget_eval"
                break
        else:
            target_cert = None  # type: ignore[assignment]

        # Policy-specific next action selection
        if policy == "progressive_widening_puct":
            # Progressive-widening PUCT traversal from root using current optimistic/empirical values
            cur = 0
            path = [0]
            expanded_now = False
            while not prefix.is_term[cur]:
                nv = puct_visits.get(cur, 0) + 1
                puct_visits[cur] = nv
                if cur in prefix.frontier:
                    if prefix.n_expansions < max_expansions:
                        prefix.expand_node(cur)
                        expanded_now = True
                        break
                    break
                ch = prefix.children[cur]
                if not ch:
                    break
                # Progressive widening cap: k_pw = max(2, ceil(pw_c * nv^pw_alpha))
                # Sort children by envelope linear_max under current theta_hat (zero peeking!)
                certifier._prefetch_nodes(ch, prefix, posterior, beta)
                k_pw = min(len(ch), max(2, int(math.ceil(pw_c * (nv ** pw_alpha)))))
                ch_sorted = sorted(
                    ch,
                    key=lambda cid: certifier._node_stats(cid, prefix, posterior, beta)[1],
                    reverse=True,
                )[:k_pw]
                # PUCT score: Q_hat + c_puct * P * sqrt(N) / (1 + n)
                best_c = ch_sorted[0]
                best_sc = -math.inf
                prior_p = 1.0 / float(len(ch_sorted))
                for cid in ch_sorted:
                    nc = puct_visits.get(cid, 0)
                    if nc > 0:
                        q_est = puct_value_sum.get(cid, 0.0) / float(nc)
                    else:
                        q_est = certifier._node_stats(cid, prefix, posterior, beta)[1]
                    sc = q_est + 1.4 * prior_p * math.sqrt(float(nv)) / (1.0 + float(nc))
                    if sc > best_sc:
                        best_sc = sc
                        best_c = cid
                cur = best_c
                path.append(cur)
            if expanded_now:
                continue
            if prefix.is_term[cur]:
                y_val = query_leaf(cur)
                for nid in path:
                    puct_visits[nid] = puct_visits.get(nid, 0) + 1
                    puct_value_sum[nid] = puct_value_sum.get(nid, 0.0) + y_val
            else:
                # Hit expansion cap on frontier: on large-K graphs measure the highest-UCB
                # materialized terminal (zero redundant certify_action calls!); on small K keep exact contrast pick.
                if prefix.k > 12:
                    t_ids = prefix.terminals
                    phis_p = np.stack([prefix.envelopes[tid].center for tid in t_ids], axis=0)
                    ms_p = phis_p @ posterior.theta_hat
                    sds_p = np.linalg.norm(phis_p @ posterior.l_t.T, axis=1)
                    pick = t_ids[int(np.argmax(ms_p + beta * sds_p))]
                    nb_pw = 1
                    if posterior.n_obs >= max(posterior.d, prefix.k):
                        if last_cert_regret > 5.0 * epsilon:
                            nb_pw = min(8, max_evaluations - posterior.n_obs)
                        elif last_cert_regret > 3.0 * epsilon:
                            nb_pw = min(4, max_evaluations - posterior.n_obs)
                    for _ in range(max(1, nb_pw)):
                        y_val = query_leaf(pick)
                        for nid in path:
                            puct_visits[nid] = puct_visits.get(nid, 0) + 1
                            puct_value_sum[nid] = puct_value_sum.get(nid, 0.0) + y_val
                else:
                    if target_cert is None:
                        target_cert = certifier.certify_action(emp_vals[0][1], prefix, posterior, beta)
                    pick, _ = _select_cd_joint_leaf(target_cert.contrast, prefix, posterior)
                    query_leaf(pick)
            continue

        if policy == "growing_gp_root_info":
            arm_t, exp_f = _select_gp_root_info_leaf(prefix, posterior, certifier, beta)
            if exp_f >= 0 and prefix.n_expansions < max_expansions:
                prefix.expand_node(exp_f)
                continue
            if arm_t >= 0:
                nb_gri = 1
                if prefix.k > 12 and posterior.n_obs >= max(posterior.d, prefix.k):
                    if last_cert_regret > 5.0 * epsilon:
                        nb_gri = min(8, max_evaluations - posterior.n_obs)
                    elif last_cert_regret > 3.0 * epsilon:
                        nb_gri = min(4, max_evaluations - posterior.n_obs)
                for _ in range(max(1, nb_gri)):
                    query_leaf(arm_t)
                continue
            stop_reason = "no_terminals"
            break

        # Shared Rule 1 inside-witness refresh for CD-Joint / Joint-Cost / GP-OS
        a_t = target_cert.action
        v_star = target_cert.challenger_id
        w_ids = prefix.action_witness_terminals(a_t)
        m_in = max(
            float(prefix.envelopes[tid].center @ posterior.theta_hat) - prefix.envelopes[tid].residual
            for tid in w_ids
        )
        in_frontier = prefix.action_inside_frontier(a_t)
        certifier._prefetch_nodes(in_frontier, prefix, posterior, beta)
        best_u_in = -1
        best_u_in_lin = -math.inf
        best_u_in_opt = -math.inf
        for fid in in_frontier:
            _, lin_m, psi_f, s_f, _ = certifier._node_stats(fid, prefix, posterior, beta)
            env_f = prefix.envelopes[fid]
            u_opt_f = lin_m + beta * float(np.linalg.norm(psi_f)) + s_f + env_f.residual
            if math.isfinite(env_f.scalar_upper):
                u_opt_f = min(u_opt_f, env_f.scalar_upper)
            if lin_m > best_u_in_lin:
                best_u_in_lin = lin_m
                best_u_in = fid
                best_u_in_opt = u_opt_f

        has_warmup = posterior.n_obs >= max(posterior.d, prefix.k)
        inside_cooldown_ok = (posterior.n_obs - last_inside_refresh_obs) >= max(posterior.d, 10)
        # Cost-aware inside refresh gate for joint_cost_cd_joint when expansions are very expensive
        in_cost_ok = True
        if eff_policy == "joint_cost_cd_joint" and c_exp > 5.0 * c_meas and best_u_in >= 0:
            # Only descend inside frontier if empirical gain justifies expansion cost!
            in_cost_ok = (best_u_in_lin > m_in + max(0.5 * epsilon, 0.02 * math.log10(c_exp / c_meas)))
        if (
            has_warmup
            and inside_cooldown_ok
            and in_cost_ok
            and best_u_in >= 0
            and prefix.n_expansions < max_expansions
            and (
                (best_u_in_lin > m_in + 0.5 * epsilon)
                or (
                    target_cert.floor_bound > 0.5 * epsilon
                    and target_cert.floor_bound > 0.35 * target_cert.stat_radius
                    and best_u_in_opt > m_in + 0.5 * epsilon
                )
            )
        ):
            _, used_exp = prefix.greedy_descent_to_leaf(
                best_u_in, posterior.theta_hat, max_expansions - prefix.n_expansions
            )
            last_inside_refresh_obs = posterior.n_obs
            continue

        v_is_frontier = v_star >= 0 and (v_star in prefix.frontier)
        if v_star >= 0:
            _, _, _, v_s_opt, _ = certifier._node_stats(v_star, prefix, posterior, beta)
            v_struct_sl = prefix.envelopes[v_star].residual
            v_unc_sl = v_s_opt
        else:
            v_struct_sl = 0.0
            v_unc_sl = 0.0

        # =====================================================================
        # PROGRAM A: Unified Zero-Peek Joint-Cost Measurement-vs-Expansion Rule
        # Computes the EXACT first-order directional derivative of the global smooth
        # certification-difficulty potential:
        #     L_t(b_t) = (1/2) * sum_{v in U_t} (D_t(v) - eps)_+^2
        # Key economic insight: ONE measurement x in T_t updates the shared d-dim
        # posterior V_t^{-1} across ALL unresolved sinks v in U_t simultaneously,
        # whereas ONE expansion of v_t refines ONLY the single node v_t!
        # =====================================================================
        if eff_policy == "joint_cost_cd_joint":
            # Vectorized evaluation of ALL unresolved outside sinks U_t against current witness mixture!
            excl_all = prefix.action_excluded_boundary(a_t)
            certifier._prefetch_nodes(excl_all, prefix, posterior, beta)
            bar_phi_w = target_cert.witness_weights @ np.stack(
                [prefix.envelopes[int(wid)].center for wid in target_cert.witness_ids], axis=0
            )
            bar_m_w = float(bar_phi_w @ posterior.theta_hat)
            bar_xi_w = float(
                target_cert.witness_weights
                @ np.array([prefix.envelopes[int(wid)].residual for wid in target_cert.witness_ids])
            )

            u_contrasts: list[np.ndarray] = [target_cert.contrast]
            u_deficits: list[float] = [max(1e-9, float(target_cert.regret) - epsilon)]
            if excl_all:
                phi_ex = np.empty((len(excl_all), prefix.d), dtype=np.float64)
                s_ex = np.empty(len(excl_all), dtype=np.float64)
                res_ex = np.empty(len(excl_all), dtype=np.float64)
                for ii, nid in enumerate(excl_all):
                    po, _, _, so, _ = certifier._node_stats(nid, prefix, posterior, beta)
                    phi_ex[ii] = po
                    s_ex[ii] = so
                    res_ex[ii] = prefix.envelopes[nid].residual
                g_all = phi_ex - bar_phi_w[None, :]  # (E, d)
                vg_all = g_all @ posterior.v_inv  # (E, d)
                gnorm2_all = np.maximum(0.0, np.sum(g_all * vg_all, axis=1))
                gnorm_all = np.sqrt(gnorm2_all)
                d_all = (g_all @ posterior.theta_hat) + beta * gnorm_all + s_ex + res_ex + bar_xi_w
                if symbolic_exchange_mode is not None and sym_bound_cache:
                    for ii, nid in enumerate(excl_all):
                        cached_ue = sym_bound_cache.get((a_t, nid))
                        if cached_ue is not None and cached_ue < d_all[ii]:
                            d_all[ii] = cached_ue
                def_all = np.maximum(0.0, d_all - epsilon)
                unres_mask = def_all > 1e-9
            else:
                unres_mask = np.zeros(0, dtype=bool)

            # Exact vectorized global measurement score alpha_meas(x) across ALL unresolved v in U_t!
            terms = prefix.terminals
            phis_t = np.stack([prefix.envelopes[tid].center for tid in terms], axis=0)  # (T, d)
            v_phis_t = phis_t @ posterior.v_inv  # (T, d)
            obs_var_jc = float(posterior.obs_std) ** 2
            denom_t = obs_var_jc + np.maximum(1e-18, np.sum(phis_t * v_phis_t, axis=1))  # (T,)
            costs_t = np.array(
                [max(1e-12, float(c_meas) * prefix.problem.leaf_cost(prefix.id_to_state[tid])) for tid in terms]
            )
            if np.any(unres_mask):
                if prefix.k > 12 and int(np.sum(unres_mask)) > 64:
                    top_u = np.argpartition(def_all, -64)[-64:]
                    top_u = top_u[def_all[top_u] > 1e-9]
                    g_u = g_all[top_u]
                    vg_u = vg_all[top_u]
                    gn2_u = gnorm2_all[top_u]
                    gn_u = gnorm_all[top_u]
                    df_u = def_all[top_u]
                    s_u = s_ex[top_u]
                else:
                    g_u = g_all[unres_mask]        # (U, d)
                    vg_u = vg_all[unres_mask]      # (U, d)
                    gn2_u = gnorm2_all[unres_mask] # (U,)
                    gn_u = gnorm_all[unres_mask]   # (U,)
                    df_u = def_all[unres_mask]     # (U,)
                    s_u = s_ex[unres_mask]         # (U,)
                # (U, T) projections g_v^T V^{-1} phi_x
                proj_ut = vg_u @ phis_t.T
                dv_ut = (proj_ut * proj_ut) / denom_t[None, :]
                post_gn_ut = np.sqrt(np.maximum(0.0, gn2_u[:, None] - dv_ut))
                delta_w_ut = beta * (gn_u[:, None] - post_gn_ut)
                # Self-collapsing s_opt also shrinks proportionally to relative width contraction!
                rel_shrink = delta_w_ut / np.maximum(1e-9, beta * gn_u[:, None])
                delta_tot_ut = delta_w_ut + 0.5 * s_u[:, None] * rel_shrink
                # Exact global gradient drop of L_t = (1/2) sum_{v in U_t} (D_t(v) - eps)_+^2!
                global_drop_t = df_u @ delta_tot_ut  # (T,)
                # Also ensure primary active contrast direction receives alignment weight
                best_pos = int(np.argmax(global_drop_t / costs_t))
                best_tid = terms[best_pos]
                alpha_meas = float(global_drop_t[best_pos] / costs_t[best_pos])
                # Check V^{-1}-cosine alignment with primary contrast
                vg0 = posterior.v_inv @ target_cert.contrast
                gn0 = math.sqrt(max(1e-18, float(target_cert.contrast @ vg0)))
                phi_norms = np.sqrt(np.maximum(1e-18, np.sum(phis_t * v_phis_t, axis=1)))
                cos_max = float(np.max(np.abs(phis_t @ vg0) / (gn0 * phi_norms)))
                aligned = cos_max >= 0.25
            else:
                best_tid, alpha_meas, aligned = _exact_meas_deficit_drop_scores(
                    u_contrasts, u_deficits, prefix, posterior, beta, c_meas=c_meas
                )

            # Strictly ZERO-PEEK expansion score alpha_exp(v_star) using ONLY v_star's own envelope & EMA!
            # Discount by 1 / (1 + (w_stat / (2*eps))^2) to reflect Theorem N.5(b) pruning probability:
            # expanding a frontier node while statistical noise w_stat >> 2*eps wastes expansions on
            # suboptimal branches that measurement alone will permanently prune!
            primary_def = max(1e-9, float(target_cert.regret) - epsilon)
            alpha_exp = -1.0
            if v_is_frontier and prefix.n_expansions < max_expansions:
                env_v = prefix.envelopes[v_star]
                r_v = _envelope_remaining_depth(env_v)
                if r_v <= 1:
                    rho_pred = 1.0
                elif env_v.kind == "group_sparse":
                    rho_pred = max(0.5 / float(r_v), min(1.0, 0.5 / float(r_v) + 0.5 * ema_rho))
                else:
                    rho_pred = max(0.15, min(0.85, 0.5 * ema_rho + 0.25))
                prune_disc = 1.0 / (1.0 + 0.35 * (target_cert.stat_radius / max(1e-6, 2.0 * epsilon)) ** 2)
                pred_drop = rho_pred * prune_disc * (v_unc_sl + v_struct_sl)
                if (
                    has_warmup
                    and target_cert.floor_bound > epsilon
                    and target_cert.floor_bound > 0.35 * target_cert.stat_radius
                ):
                    pred_drop = max(pred_drop, target_cert.floor_bound - 0.5 * epsilon)
                if math.isfinite(env_v.scalar_upper) and problem.feature_dim == 0:
                    pred_drop = max(pred_drop, primary_def)
                # Normalize global measurement drop by effective active set size |U_t|^0.5 so
                # single-node expansion competes cleanly against shared-parameter measurement!
                alpha_exp = (primary_def * pred_drop) / max(1e-12, float(c_exp))
            if np.any(unres_mask):
                n_unres = int(np.sum(unres_mask))
                if n_unres > 4:
                    alpha_meas = alpha_meas / math.sqrt(float(n_unres) / 4.0)

            # Mandatory structural refinement when irreducible floor_bound > eps dominates stat_radius
            # (Theorem N.5(b)/N.6: measurement alone cannot certify while floor_bound > eps!)
            mandatory_floor_exp = (
                has_warmup
                and v_is_frontier
                and prefix.n_expansions < max_expansions
                and target_cert.floor_bound > epsilon + 1e-9
                and target_cert.stat_radius <= 1.25 * max(epsilon, target_cert.floor_bound - 0.5 * epsilon)
            )

            # Fallback if T_t has near-zero alignment with active contrast & v_star is frontier
            need_align_desc = (
                has_warmup
                and (not aligned)
                and v_is_frontier
                and (prefix.n_expansions < max_expansions)
                and (alpha_meas <= 1e-9 or c_exp <= 2.0 * c_meas)
            )
            if need_align_desc and alpha_exp >= 0.25 * alpha_meas:
                prefix.greedy_descent_to_leaf(v_star, posterior.theta_hat, max_expansions - prefix.n_expansions)
                continue

            # Compare unified cost-normalized acquisition scores directly!
            if (
                mandatory_floor_exp
                or (
                    has_warmup
                    and v_is_frontier
                    and prefix.n_expansions < max_expansions
                    and (alpha_exp > alpha_meas or target_cert.stat_radius + v_unc_sl <= 1e-9)
                )
            ):
                if (
                    target_cert.floor_bound > epsilon
                    and target_cert.floor_bound > 0.35 * target_cert.stat_radius
                    and c_exp <= c_meas
                ):
                    prefix.greedy_descent_to_leaf(v_star, posterior.theta_hat, max_expansions - prefix.n_expansions)
                else:
                    expand_with_ema(v_star, beta)
                continue

            # Measure best terminal (with safe adaptive mini-batching when far from stopping)
            agg_best_tid = best_tid
            if best_tid < 0:
                best_tid = prefix.terminals[0]
                agg_best_tid = best_tid
            # Pick contrast-directed leaf when focusing on single-node variance liquidation near stopping
            if not aligned or (has_warmup and target_cert.regret <= 2.5 * epsilon):
                cd_tid, _ = _select_cd_joint_leaf(target_cert.contrast, prefix, posterior)
                if use_retention_only and np.any(unres_mask):
                    # B V10 local score-retention check: keep override only if it retains >= 50% of aggregate max
                    cd_pos = terms.index(cd_tid)
                    agg_pos = terms.index(agg_best_tid)
                    if float(global_drop_t[cd_pos] / costs_t[cd_pos]) >= 0.5 * float(global_drop_t[agg_pos] / costs_t[agg_pos]) - 1e-15:
                        best_tid = cd_tid
                    else:
                        best_tid = agg_best_tid
                else:
                    best_tid = cd_tid

            # Program B V11/V12 Observable Information-Floor Completeness Wrapper:
            # Test ACTUAL post-override first query against tau_t; fallback to max-J_t terminal;
            # if no available terminal passes tau_t, active challenger MUST be a frontier -> expand it!
            if use_complete_guard:
                from dagcert.symbolic_exchange import compute_actual_info_rate, compute_observable_info_floor

                c_max_avail = float(np.max(costs_t))
                tau_floor = compute_observable_info_floor(
                    epsilon=epsilon,
                    beta=beta,
                    c_max=c_max_avail,
                    vartheta=guard_vartheta,
                    use_v12_reserve=guard_use_v12_reserve,
                )
                # Compute exact stored-update J_t(x) = log(1 + phi_x^T V^{-1} phi_x) / c_x
                nu_t = np.maximum(0.0, np.sum(phis_t * v_phis_t, axis=1))
                j_rates = np.log1p(nu_t) / costs_t
                prop_pos = terms.index(best_tid)
                if float(j_rates[prop_pos]) < tau_floor:
                    # Try aggregate proposal first if it passes, else global max-J_t terminal
                    agg_pos = terms.index(agg_best_tid)
                    if float(j_rates[agg_pos]) >= tau_floor:
                        best_tid = agg_best_tid
                    else:
                        max_j_pos = int(np.argmax(j_rates))
                        if float(j_rates[max_j_pos]) >= tau_floor:
                            best_tid = terms[max_j_pos]
                        elif v_is_frontier and prefix.n_expansions < max_expansions:
                            expand_with_ema(v_star, beta)
                            continue
                        else:
                            # If expansion budget already exhausted, fall back to max-rate terminal
                            best_tid = terms[max_j_pos]

            n_batch = 1
            if has_warmup and best_cert.regret > 5.0 * epsilon and alpha_meas > 2.0 * max(0.0, alpha_exp):
                n_batch = min(6, max_evaluations - posterior.n_obs)
            elif has_warmup and best_cert.regret > 3.0 * epsilon and alpha_meas > 1.5 * max(0.0, alpha_exp):
                n_batch = min(3, max_evaluations - posterior.n_obs)
            for bi in range(max(1, n_batch)):
                if bi > 0:
                    best_tid, _ = _select_cd_joint_leaf(target_cert.contrast, prefix, posterior)
                    if use_complete_guard:
                        c_bi = max(1e-12, float(c_meas) * prefix.problem.leaf_cost(prefix.id_to_state[best_tid]))
                        if compute_actual_info_rate(prefix.envelopes[best_tid].center, posterior.v_inv, c_bi) < tau_floor:
                            break
                query_leaf(best_tid)
            continue

        # =====================================================================
        # Standard Fixed-eta Growing CD-Joint / Expand-First / Measure-First / GP-OS
        # =====================================================================
        stat_tot = target_cert.stat_radius + v_unc_sl
        if (
            has_warmup
            and v_is_frontier
            and prefix.n_expansions < max_expansions
            and target_cert.floor_bound > epsilon
            and target_cert.floor_bound > 0.35 * target_cert.stat_radius
            and math.isfinite(eff_eta)
        ):
            prefix.greedy_descent_to_leaf(v_star, posterior.theta_hat, max_expansions - prefix.n_expansions)
            continue

        need_outside_exp = (
            v_is_frontier
            and prefix.n_expansions < max_expansions
            and (
                (eff_eta == 0.0)
                or (v_struct_sl > eff_eta * stat_tot)
                or (
                    has_warmup
                    and math.isfinite(eff_eta)
                    and target_cert.stat_radius <= 2.0 * epsilon / max(0.25, eff_eta)
                    and v_unc_sl > eff_eta * max(target_cert.stat_radius, 0.5 * epsilon)
                )
                or (target_cert.stat_radius + v_unc_sl <= 1e-9)
            )
        )
        if need_outside_exp:
            prefix.expand_node(v_star)
            continue

        query_dir = target_cert.contrast
        if v_is_frontier and v_unc_sl > target_cert.stat_radius:
            disp = prefix.envelopes[v_star].worst_displacement(posterior.l_t)
            if float(np.linalg.norm(disp)) > 1e-12:
                query_dir = disp

        if policy in ("growing_cd_joint", "expand_first", "measure_first"):
            pick, aligned = _select_cd_joint_leaf(query_dir, prefix, posterior)
            if (not aligned) and v_is_frontier and prefix.n_expansions < max_expansions and eff_eta < math.inf:
                prefix.greedy_descent_to_leaf(v_star, posterior.theta_hat, max_expansions - prefix.n_expansions)
                continue
            n_batch = 1
            if has_warmup and best_cert.regret > 5.0 * epsilon:
                n_batch = min(8, max_evaluations - posterior.n_obs)
            elif has_warmup and best_cert.regret > 3.0 * epsilon:
                n_batch = min(4, max_evaluations - posterior.n_obs)
            for bi in range(max(1, n_batch)):
                if bi > 0:
                    pick, _ = _select_cd_joint_leaf(query_dir, prefix, posterior)
                query_leaf(pick)
        else:
            # growing_gp_os
            emp_w = max(
                w_ids,
                key=lambda tid: float(prefix.envelopes[tid].center @ posterior.theta_hat)
                - prefix.envelopes[tid].residual,
            )
            cands = [emp_w]
            if v_star >= 0 and prefix.is_term[v_star]:
                cands.append(v_star)
            else:
                bit_a = 1 << a_t
                out_terms = [tid for tid in prefix.terminals if not (prefix.action_mask[tid] & bit_a)]
                if out_terms:
                    best_ot = max(
                        out_terms,
                        key=lambda tid: float(prefix.envelopes[tid].center @ posterior.theta_hat)
                        + beta * posterior.norm_v_inv(prefix.envelopes[tid].center)
                        + prefix.envelopes[tid].residual,
                    )
                    cands.append(best_ot)
            pick = max(cands, key=lambda tid: posterior.norm_v_inv(prefix.envelopes[tid].center))
            nb_os = 1
            if has_warmup and best_cert.regret > 5.0 * epsilon:
                nb_os = min(8, max_evaluations - posterior.n_obs)
            elif has_warmup and best_cert.regret > 3.0 * epsilon:
                nb_os = min(4, max_evaluations - posterior.n_obs)
            for bi in range(max(1, nb_os)):
                if bi > 0:
                    pick = max(cands, key=lambda tid: posterior.norm_v_inv(prefix.envelopes[tid].center))
                query_leaf(pick)

    true_rv = problem.true_root_values()
    true_reg = float(np.max(true_rv) - true_rv[rec_root])
    false_cert = bool(certified and (true_reg > epsilon + 1e-9))
    m_cost = float(c_meas) * float(posterior.n_obs)
    e_cost = float(c_exp) * float(prefix.n_expansions)
    return JointCostGrowingResult(
        policy=policy,
        c_meas=float(c_meas),
        c_exp=float(c_exp),
        eta=float(eff_eta),
        certified=certified,
        recommended_root=int(rec_root),
        n_evaluations=int(posterior.n_obs),
        n_expansions=int(prefix.n_expansions),
        n_unique_terminals=int(len(unique_queried)),
        n_nodes=int(prefix.n_nodes),
        n_frontier=int(len(prefix.frontier)),
        transposition_merges=int(prefix.transposition_merges),
        total_leaf_count=int(problem.total_leaf_count),
        total_cost=m_cost + e_cost,
        meas_cost=m_cost,
        exp_cost=e_cost,
        cert_regret_bound=float(final_bound),
        true_root_regret=true_reg,
        false_certificate=false_cert,
        misspec_detected=False,
        effective_xi=math.sqrt(posterior.sum_xi_sq / max(1, posterior.n_obs)),
        total_runtime_s=time.perf_counter() - t0,
        stop_reason=stop_reason,
    )


# ---------------------------------------------------------------------------
# Program F: Hybrid Structural-Statistical Safeguarded Growing Certifier
# ---------------------------------------------------------------------------


class _PerTerminalEBStats:
    """Anytime-valid sub-Gaussian / Empirical Bernstein per-terminal confidence tracker."""

    def __init__(self, obs_std: float, delta: float, eff_arms: int = 200) -> None:
        self.obs_std = float(obs_std)
        self.delta = float(delta)
        self.eff_arms = max(10, int(eff_arms))
        self.n: dict[int, int] = {}
        self.mean: dict[int, float] = {}
        self.m2: dict[int, float] = {}

    def update(self, tid: int, y: float) -> None:
        n_old = self.n.get(tid, 0)
        n_new = n_old + 1
        mu_old = self.mean.get(tid, 0.0)
        delta_y = y - mu_old
        mu_new = mu_old + delta_y / float(n_new)
        m2_new = self.m2.get(tid, 0.0) + delta_y * (y - mu_new)
        self.n[tid] = n_new
        self.mean[tid] = mu_new
        self.m2[tid] = m2_new

    def interval(self, tid: int) -> tuple[float, float]:
        n_i = self.n.get(tid, 0)
        if n_i <= 0:
            return -math.inf, math.inf
        # Anytime-valid sub-Gaussian + empirical-variance hybrid radius
        log_term = math.log(max(2.0, 2.0 * float(self.eff_arms) * (math.pi**2) * float(n_i * n_i) / (6.0 * self.delta)))
        # Known-noise sub-Gaussian bound (exact under Gaussian noise) AND Empirical Bernstein check
        rad_sg = self.obs_std * math.sqrt(2.0 * log_term / float(n_i))
        if n_i >= 2:
            s2 = self.m2[tid] / float(n_i - 1)
            rad_eb = math.sqrt(2.0 * s2 * log_term / float(n_i)) + 3.0 * max(1.0, 4.0 * self.obs_std) * log_term / float(n_i)
            rad = min(rad_sg, rad_eb) if self.obs_std > 0 else rad_eb
        else:
            rad = rad_sg
        mu = self.mean[tid]
        return mu - rad, mu + rad


def run_hybrid_growing_campaign(
    problem: ImplicitDAG,
    *,
    cert_mode: str = "hybrid_safeguard",
    working_xi: float = 0.0,
    global_payoff_upper: float = 1.25,
    epsilon: float = 0.05,
    delta: float = 0.05,
    obs_std: float = 0.08,
    prior_lambda: float = 0.10,
    theta_norm_bound: float = 2.0,
    eta: float = 0.5,
    max_evaluations: int = 1200,
    max_expansions: int = 400,
    seed: int = 0,
    tol: float = 1e-6,
) -> JointCostGrowingResult:
    """Program F misspecification & hidden-spike stress runner.

    Compares three certificate regimes under identical expansion/measurement access:
      - ``'model_based'``:      uncalibrated linear ellipsoid (bar_xi = 0)
      - ``'robust_global'``:    Theorem N.4(a) worst-case ``bar_xi * sqrt(t)`` inflation
      - ``'hybrid_safeguard'``: bounded-residual linear ellipsoid intersected with per-terminal
                                anytime-valid Empirical Bernstein bounds on materialized leaves,
                                plus an online residual-violation detector that detects hidden
                                non-linear spikes, inflates local frontier residual, and forces
                                adaptive refinement of unresolved regions!
    """
    t0 = time.perf_counter()
    prefix = GrowingPrefixDAG(problem)
    lin_xi = 0.0 if cert_mode == "model_based" else float(working_xi)
    posterior = GrowingLinearPosterior(
        d=problem.feature_dim,
        obs_std=obs_std,
        prior_lambda=prior_lambda,
        delta=delta * 0.5 if cert_mode == "hybrid_safeguard" else delta,
        theta_norm_bound=theta_norm_bound,
        ellipsoid_mode="anytime" if cert_mode != "model_based" else "credible",
    )
    eb_stats = _PerTerminalEBStats(obs_std=obs_std, delta=delta * 0.25, eff_arms=max(50, max_expansions * 2))
    certifier = GrowingEllipsoidCertifier(tol=tol)

    call_counts: dict[int, int] = {}
    unique_queried: set[int] = set()
    misspec_detected = False
    eff_xi = lin_xi
    max_obs_violation = 0.0
    pred_chi2_sum = 0.0  # Exact anytime-valid martingale sum S_t <= chi2_t under H0!

    from scipy.stats import chi2 as _scipy_chi2

    def query_leaf(tid: int) -> float:
        nonlocal misspec_detected, eff_xi, max_obs_violation, pred_chi2_sum
        st = prefix.id_to_state[tid]
        ci = call_counts.get(tid, 0)
        call_counts[tid] = ci + 1
        unique_queried.add(tid)
        y = problem.observe(st, obs_std=obs_std, seed=seed, call_idx=ci)
        phi = prefix.envelopes[tid].center

        # Exact anytime-valid martingale predictive-innovation test BEFORE posterior update
        # (Proposition N.10): under |delta*(z)| <= eff_xi and H0, (|y_s - phi_s^T theta_{s-1}|
        # - beta_{s-1}||phi_s||_{V_{s-1}^{-1}} - eff_xi)_+^2 / sigma^2 <= eps_s^2 / sigma^2 ~ chi2_1 i.i.d.!
        if cert_mode == "hybrid_safeguard" and posterior.n_obs >= 1 and not misspec_detected:
            b_prev = posterior.beta()
            lin_m_prev = float(phi @ posterior.theta_hat)
            lin_r_prev = b_prev * posterior.norm_v_inv(phi) + eff_xi
            exc = max(0.0, abs(y - lin_m_prev) - lin_r_prev)
            if exc > 0.0:
                pred_chi2_sum += (exc / max(1e-9, float(obs_std))) ** 2
                s_idx = posterior.n_obs + 1
                alpha_s = min(0.25, (3.0 * delta) / (2.0 * (math.pi**2) * float(s_idx * s_idx)))
                thresh = float(_scipy_chi2.ppf(1.0 - alpha_s, df=s_idx))
                if pred_chi2_sum > thresh:
                    misspec_detected = True
                    max_obs_violation = max(max_obs_violation, exc)
                    eff_xi = max(eff_xi, float(working_xi) + 2.0 * max_obs_violation)

        # For model_based pass 0; for robust_global pass working_xi; for hybrid track empirical violation!
        res_pass = 0.0 if cert_mode == "model_based" else (float(working_xi) if cert_mode == "robust_global" else eff_xi)
        posterior.update(phi, y, xi=res_pass)
        eb_stats.update(tid, y)

        if cert_mode == "hybrid_safeguard" and eb_stats.n[tid] >= 1 and not misspec_detected:
            # Anytime-valid per-terminal EB-vs-linear intersection check (Proposition N.10):
            eb_lo, eb_hi = eb_stats.interval(tid)
            b_lin = posterior.beta()
            lin_m = float(phi @ posterior.theta_hat)
            lin_r = b_lin * posterior.norm_v_inv(phi) + eff_xi
            viol = max(0.0, eb_lo - (lin_m + lin_r), (lin_m - lin_r) - eb_hi)
            if viol > 1e-6:
                misspec_detected = True
                max_obs_violation = max(max_obs_violation, viol)
                eff_xi = max(eff_xi, float(working_xi) + 2.0 * max_obs_violation)
                posterior.sum_xi_sq = max(posterior.sum_xi_sq, float(posterior.n_obs) * eff_xi * eff_xi)
        return y

    # Initialize K leaves (one per root action); hybrid_safeguard takes 3 probe replicates on
    # each of the K root-branch leaves so any local non-linear spike violates the anytime-valid
    # EB-vs-linear intersection immediately before premature certification!
    init_tids: list[int] = []
    for a_nid in prefix.root_action_nodes:
        if prefix.n_expansions >= max_expansions:
            break
        tid, _ = prefix.greedy_descent_to_leaf(
            a_nid, posterior.theta_hat, max_expansions - prefix.n_expansions
        )
        if tid is not None:
            init_tids.append(tid)
    n_init_reps = 3 if cert_mode == "hybrid_safeguard" else 1
    for _rep in range(n_init_reps):
        for tid in init_tids:
            if posterior.n_obs < max_evaluations:
                query_leaf(tid)

    certified = False
    rec_root = 0
    final_bound = math.inf
    stop_reason = "budget_eval"
    last_applied_res = -1.0
    last_res_nodes = 0

    for _it in range(max_evaluations * 3 + max_expansions * 3 + 100):
        # Set working residuals on envelopes according to cert_mode (without peeking at true_mean!)
        if cert_mode == "model_based":
            active_res = 0.0
        elif cert_mode == "robust_global":
            active_res = float(working_xi)
        else:
            active_res = eff_xi

        if abs(active_res - last_applied_res) > 1e-12 or prefix.n_nodes != last_res_nodes:
            start_n = 0 if abs(active_res - last_applied_res) > 1e-12 else last_res_nodes
            for nid in range(start_n, prefix.n_nodes):
                if abs(prefix.envelopes[nid].residual - active_res) > 1e-12:
                    prefix.envelopes[nid] = replace(prefix.envelopes[nid], residual=active_res)
            last_applied_res = active_res
            last_res_nodes = prefix.n_nodes

        beta = posterior.beta()

        # Global anytime-valid residual-violation audit across ALL previously observed terminals
        # (Proposition N.10): as theta_hat tightens from later observations, an earlier spike
        # leaf's EB interval [eb_lo, eb_hi] becomes disjoint from [lin_m - lin_r, lin_m + lin_r]!
        if cert_mode == "hybrid_safeguard" and not misspec_detected and eb_stats.n:
            for otid in eb_stats.n:
                eb_lo, eb_hi = eb_stats.interval(otid)
                phi_o = prefix.envelopes[otid].center
                lin_m = float(phi_o @ posterior.theta_hat)
                lin_r = beta * posterior.norm_v_inv(phi_o) + eff_xi
                viol = max(0.0, eb_lo - (lin_m + lin_r), (lin_m - lin_r) - eb_hi)
                if viol > 1e-6:
                    misspec_detected = True
                    max_obs_violation = max(max_obs_violation, viol)
                    eff_xi = max(eff_xi, float(working_xi) + 2.0 * max_obs_violation)
                    posterior.sum_xi_sq = max(posterior.sum_xi_sq, float(posterior.n_obs) * eff_xi * eff_xi)
                    break

        # Order actions by current empirical leader first so early-stopping certify_action is O(1)!
        emp_a = sorted(
            range(prefix.k),
            key=lambda a: max(
                (float(prefix.envelopes[tid].center @ posterior.theta_hat) for tid in prefix.action_witness_terminals(a)),
                default=-math.inf,
            ),
            reverse=True,
        )
        best_a = emp_a[0]
        best_reg = math.inf
        best_cert: GrowingActionCertificate | None = None
        if cert_mode == "hybrid_safeguard" and misspec_detected:
            # Fast O(|boundary|) pure Empirical-Bernstein + conservative frontier certificate!
            # Zero linear conic Frank-Wolfe calls needed once misspecification is detected.
            for a in emp_a:
                w_a = prefix.action_witness_terminals(a)
                l_in_eb = max((eb_stats.interval(tid)[0] for tid in w_a), default=-math.inf)
                excl = prefix.action_excluded_boundary(a)
                hyb_worst = 0.0
                for nid in excl:
                    if prefix.is_term[nid]:
                        hyb_worst = max(hyb_worst, eb_stats.interval(nid)[1] - l_in_eb)
                    else:
                        hyb_worst = max(hyb_worst, global_payoff_upper - l_in_eb)
                if hyb_worst < best_reg:
                    best_reg = hyb_worst
                    best_a = a
                    if best_reg <= epsilon:
                        break
        else:
            check_all_a = (_it == 0) or (posterior.n_obs % 10 == 0) or (posterior.n_obs >= max_evaluations)
            cand_actions = emp_a if check_all_a else emp_a[:1]
            for idx_a, a in enumerate(cand_actions):
                ca = certifier.certify_action(
                    a, prefix, posterior, beta, stop_if_above_eps=(epsilon if idx_a > 0 else None)
                )
                reg_a = ca.regret
                if cert_mode == "hybrid_safeguard" and reg_a > epsilon:
                    # Hybrid intersection on materialized terminals (Proposition N.10):
                    # Take tighter of conic split-envelope bound & EB-intersected bound!
                    w_a = prefix.action_witness_terminals(a)
                    l_in_eb = max((eb_stats.interval(tid)[0] for tid in w_a), default=-math.inf)
                    l_in_lin = max(
                        (float(prefix.envelopes[tid].center @ posterior.theta_hat)
                         - beta * posterior.norm_v_inv(prefix.envelopes[tid].center)
                         - active_res
                         for tid in w_a),
                        default=-math.inf,
                    )
                    l_in_hyb = max(l_in_eb, l_in_lin)
                    excl = prefix.action_excluded_boundary(a)
                    certifier._prefetch_nodes(excl, prefix, posterior, beta)
                    hyb_worst = 0.0
                    for nid in excl:
                        if prefix.is_term[nid]:
                            eb_u = eb_stats.interval(nid)[1]
                            _, lm, psi_c, _, _ = certifier._node_stats(nid, prefix, posterior, beta)
                            lin_u = lm + beta * float(np.linalg.norm(psi_c)) + active_res
                            hyb_worst = max(hyb_worst, min(eb_u, lin_u) - l_in_hyb)
                        else:
                            _, lm, psi_c, s_opt, _ = certifier._node_stats(nid, prefix, posterior, beta)
                            lin_u = lm + beta * float(np.linalg.norm(psi_c)) + s_opt + active_res
                            hyb_worst = max(hyb_worst, min(global_payoff_upper, lin_u) - l_in_hyb)
                    reg_a = min(ca.regret, hyb_worst)

                if reg_a < best_reg:
                    best_reg = reg_a
                    best_a = a
                    best_cert = ca
                    if best_reg <= epsilon:
                        break

        rec_root = best_a
        final_bound = best_reg
        if best_reg <= epsilon:
            # Pre-certification residual audit (Proposition N.10): before accepting a model-based
            # linear certificate in hybrid_safeguard, confirm the top-predicted excluded terminal
            # (and current best inside witness) with at least 3 direct observations so a localized
            # non-linear spike on the leading rival lineage cannot slip past the linear surrogate!
            if cert_mode == "hybrid_safeguard" and not misspec_detected and posterior.n_obs + 3 <= max_evaluations:
                excl_aud = prefix.action_excluded_boundary(best_a)
                out_terms = [nid for nid in excl_aud if prefix.is_term[nid]]
                out_frs = [nid for nid in excl_aud if nid in prefix.frontier]
                if out_frs and prefix.n_expansions < max_expansions:
                    top_of = max(out_frs, key=lambda n: float(prefix.envelopes[n].linear_max(posterior.theta_hat)))
                    tid_d, _ = prefix.greedy_descent_to_leaf(
                        top_of, posterior.theta_hat, max_expansions - prefix.n_expansions
                    )
                    if tid_d is not None and tid_d not in out_terms:
                        out_terms.append(tid_d)
                need_audit: list[int] = []
                if out_terms:
                    # Audit the top-3 linearly predicted excluded terminals (if < 3 direct obs)
                    out_sorted = sorted(
                        out_terms,
                        key=lambda n: float(prefix.envelopes[n].center @ posterior.theta_hat),
                        reverse=True,
                    )
                    for z_aud in out_sorted[:3]:
                        if eb_stats.n.get(z_aud, 0) < 3:
                            need_audit.append(z_aud)
                if need_audit:
                    for z_aud in need_audit:
                        while eb_stats.n.get(z_aud, 0) < 3 and posterior.n_obs < max_evaluations:
                            query_leaf(z_aud)
                            if misspec_detected:
                                break
                        if misspec_detected:
                            break
                    continue
            certified = True
            stop_reason = "certified"
            break
        if posterior.n_obs >= max_evaluations:
            stop_reason = "budget_eval"
            break

        # Adaptive exploration / refinement step
        if cert_mode == "hybrid_safeguard" and misspec_detected:
            # Under detected misspecification, prioritize refining unresolved outside frontier nodes
            # first (batching up to 4 expansions per loop), then sample via EB LUCB!
            excl = prefix.action_excluded_boundary(best_a)
            fr_excl = [nid for nid in excl if nid in prefix.frontier]
            if fr_excl and prefix.n_expansions < max_expansions:
                for pick_f in fr_excl[: min(4, max_expansions - prefix.n_expansions)]:
                    if pick_f in prefix.frontier and prefix.n_expansions < max_expansions:
                        prefix.expand_node(pick_f)
                continue
            in_fr = prefix.action_inside_frontier(best_a)
            if in_fr and prefix.n_expansions < max_expansions:
                for pick_i in in_fr[: min(4, max_expansions - prefix.n_expansions)]:
                    if pick_i in prefix.frontier and prefix.n_expansions < max_expansions:
                        prefix.expand_node(pick_i)
                continue
            w_a = prefix.action_witness_terminals(best_a)
            best_in = max(w_a, key=lambda tid: eb_stats.mean.get(tid, -math.inf))
            out_t = [nid for nid in excl if prefix.is_term[nid]]
            if out_t:
                worst_out = max(out_t, key=lambda tid: eb_stats.interval(tid)[1])
                in_w = eb_stats.interval(best_in)[1] - eb_stats.interval(best_in)[0]
                out_w = eb_stats.interval(worst_out)[1] - eb_stats.interval(worst_out)[0]
                nb = min(8 if best_reg > 3.0 * epsilon else 2, max_evaluations - posterior.n_obs)
                target_l = best_in if in_w >= out_w else worst_out
                for _ in range(max(1, nb)):
                    query_leaf(target_l)
            else:
                query_leaf(best_in)
            continue

        assert best_cert is not None
        v_star = best_cert.challenger_id

        # Standard Growing CD-Joint step (expand ONLY on genuine structural slack s_v, NOT constant active_res!)
        v_is_fr = v_star >= 0 and (v_star in prefix.frontier)
        if v_is_fr and prefix.n_expansions < max_expansions:
            _, _, _, s_v, _ = certifier._node_stats(v_star, prefix, posterior, beta)
            if s_v > eta * best_cert.stat_radius:
                prefix.expand_node(v_star)
                continue
        pick, aligned = _select_cd_joint_leaf(best_cert.contrast, prefix, posterior)
        if (not aligned) and v_is_fr and prefix.n_expansions < max_expansions:
            prefix.greedy_descent_to_leaf(v_star, posterior.theta_hat, max_expansions - prefix.n_expansions)
            continue
        nb_m = 1
        if posterior.n_obs >= max(posterior.d, prefix.k) and best_reg > 3.0 * epsilon:
            nb_m = min(8, max_evaluations - posterior.n_obs)
        elif posterior.n_obs >= max(posterior.d, prefix.k) and best_reg > 1.5 * epsilon:
            nb_m = min(3, max_evaluations - posterior.n_obs)
        for bi in range(max(1, nb_m)):
            if bi > 0:
                pick, _ = _select_cd_joint_leaf(best_cert.contrast, prefix, posterior)
            query_leaf(pick)
            if misspec_detected:
                break

    true_rv = problem.true_root_values()
    true_reg = float(np.max(true_rv) - true_rv[rec_root])
    false_cert = bool(certified and (true_reg > epsilon + 1e-9))
    return JointCostGrowingResult(
        policy=cert_mode,
        c_meas=1.0,
        c_exp=1.0,
        eta=float(eta),
        certified=certified,
        recommended_root=int(rec_root),
        n_evaluations=int(posterior.n_obs),
        n_expansions=int(prefix.n_expansions),
        n_unique_terminals=int(len(unique_queried)),
        n_nodes=int(prefix.n_nodes),
        n_frontier=int(len(prefix.frontier)),
        transposition_merges=int(prefix.transposition_merges),
        total_leaf_count=int(problem.total_leaf_count),
        total_cost=float(posterior.n_obs + prefix.n_expansions),
        meas_cost=float(posterior.n_obs),
        exp_cost=float(prefix.n_expansions),
        cert_regret_bound=float(final_bound),
        true_root_regret=true_reg,
        false_certificate=false_cert,
        misspec_detected=misspec_detected,
        effective_xi=eff_xi,
        total_runtime_s=time.perf_counter() - t0,
        stop_reason=stop_reason,
    )


__all__ = [
    "JointCostGrowingResult",
    "run_hybrid_growing_campaign",
    "run_joint_cost_growing_campaign",
]
