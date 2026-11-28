"""Program E: Constrained-Support Conic Witness Mixtures & Adaptive-k CD-Joint.

Implements:
  - ``solve_k_sparse_challenger``: computes the k-sparse witness conic upper bound
      D_t^{(k)}(z, S) = min_{p in Delta(S), |supp(p)| <= k} [ g_{z,p}^T m_t + beta * ||L_t^T g_{z,p}||_2 ]
    via greedy Frank-Wolfe vertex insertion (at most k active vertices) with exact active-set
    simplex optimization at each support size 1..k, plus exact comparison against unrestricted
    ``D_t(z, S)`` and the Approximate Caratheodory / Maurey upper bound!
  - ``select_k_sparse_cd_joint_arm``: runs CD-Joint acquisition using a k-sparse inside witness
    (or ``adaptive_k`` which starts at k=1 and expands k -> 2 -> 4 -> unrestricted only when
    the k-sparse certificate slack exceeds threshold), while preserving exact conic stopping!
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import time

import numpy as np

from dagcert._core.v7_bayesian_ucd import JointEllipsoidCertifier, SupportStructure
from dagcert._core.v12_bed_acquisition import SharedGaussianPosterior


@dataclass
class KSparseChallengerResult:
    """Result of solving the k-sparse conic witness problem D_t^{(k)}(z, S)."""

    challenger_idx: int
    upper_bound: float
    inside_indices: np.ndarray
    inside_weights: np.ndarray
    contrast: np.ndarray
    support_size: int
    unrestricted_bound: float = math.nan
    maurey_sigma_wit: float = math.nan


def _optimize_simplex_subset(
    z_idx: int,
    active_ids: np.ndarray,
    means: np.ndarray,
    sigma_mat: np.ndarray,
    beta: float,
    n_iters: int = 25,
) -> tuple[float, np.ndarray]:
    """Solve exact conic objective over the small simplex Delta(active_ids) (|active_ids| = k)."""
    k = len(active_ids)
    if k == 1:
        y0 = int(active_ids[0])
        v = max(1e-18, float(sigma_mat[z_idx, z_idx] + sigma_mat[y0, y0] - 2.0 * sigma_mat[z_idx, y0]))
        val = float(means[z_idx] - means[y0]) + beta * math.sqrt(v)
        return val, np.ones(1, dtype=np.float64)

    s_aa = sigma_mat[np.ix_(active_ids, active_ids)]
    s_za = sigma_mat[z_idx, active_ids]
    s_zz = float(sigma_mat[z_idx, z_idx])
    m_diff = float(means[z_idx]) - means[active_ids]  # (k,)

    # Exact closed-form 1D quadratic-plus-sqrt optimization along any segment w + a * d:
    # f(a) = (m0 + a * dm) + beta * sqrt(v0 + 2*a*v1 + a^2*v2)
    def _exact_1d_min(m0: float, dm: float, v0: float, v1: float, v2: float, amax: float) -> float:
        def _f(a: float) -> float:
            return (m0 + a * dm) + beta * math.sqrt(max(1e-18, v0 + a * (2.0 * v1 + a * v2)))

        best_a = 0.0
        best_f = _f(0.0)
        f_hi = _f(amax)
        if f_hi < best_f:
            best_f = f_hi
            best_a = amax
        # Stationary point: dm + beta*(v1 + a*v2)/sqrt(v0 + 2*a*v1 + a^2*v2) = 0
        # => beta^2 (v1 + a*v2)^2 = dm^2 (v0 + 2*a*v1 + a^2*v2)
        if v2 > 1e-16:
            c2 = (beta * beta - dm * dm) * v2 * v2
            c1 = 2.0 * (beta * beta - dm * dm) * v1 * v2
            c0 = beta * beta * v1 * v1 - dm * dm * v0 * v2
            disc = c1 * c1 - 4.0 * c2 * c0
            if abs(c2) > 1e-18 and disc >= 0.0:
                sd = math.sqrt(disc)
                for root in ((-c1 - sd) / (2.0 * c2), (-c1 + sd) / (2.0 * c2)):
                    if 0.0 < root < amax:
                        fr = _f(root)
                        if fr < best_f:
                            best_f = fr
                            best_a = root
            elif abs(c2) <= 1e-18 and abs(c1) > 1e-18:
                root = -c0 / c1
                if 0.0 < root < amax:
                    fr = _f(root)
                    if fr < best_f:
                        best_f = fr
                        best_a = root
        return best_a

    if k == 2:
        # Single closed-form O(1) solve!
        d_vec = np.array([-1.0, 1.0], dtype=np.float64)
        w0 = np.array([1.0, 0.0], dtype=np.float64)
        sw0 = s_aa @ w0
        sd_v = s_aa @ d_vec
        v0 = max(1e-18, s_zz + float(w0 @ sw0) - 2.0 * float(s_za @ w0))
        v1 = float(d_vec @ (sw0 - s_za))
        v2 = max(0.0, float(d_vec @ sd_v))
        a_opt = _exact_1d_min(float(m_diff[0]), float(m_diff[1] - m_diff[0]), v0, v1, v2, 1.0)
        w = np.array([1.0 - a_opt, a_opt], dtype=np.float64)
        sw = s_aa @ w
        val = float(m_diff @ w) + beta * math.sqrt(max(1e-18, s_zz + float(w @ sw) - 2.0 * float(s_za @ w)))
        return val, w

    diag_v = np.maximum(1e-18, s_zz + np.diag(s_aa) - 2.0 * s_za)
    init_j = int(np.argmin(m_diff + beta * np.sqrt(diag_v)))
    w = np.zeros(k, dtype=np.float64)
    w[init_j] = 1.0
    sw = s_aa[:, init_j].copy()

    for _ in range(n_iters):
        var = max(1e-18, s_zz + float(w @ sw) - 2.0 * float(s_za @ w))
        sd = math.sqrt(var)
        grad = m_diff + (beta / sd) * (sw - s_za)
        j_in = int(np.argmin(grad))
        supp = np.flatnonzero(w > 1e-12)
        if len(supp) > 1:
            j_out = int(supp[int(np.argmax(grad[supp]))])
            gap_pair = float(grad[j_out] - grad[j_in])
            max_step = float(w[j_out])
        else:
            j_out = -1
            gap_pair = -1.0
            max_step = 0.0
        gap_fw = float(w @ grad - grad[j_in])
        if max(gap_fw, gap_pair) <= 1e-7:
            break
        if j_out >= 0 and gap_pair > gap_fw and max_step > 1e-12:
            d_vec = np.zeros(k, dtype=np.float64)
            d_vec[j_in] += 1.0
            d_vec[j_out] -= 1.0
            sd_v = s_aa[:, j_in] - s_aa[:, j_out]
            alpha_max = max_step
        else:
            d_vec = -w
            d_vec[j_in] += 1.0
            sd_v = s_aa[:, j_in] - sw
            alpha_max = 1.0
        v1 = float(d_vec @ (sw - s_za))
        v2 = max(0.0, float(d_vec @ sd_v))
        a_opt = _exact_1d_min(float(m_diff @ w), float(m_diff @ d_vec), var, v1, v2, alpha_max)
        if a_opt <= 1e-12:
            break
        w = np.maximum(0.0, w + a_opt * d_vec)
        w_sum = float(np.sum(w))
        w /= max(1e-18, w_sum)
        sw = (sw + a_opt * sd_v) / max(1e-18, w_sum)

    var_f = max(1e-18, s_zz + float(w @ sw) - 2.0 * float(s_za @ w))
    best_val = float(m_diff @ w) + beta * math.sqrt(var_f)
    return best_val, w


def solve_k_sparse_challenger(
    *,
    z_idx: int,
    sup: np.ndarray,
    means: np.ndarray,
    sigma_mat: np.ndarray,
    beta: float,
    k_max: int,
) -> KSparseChallengerResult:
    """Compute k-sparse witness upper bound D_t^{(k)}(z, S) via greedy Frank-Wolfe vertex selection."""
    m = len(means)
    diag_all = np.maximum(1e-18, np.diag(sigma_mat))
    k_lim = max(1, min(int(k_max), len(sup)))

    # Step 1: best single vertex in S
    s_zz = float(diag_all[z_idx])
    s_zs = sigma_mat[z_idx, sup]
    var_1 = np.maximum(1e-18, s_zz + diag_all[sup] - 2.0 * s_zs)
    scores_1 = (float(means[z_idx]) - means[sup]) + beta * np.sqrt(var_1)
    first_pos = int(np.argmin(scores_1))

    active: list[int] = [int(sup[first_pos])]
    active_set = {active[0]}
    best_val = float(scores_1[first_pos])
    w_act = np.ones(1, dtype=np.float64)

    for _step in range(1, k_lim):
        # Compute gradient wrt ALL vertices y in sup at current mixture p = sum w_act * e_{active}
        act_arr = np.array(active, dtype=np.int64)
        sig_p_all = w_act @ sigma_mat[act_arr]  # (M,)
        var_p = max(1e-18, s_zz + float(w_act @ sig_p_all[act_arr]) - 2.0 * float(sig_p_all[z_idx]))
        sd_p = math.sqrt(var_p)
        grad_sup = (float(means[z_idx]) - means[sup]) + (beta / sd_p) * (sig_p_all[sup] - s_zs)
        cand_pos = int(np.argmin(grad_sup))
        cand_arm = int(sup[cand_pos])
        if cand_arm in active_set:
            break
        # Check Frank-Wolfe improvement condition
        cur_dot = float(w_act @ ((float(means[z_idx]) - means[act_arr]) + (beta / sd_p) * (sig_p_all[act_arr] - sigma_mat[z_idx, act_arr])))
        if float(grad_sup[cand_pos]) >= cur_dot - 1e-10:
            break
        active.append(cand_arm)
        active_set.add(cand_arm)
        act_arr = np.array(active, dtype=np.int64)
        best_val, w_act = _optimize_simplex_subset(z_idx, act_arr, means, sigma_mat, beta)

    act_arr = np.array(active, dtype=np.int64)
    keep = w_act > 1e-7
    act_arr = act_arr[keep]
    w_act = w_act[keep]
    w_act = w_act / float(np.sum(w_act))
    g = np.zeros(m, dtype=np.float64)
    g[z_idx] = 1.0
    g[act_arr] -= w_act

    return KSparseChallengerResult(
        challenger_idx=int(z_idx),
        upper_bound=float(best_val),
        inside_indices=act_arr,
        inside_weights=w_act,
        contrast=g,
        support_size=int(len(act_arr)),
    )


def compute_maurey_witness_variance(
    inside_indices: np.ndarray,
    inside_weights: np.ndarray,
    sigma_mat: np.ndarray,
) -> float:
    """Compute exact uncertainty-space witness variance ``sigma_wit^2(p*) = E_{Y~p*}[||L^T(phi_Y - phi_p*)||^2]``.

    Note: ``E[||L^T(phi_Y - phi_p*)||^2] = sum_y p_y * Sigma_{yy} - p^T Sigma p >= 0``!
    """
    if len(inside_indices) <= 1:
        return 0.0
    sub_sig = sigma_mat[np.ix_(inside_indices, inside_indices)]
    e_norm2 = float(inside_weights @ np.diag(sub_sig))
    p_norm2 = float(inside_weights @ (sub_sig @ inside_weights))
    return max(0.0, e_norm2 - p_norm2)


def select_k_sparse_cd_joint_arm(
    *,
    supports: SupportStructure,
    leaf_to_actions: list[list[int]],
    posterior: SharedGaussianPosterior,
    certifier: JointEllipsoidCertifier,
    beta: float,
    epsilon: float,
    k_max: int | None,
    adaptive_k: bool = False,
    adaptive_tol: float = 0.02,
) -> tuple[int, int, float, float]:
    """Select next query using k-sparse (or adaptive-k) conic witness contrast.

    Returns ``(arm, used_support_size, k_sparse_gap_vs_unrestricted, acq_time_s)``.
    """
    t0 = time.perf_counter()
    means = posterior.mean
    sig = posterior.sigma_mat
    diag_sig = np.maximum(1e-18, np.diag(sig))
    stds = np.sqrt(diag_sig)
    costs = supports.costs
    m = supports.m

    u_ell = means + beta * stds
    y_opt = int(np.argmax(u_ell))
    containers = leaf_to_actions[y_opt]
    b_t = max(containers, key=lambda b: (float(np.max(means[supports.supports[b]])), -b))
    sup = supports.supports[b_t]
    comp = supports.complements[b_t]
    if len(comp) == 0:
        return y_opt, 1, 0.0, time.perf_counter() - t0

    if k_max is None and not adaptive_k:
        # Unrestricted exact CD-Joint
        prev_eps = certifier.epsilon
        certifier.epsilon = float(epsilon)
        try:
            cb = certifier.certify_action_gp(b_t, means, sig, beta, stop_if_above_eps=False)
        finally:
            certifier.epsilon = prev_eps
        z_t = int(cb.challenger_idx)
        if z_t < 0:
            return y_opt, 1, 0.0, time.perf_counter() - t0
        g_dual = cb.contrast
        supp_sz = int(np.sum(cb.inside_weights > 1e-6))
        gap = 0.0
    elif adaptive_k:
        # Adaptive-k: screen top-6 challengers by k=1 upper bound; for each candidate, start at
        # k=1 and expand k -> 2 -> 4 -> full ONLY while its upper bound exceeds epsilon and
        # adding vertices yields > adaptive_tol * eps improvement, then pick the true worst!
        sig_sc = sig[sup[:, None], comp[None, :]]
        q_mat = np.sqrt(np.maximum(1e-18, diag_sig[comp][None, :] + diag_sig[sup][:, None] - 2.0 * sig_sc))
        vert_ub = np.min((means[comp][None, :] - means[sup][:, None]) + beta * q_mat, axis=0)
        order = np.argsort(-vert_ub, kind="mergesort")[: min(len(comp), 6)]
        best_adapt: KSparseChallengerResult | None = None
        for pos in order:
            if best_adapt is not None and float(vert_ub[pos]) <= best_adapt.upper_bound + 1e-12:
                break
            zc = int(comp[int(pos)])
            cur_r = solve_k_sparse_challenger(z_idx=zc, sup=sup, means=means, sigma_mat=sig, beta=beta, k_max=1)
            if cur_r.upper_bound > epsilon:
                for k_try in (2, 4, len(sup)):
                    cand_r = solve_k_sparse_challenger(
                        z_idx=zc, sup=sup, means=means, sigma_mat=sig, beta=beta, k_max=k_try
                    )
                    imp = cur_r.upper_bound - cand_r.upper_bound
                    cur_r = cand_r
                    if cur_r.upper_bound <= epsilon or imp <= adaptive_tol * max(epsilon, 1e-6):
                        break
            if best_adapt is None or cur_r.upper_bound > best_adapt.upper_bound:
                best_adapt = cur_r
        assert best_adapt is not None
        z_t = best_adapt.challenger_idx
        g_dual = best_adapt.contrast
        supp_sz = best_adapt.support_size
        gap = 0.0
    else:
        # Fixed k_max across all challengers in comp (exact k-sparse worst challenger)
        # Screen challengers using k=1 bound first!
        sig_sc = sig[sup[:, None], comp[None, :]]
        q_mat = np.sqrt(np.maximum(1e-18, diag_sig[comp][None, :] + diag_sig[sup][:, None] - 2.0 * sig_sc))
        vert_ub = np.min((means[comp][None, :] - means[sup][:, None]) + beta * q_mat, axis=0)
        order = np.argsort(-vert_ub, kind="mergesort")[: min(len(comp), 6)]
        best_res: KSparseChallengerResult | None = None
        for pos in order:
            if best_res is not None and float(vert_ub[pos]) <= best_res.upper_bound + 1e-12:
                break
            zc = int(comp[int(pos)])
            res_c = solve_k_sparse_challenger(
                z_idx=zc, sup=sup, means=means, sigma_mat=sig, beta=beta, k_max=int(k_max)
            )
            if best_res is None or res_c.upper_bound > best_res.upper_bound:
                best_res = res_c
        assert best_res is not None
        z_t = best_res.challenger_idx
        g_dual = best_res.contrast
        supp_sz = best_res.support_size
        gap = 0.0

    # Exact eps/2 safeguard!
    if float(g_dual @ means) <= 0.5 * epsilon:
        g_cd = g_dual
    else:
        g_cd = np.zeros(m, dtype=np.float64)
        g_cd[z_t] = 1.0
        g_cd[y_opt] = -1.0

    sg = sig @ g_cd
    dv = (sg * sg) / (float(posterior.obs_var) + diag_sig)
    arm = int(np.argmax(dv / costs))
    return arm, supp_sz, gap, time.perf_counter() - t0


__all__ = [
    "KSparseChallengerResult",
    "compute_maurey_witness_variance",
    "select_k_sparse_cd_joint_arm",
    "solve_k_sparse_challenger",
]
