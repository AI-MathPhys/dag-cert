"""Distribution-Free Localized Contrast Validation (DF-LCV & Multi-Epoch Survivor-Elimination DF-LCV-SE).

Extends Program C V8's pilot-fixed Gaussian intersection-union contrast test to arbitrary
bounded non-Gaussian observations ``Y in [0, 1]`` with ZERO reliance on GP correctness
for statistical safety. The correlated GP is responsible purely for efficiency: discovering
a promising candidate root action ``a_j``, optimizing retained mixtures ``p_{j,z} in Delta(S(a_j))``,
and predicting optimal validation sample counts ``{n_{j,x}}`` and per-outsider test families.

Provided exact finite-sample distribution-free contrast upper bounds / e-values (for any
predictable contrast ``g_z = e_z - sum_{y in S} p_{z,y} e_y`` and fresh independent draws
in ``[0, 1]``):
  1. ``hoeffding``: Exact weighted Hoeffding upper bound
       ``U_z = d_hat_z + sqrt(0.5 * v_z * log(1 / alpha))``.
  2. ``emp_bernstein``: Exact asymmetric predictable-plug-in Empirical-Bernstein
     supermartingale (Howard et al. 2021 / Waudby-Smith & Ramdas 2024 extended to
     signed weighted multi-arm contrasts), exploiting empirical variance ``sigma^2 << 1/4``
     and asymmetric support slack ``b_t = 1 - mu_hat`` (for ``w_t > 0``) or ``mu_hat``
     (for ``w_t < 0``).
  3. ``linear_kl``: Exact Linear-Tilt Bernoulli-MGF / Dual-KL e-value with outward-safe
     1-D KKT dual upper bound ``Psi_z(eta)``, exploiting endpoints near 0 and 1 on wide-gap
     outsiders.
  4. ``adaptive``: Predictable per-outsider selection between ``emp_bernstein`` and
     ``linear_kl`` chosen strictly before drawing block ``j`` (zero mixture penalty!).

Multi-epoch protocols:
  - ``full_block`` (``DF-LCV``): Re-tests all outsiders of ``a_j`` at each epoch ``j >= 1``
    with error budget ``sum_{j>=1} alpha_j <= delta``, reusing all prior validation blocks
    strictly for planning subsequent epochs.
  - ``survivor_elim`` (``DF-LCV-SE``): Permanently eliminates outsiders that pass
    ``U_z^{(j)}(alpha_j) <= eps`` while keeping the same candidate action ``a`` (and resets
    ``F_j = S(a')^c`` whenever switching candidate action ``a' != a``). Retains exact
    finite-sample ``<= delta`` error probability with NO outsider multiplicity factor!
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import time
from typing import Any, Literal, Sequence

import numpy as np
from scipy.optimize import linprog, minimize_scalar

from dagcert._core.v7_bayesian_ucd import JointEllipsoidCertifier, SupportStructure
from dagcert._core.v12_bed_acquisition import SharedGaussianPosterior
from dagcert.acquisition import select_gp_arm_with_beta
from dagcert.adaptive_ma import AdaptiveProgressState, select_adaptive_ma_query
from dagcert.localized_cert import (
    SummedTailCertifier,
    check_summed_tail_stopping,
    select_tail_coupled_adaptive_lma_query,
)

TestFamily = Literal["hoeffding", "emp_bernstein", "linear_kl", "adaptive"]
ProtocolMode = Literal["full_block", "survivor_elim"]


# =============================================================================
# 1. Exact Finite-Sample Distribution-Free Contrast Bounds & E-Values
# =============================================================================


def weighted_hoeffding_upper(
    obs_by_arm: dict[int, np.ndarray],
    z: int,
    ret_arms: Sequence[int],
    ret_weights: Sequence[float],
    alpha: float,
) -> tuple[float, float, float]:
    """Exact weighted Hoeffding upper bound on ``g_z^T mu`` for ``Y in [0, 1]``.

    Returns ``(upper_bound, d_hat, v_z)``.
    """
    yz = obs_by_arm[int(z)]
    nz = len(yz)
    if nz <= 0:
        return math.inf, math.nan, math.inf
    d_hat = float(np.mean(yz))
    v_z = 1.0 / float(nz)
    for y_idx, p_y in zip(ret_arms, ret_weights):
        py = float(p_y)
        if py <= 0.0:
            continue
        yy = obs_by_arm[int(y_idx)]
        ny = len(yy)
        if ny <= 0:
            return math.inf, math.nan, math.inf
        d_hat -= py * float(np.mean(yy))
        v_z += (py * py) / float(ny)
    rad = math.sqrt(0.5 * v_z * math.log(1.0 / max(1e-300, float(alpha))))
    return d_hat + rad, d_hat, v_z


def _psi_e(u: float) -> float:
    """Exact Fan-Grama-Liu / Howard exponential variance function ``-log(1 - u) - u`` for ``u in [0, 1)``."""
    if u <= 0.0:
        return 0.0
    if u >= 1.0 - 1e-15:
        return math.inf
    return -math.log1p(-u) - u


def _predictable_arm_eb_terms(
    y_arr: np.ndarray,
    prior_mean: float,
    prior_weight: float,
    is_positive_weight: bool,
    drift_cap: float = 0.15,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Compute strictly predictable squared residuals and asymmetry caps ``b_r`` for one arm.

    Enforces a deterministic predictable envelope ``b_r <= b_bar`` before observing ``y_arr``:
      - If ``is_positive_weight`` (outsider ``z``, ``w > 0``): ``b_r = 1 - mu_hat_{r-1}``,
        clipping ``mu_hat`` to ``[max(0.02, mu0 - drift_cap), 0.98]`` so
        ``b_bar = min(0.98, 1.0 - max(0.02, mu0 - drift_cap))``.
      - If ``not is_positive_weight`` (retained ``y``, ``w < 0``): ``b_r = mu_hat_{r-1}``,
        clipping ``mu_hat`` to ``[0.02, min(0.98, mu0 + drift_cap)]`` so
        ``b_bar = min(0.98, mu0 + drift_cap)``.

    Returns ``(sq_res, b_vec, b_bar)``.
    """
    n = len(y_arr)
    mu0 = min(0.98, max(0.02, float(prior_mean)))
    w0 = max(1e-6, float(prior_weight))
    if is_positive_weight:
        lo_c = max(0.02, mu0 - drift_cap)
        hi_c = 0.98
        b_bar = min(0.98, 1.0 - lo_c)
    else:
        lo_c = 0.02
        hi_c = min(0.98, mu0 + drift_cap)
        b_bar = hi_c

    # Predictable running mean strictly prior to draw r
    csum = np.empty(n, dtype=np.float64)
    csum[0] = 0.0
    if n > 1:
        np.cumsum(y_arr[:-1], out=csum[1:])
    counts = np.arange(n, dtype=np.float64)
    mu_pred = np.clip((w0 * mu0 + csum) / (w0 + counts), lo_c, hi_c)
    sq_res = (y_arr - mu_pred) ** 2
    b_vec = (1.0 - mu_pred) if is_positive_weight else mu_pred
    return sq_res, b_vec, float(b_bar)


def weighted_emp_bernstein_upper(
    obs_by_arm: dict[int, np.ndarray],
    z: int,
    ret_arms: Sequence[int],
    ret_weights: Sequence[float],
    prior_means: np.ndarray,
    prior_vars: np.ndarray,
    alpha: float,
    *,
    prior_weight: float = 2.0,
    grid_mults: tuple[float, ...] = (0.6, 1.0, 1.65),
    grid_weights: tuple[float, ...] = (0.15, 0.70, 0.15),
    include_hoeffding_mix: bool = False,
) -> tuple[float, float]:
    """Exact asymmetric predictable-plug-in Empirical-Bernstein upper bound on ``g_z^T mu``.

    Uses a strictly predictable finite mixture over tilting scales ``{eta_k}`` centered on
    the predictable optimal scale ``eta_*``, guaranteeing
    ``P(g_z^T mu > U_z | F_tilde_j) <= alpha`` for arbitrary bounded ``Y in [0, 1]``!

    Returns ``(upper_bound, d_hat)``.
    """
    yz = obs_by_arm[int(z)]
    nz = len(yz)
    if nz <= 0:
        return math.inf, math.nan

    # Collect active arm terms: (abs_w, sq_res, b_vec, b_bar, pred_var_contrib)
    d_hat = float(np.mean(yz))
    wz = 1.0 / float(nz)
    sq_z, bz, bbar_z = _predictable_arm_eb_terms(yz, float(prior_means[int(z)]), prior_weight, True)
    arm_terms: list[tuple[float, np.ndarray, np.ndarray, float]] = [(wz, sq_z, bz, bbar_z)]
    pred_v = max(1e-6, float(prior_vars[int(z)])) / float(nz)
    max_wb = wz * bbar_z
    v_hoef = 1.0 / float(nz)

    for y_idx, p_y in zip(ret_arms, ret_weights):
        py = float(p_y)
        if py <= 0.0:
            continue
        yy = obs_by_arm[int(y_idx)]
        ny = len(yy)
        if ny <= 0:
            return math.inf, math.nan
        d_hat -= py * float(np.mean(yy))
        wy = py / float(ny)
        sq_y, by, bbar_y = _predictable_arm_eb_terms(yy, float(prior_means[int(y_idx)]), prior_weight, False)
        arm_terms.append((wy, sq_y, by, bbar_y))
        pred_v += (py * py) * max(1e-6, float(prior_vars[int(y_idx)])) / float(ny)
        max_wb = max(max_wb, wy * bbar_y)
        v_hoef += (py * py) / float(ny)

    log1a = math.log(1.0 / max(1e-300, float(alpha)))
    eta_cap = 0.92 / max(1e-12, max_wb)
    eta_star = min(eta_cap, math.sqrt(2.0 * log1a / max(1e-12, pred_v)))
    eta_star = max(1e-6, eta_star)

    if include_hoeffding_mix:
        # Allocate 0.05 weight to Hoeffding and 0.95 to the EB grid
        eb_scale = 0.95
        best_u = d_hat + math.sqrt(0.5 * v_hoef * math.log(1.0 / max(1e-300, 0.05 * float(alpha))))
    else:
        eb_scale = 1.0
        best_u = math.inf

    for mult, pi_k in zip(grid_mults, grid_weights):
        eta = min(eta_cap, max(1e-6, eta_star * float(mult)))
        penalty = 0.0
        for w_abs, sq_r, b_v, _ in arm_terms:
            u_v = eta * w_abs * b_v
            # Vectorized psi_E(u) / b^2 = (-log(1-u) - u) / b^2
            psi_v = (-np.log1p(-u_v) - u_v) / (b_v * b_v)
            penalty += float(np.dot(psi_v, sq_r))
        log_thr = math.log(1.0 / max(1e-300, eb_scale * float(pi_k) * float(alpha)))
        u_k = d_hat + (log_thr + penalty) / eta
        if u_k < best_u:
            best_u = u_k

    return float(best_u), float(d_hat)


def dual_bernoulli_psi_upper(
    eta: float,
    nz: int,
    ret_weights: Sequence[float],
    ret_counts: Sequence[int],
    epsilon: float,
    *,
    n_bisect: int = 48,
) -> float:
    """Outward-safe exact dual upper bound on ``Psi_z(eta) = sup_{nu in [0,1]^M, g_z^T nu >= eps} sum n_x log(1 - nu_x + nu_x e^{-eta w_x})``.

    Because every ``tau >= 0`` yields a valid Lagrangian upper bound on the concave
    maximization over ``[0, 1]`` with linear constraint ``g_z^T nu >= eps``, evaluating the
    dual objective at the bisected ``tau >= 0`` is strictly outward-safe!
    """
    et = float(eta)
    eps = float(epsilon)
    nz_f = float(nz)
    az = math.expm1(-et / nz_f)  # in (-1, 0)
    if az >= -1e-15:
        return 0.0

    # Filter positive retained weights
    r_p: list[float] = []
    r_n: list[float] = []
    r_a: list[float] = []
    for p_y, ny in zip(ret_weights, ret_counts):
        py = float(p_y)
        if py > 1e-15:
            ny_f = float(ny)
            ay = math.expm1(et * py / ny_f)  # > 0
            r_p.append(py)
            r_n.append(ny_f)
            r_a.append(ay)

    def _eval_tau(tau: float) -> tuple[float, float, list[float]]:
        if tau <= 1e-18:
            vz = 0.0
            vys = [1.0] * len(r_p)
        else:
            vz = min(1.0, max(0.0, -nz_f / tau - 1.0 / az))
            vys = [
                min(1.0, max(0.0, ny_f / (tau * py) - 1.0 / ay))
                for py, ny_f, ay in zip(r_p, r_n, r_a)
            ]
        g_val = vz - sum(py * vy for py, vy in zip(r_p, vys))
        return g_val, vz, vys

    lo = 0.0
    hi = 1.0
    g_hi, _, _ = _eval_tau(hi)
    while g_hi < eps and hi < 1e14:
        hi *= 2.0
        g_hi, _, _ = _eval_tau(hi)

    for _ in range(int(n_bisect)):
        mid = 0.5 * (lo + hi)
        g_mid, _, _ = _eval_tau(mid)
        if g_mid < eps:
            lo = mid
        else:
            hi = mid

    g_fin, vz, vys = _eval_tau(hi)
    # Outward-safe exact dual upper bound at tau = hi >= 0:
    #   L(nu*(tau), tau) = sum_x phi_x(nu_x*(tau)) + tau * (g_z^T nu*(tau) - eps) >= Psi_z(eta)
    val = nz_f * math.log1p(az * vz)
    for ny_f, ay, vy in zip(r_n, r_a, vys):
        val += ny_f * math.log1p(ay * vy)
    val += hi * (g_fin - eps)
    return float(val)


def linear_tilt_kl_evalue(
    obs_by_arm: dict[int, np.ndarray],
    z: int,
    ret_arms: Sequence[int],
    ret_weights: Sequence[float],
    prior_means: np.ndarray,
    epsilon: float,
    *,
    grid_mults: tuple[float, ...] = (0.6, 1.0, 1.65),
    grid_weights: tuple[float, ...] = (0.15, 0.70, 0.15),
) -> tuple[float, float]:
    """Exact finite-sample Linear-Tilt Bernoulli-MGF / Dual-KL e-value for ``H_{0,z}: g_z^T mu >= eps``.

    Satisfies ``E[E_z | F_tilde_j] <= 1`` under ``H_{0,z}`` for arbitrary bounded ``Y in [0, 1]``!
    Rejects ``H_{0,z}`` (certifies outsider ``z``) iff ``e_val >= 1 / alpha``.

    Returns ``(e_value, d_hat)``.
    """
    yz = obs_by_arm[int(z)]
    nz = len(yz)
    if nz <= 0:
        return 0.0, math.nan

    d_hat = float(np.mean(yz))
    mu_z = min(0.98, max(0.02, float(prior_means[int(z)])))
    d_pred = mu_z
    v_bern = mu_z * (1.0 - mu_z) / float(nz)
    active_p: list[float] = []
    active_n: list[int] = []
    for y_idx, p_y in zip(ret_arms, ret_weights):
        py = float(p_y)
        if py <= 1e-15:
            continue
        yy = obs_by_arm[int(y_idx)]
        ny = len(yy)
        if ny <= 0:
            return 0.0, math.nan
        d_hat -= py * float(np.mean(yy))
        mu_y = min(0.98, max(0.02, float(prior_means[int(y_idx)])))
        d_pred -= py * mu_y
        v_bern += (py * py) * mu_y * (1.0 - mu_y) / float(ny)
        active_p.append(py)
        active_n.append(ny)

    gap_pred = max(0.01, float(epsilon) - d_pred)
    eta0 = max(0.25, min(60.0 * nz, gap_pred / max(1e-4, v_bern)))

    # Mixture of exact e-values is an exact e-value (strictly tighter than max_k pi_k E_k!)
    e_mix = 0.0
    for mult, pi_k in zip(grid_mults, grid_weights):
        eta = max(1e-3, eta0 * float(mult))
        psi_hi = dual_bernoulli_psi_upper(eta, nz, active_p, active_n, epsilon)
        log_e = -eta * d_hat - psi_hi
        if log_e > 500.0:
            return float("inf"), float(d_hat)
        if log_e > -500.0:
            e_mix += float(pi_k) * math.exp(log_e)
    return float(e_mix), float(d_hat)


# =============================================================================
# 2. Adaptive Predictable Validation Count Planner (Strictly F_tilde_j-Measurable)
# =============================================================================


def _min_nz_hoeffding(gap: float, ret_v: float, log1a: float, max_nz: int) -> int:
    rhs = (2.0 * gap * gap / max(1e-12, log1a)) - ret_v
    if rhs <= 1e-12:
        return max_nz + 1
    return max(1, int(math.ceil(1.0 / rhs)))


def _min_nz_eb(
    gap: float,
    mu_z: float,
    sig_z2: float,
    ret_terms: Sequence[tuple[float, float, float, int]],  # (p_y, bbar_y, sig_y2, n_y)
    log1a: float,
    max_nz: int,
) -> int:
    """Smallest integer ``n_z >= 1`` satisfying expected asymmetric EB radius <= gap."""
    mu0 = min(0.98, max(0.02, float(mu_z)))
    b_z = min(0.98, 1.0 - max(0.02, mu0 - 0.15))
    # Use log(1 / (0.70 * alpha)) to match center mixture weight 0.70 cleanly!
    log_eff = log1a + math.log(1.0 / 0.70)
    ret_wb = max((p_y * b_y / float(n_y) for p_y, b_y, _, n_y in ret_terms), default=0.0)
    ret_var = sum((p_y * p_y) * sy2 / float(n_y) for p_y, _, sy2, n_y in ret_terms)

    def _can(nz: int) -> bool:
        wz = 1.0 / float(nz)
        max_wb = max(wz * b_z, ret_wb)
        v_tot = max(1e-8, sig_z2 / float(nz) + ret_var)
        eta_cap = 0.90 / max(1e-12, max_wb)
        eta = min(eta_cap, math.sqrt(2.0 * log_eff / v_tot))
        if eta <= 1e-12:
            return False
        uz = eta * wz * b_z
        pen = float(nz) * (_psi_e(uz) / (b_z * b_z)) * sig_z2
        for p_y, b_y, sy2, n_y in ret_terms:
            uy = eta * (p_y / float(n_y)) * b_y
            pen += float(n_y) * (_psi_e(uy) / (b_y * b_y)) * sy2
        return (log_eff + pen) / eta <= gap

    lo = max(1, int(math.ceil(b_z * log_eff / max(1e-9, gap))))
    if lo > max_nz:
        return max_nz + 1
    if _can(lo):
        return lo
    hi = lo
    while hi < max_nz and not _can(hi):
        hi = min(max_nz, max(hi + 1, hi * 2))
    if not _can(hi):
        return max_nz + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if _can(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def _bernoulli_kl(p: float, q: float) -> float:
    """Exact Bernoulli KL divergence ``KL(p || q)`` for ``p, q in (0, 1)``."""
    pc = min(1.0 - 1e-12, max(1e-12, float(p)))
    qc = min(1.0 - 1e-12, max(1e-12, float(q)))
    return pc * math.log(pc / qc) + (1.0 - pc) * math.log((1.0 - pc) / (1.0 - qc))


def _min_nz_kl(
    mu_z: float,
    ret_means: Sequence[float],
    ret_weights: Sequence[float],
    ret_counts: Sequence[int],
    epsilon: float,
    log1a: float,
    max_nz: int,
    *,
    gap_shrink: float = 0.85,
) -> int:
    """Smallest integer ``n_z >= 1`` whose predicted Linear-Tilt KL log e-value >= log(1/(0.7*alpha))."""
    if max_nz <= 0:
        return max_nz + 1
    mz = min(0.98, max(0.02, float(mu_z)))
    ret_m = sum(float(p) * min(0.98, max(0.02, float(my))) for p, my in zip(ret_weights, ret_means))
    eff_gap = (float(epsilon) + ret_m - mz) * float(gap_shrink)
    if eff_gap <= 1e-6:
        return max_nz + 1
    log_eff = log1a + math.log(1.0 / 0.70)

    # Instant closed-form lower bound: even with infinite retained samples (n_y = inf),
    # linear-tilt Bernoulli KL needs at least ceil(log_eff / KL(mz || mz + eff_gap)) draws!
    q_lim = min(0.99, mz + eff_gap)
    kl_lim = _bernoulli_kl(mz, q_lim)
    lo_lb = max(1, int(math.ceil(log_eff / max(1e-12, kl_lim))))
    if lo_lb > max_nz:
        return max_nz + 1

    d_plan = float(epsilon) - eff_gap
    ret_vb = sum(
        (float(p) ** 2) * min(0.98, max(0.02, float(my))) * (1.0 - min(0.98, max(0.02, float(my)))) / float(ny)
        for p, my, ny in zip(ret_weights, ret_means, ret_counts)
    )

    def _can(nz: int) -> bool:
        vb = mz * (1.0 - mz) / float(nz) + ret_vb
        eta0 = max(0.25, min(60.0 * nz, eff_gap / max(1e-4, vb)))
        for mult in (1.0, 1.65, 0.6):
            eta = max(1e-3, eta0 * mult)
            psi_hi = dual_bernoulli_psi_upper(eta, nz, ret_weights, ret_counts, epsilon, n_bisect=24)
            if -eta * d_plan - psi_hi >= log_eff:
                return True
        return False

    cap_kl = min(40, max_nz)
    if lo_lb > cap_kl:
        return max_nz + 1
    if _can(lo_lb):
        return lo_lb
    hi = min(cap_kl, lo_lb + 2)
    while hi < cap_kl and not _can(hi):
        hi = min(cap_kl, max(hi + 1, hi * 2))
    if not _can(hi):
        return max_nz + 1
    lo = lo_lb + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if _can(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def plan_validation_block(
    *,
    action: int,
    survivors: Sequence[int],
    supports: SupportStructure,
    pred_means: np.ndarray,
    pred_vars: np.ndarray,
    gp_sigma_mat: np.ndarray | None,
    epsilon: float,
    alpha: float,
    test_family: TestFamily,
    budget_left: int,
    mixture_mode: Literal["singleton", "top_mix"] = "top_mix",
    power_buffer: float = 1.25,
    gp_unc_kappa: float = 0.35,
) -> tuple[dict[int, tuple[list[int], list[float]]], dict[int, int], dict[int, TestFamily]]:
    """Design strictly predictable mixtures, per-arm counts, and per-outsider test families.

    Returns ``(mixtures_by_z, counts_by_arm, family_by_z)``.
    """
    sup = supports.supports[int(action)]
    surv_list = [int(z) for z in survivors]
    if not surv_list:
        return {}, {}, {}

    # 1. Choose retained witness pool R subset S(action)
    sup_means = pred_means[sup]
    best_local = int(np.argmax(sup_means))
    y_best = int(sup[best_local])
    best_m = float(sup_means[best_local])

    if mixture_mode == "top_mix" and len(sup) >= 2:
        # Include up to 2 near-tied top retained variants within 0.004 of best_m, weighted by inverse variance
        close = [int(sup[i]) for i in range(len(sup)) if float(sup_means[i]) >= best_m - 0.004]
        close.sort(key=lambda y: (-float(pred_means[y]), float(pred_vars[y]), y))
        ret_arms = close[:2]
        if len(ret_arms) == 1:
            ret_weights = [1.0]
        else:
            inv_v = np.array([1.0 / max(1e-4, float(pred_vars[y])) for y in ret_arms], dtype=np.float64)
            w = inv_v / float(np.sum(inv_v))
            ret_weights = [float(x) for x in w]
    else:
        ret_arms = [y_best]
        ret_weights = [1.0]

    mixtures_by_z: dict[int, tuple[list[int], list[float]]] = {z: (ret_arms, ret_weights) for z in surv_list}
    ret_mean = sum(py * float(pred_means[y]) for y, py in zip(ret_arms, ret_weights))
    ret_means_list = [float(pred_means[y]) for y in ret_arms]
    ret_bbar_list = [min(0.98, min(0.98, max(0.02, float(pred_means[y]))) + 0.15) for y in ret_arms]
    ret_vars_list = [max(1e-5, float(pred_vars[y])) for y in ret_arms]

    # Compute predictable planning gaps for every surviving outsider
    log1a = math.log(1.0 / max(1e-300, float(alpha)))
    raw_gaps = np.empty(len(surv_list), dtype=np.float64)
    for i, z in enumerate(surv_list):
        gp_sd = 0.0
        if gp_sigma_mat is not None and gp_unc_kappa > 0.0:
            v_gp = float(gp_sigma_mat[z, z])
            for y, py in zip(ret_arms, ret_weights):
                v_gp -= 2.0 * py * float(gp_sigma_mat[z, y])
                for y2, py2 in zip(ret_arms, ret_weights):
                    v_gp += py * py2 * float(gp_sigma_mat[y, y2])
            gp_sd = math.sqrt(max(0.0, v_gp))
        g_raw = float(epsilon) + ret_mean - float(pred_means[z]) - float(gp_unc_kappa) * gp_sd
        raw_gaps[i] = max(0.008, g_raw / max(1.0, float(power_buffer)))

    # 2. Sweep total retained budget N_ret and pick minimum total cost allocation
    n_surv = len(surv_list)
    max_per_arm = max(4, min(4000, max(budget_left // 2, 10)))
    n_ret_grid = [n for n in (12, 24, 48, 96, 180, 340, 650, 1200, 2400) if n <= max(24, budget_left // 2)]
    if not n_ret_grid:
        n_ret_grid = [max(2, budget_left // (n_surv + 1))]

    best_total = 10**18
    best_counts: dict[int, int] | None = None
    best_fams: dict[int, TestFamily] | None = None

    for n_ret_tot in n_ret_grid:
        # Distribute n_ret_tot across ret_arms proportional to p_y * sqrt(var_y)
        if len(ret_arms) == 1:
            r_counts = [int(n_ret_tot)]
        else:
            alloc_w = np.array([py * math.sqrt(vy) for py, vy in zip(ret_weights, ret_vars_list)], dtype=np.float64)
            alloc_w /= max(1e-12, float(np.sum(alloc_w)))
            r_counts = [max(2, int(round(n_ret_tot * float(aw)))) for aw in alloc_w]
        ret_v_hoef = sum((py * py) / float(ny) for py, ny in zip(ret_weights, r_counts))
        ret_eb_terms = [
            (py, by, vy, ny) for py, by, vy, ny in zip(ret_weights, ret_bbar_list, ret_vars_list, r_counts)
        ]

        tot = sum(r_counts)
        cur_counts: dict[int, int] = {y: ny for y, ny in zip(ret_arms, r_counts)}
        cur_fams: dict[int, TestFamily] = {}
        feasible = True

        for i, z in enumerate(surv_list):
            g_z = float(raw_gaps[i])
            mz = float(pred_means[z])
            vz = max(1e-5, float(pred_vars[z]))
            if test_family == "hoeffding":
                nz = _min_nz_hoeffding(g_z, ret_v_hoef, log1a, max_per_arm)
                fam: TestFamily = "hoeffding"
            elif test_family == "emp_bernstein":
                nz = _min_nz_eb(g_z, mz, vz, ret_eb_terms, log1a, max_per_arm)
                fam = "emp_bernstein"
            elif test_family == "linear_kl":
                nz = _min_nz_kl(
                    mz, ret_means_list, ret_weights, r_counts, epsilon, log1a, max_per_arm,
                    gap_shrink=1.0 / max(1.0, float(power_buffer)),
                )
                fam = "linear_kl"
            else:
                # 3-way strictly predictable per-outsider selector: min(Hoeffding, EB, Linear-Tilt KL)
                # Zero mixture penalty because fam is F_tilde_j-measurable before drawing block j!
                nhoef = _min_nz_hoeffding(g_z, ret_v_hoef, log1a, max_per_arm)
                neb = _min_nz_eb(g_z, mz, vz, ret_eb_terms, log1a, min(max_per_arm, nhoef + 1))
                if neb <= nhoef + 1:
                    nz = neb
                    fam = "emp_bernstein"
                else:
                    nz = nhoef
                    fam = "hoeffding"
                # Only test exact KL when it can strictly save >= 2 samples over min(Hoef, EB)
                if nz >= 4:
                    nkl = _min_nz_kl(
                        mz, ret_means_list, ret_weights, r_counts, epsilon, log1a, min(max_per_arm, nz - 2),
                        gap_shrink=1.0 / max(1.12, float(power_buffer) * 1.05),
                    )
                    if nkl <= nz - 2:
                        nz = nkl
                        fam = "linear_kl"

            if nz > max_per_arm:
                feasible = False
                break
            cur_counts[z] = int(nz)
            cur_fams[z] = fam
            tot += int(nz)
            if tot >= best_total:
                feasible = False
                break

        if feasible and tot < best_total:
            best_total = tot
            best_counts = cur_counts
            best_fams = cur_fams

    # Fallback if no grid point satisfied strict max_per_arm (e.g., tight budget_left):
    # allocate proportionally to 1 / raw_gaps^2 within remaining budget!
    if best_counts is None or best_fams is None:
        n_ret_fb = max(2, min(budget_left // 3, 200))
        per_r = max(1, n_ret_fb // len(ret_arms))
        best_counts = {y: per_r for y in ret_arms}
        rem = max(n_surv, budget_left - per_r * len(ret_arms))
        inv_g2 = 1.0 / np.maximum(1e-4, raw_gaps * raw_gaps)
        inv_g2 /= float(np.sum(inv_g2))
        best_fams = {}
        for i, z in enumerate(surv_list):
            best_counts[z] = max(1, int(round(rem * float(inv_g2[i]))))
            best_fams[z] = "emp_bernstein" if test_family == "adaptive" else test_family

    # Scale down gracefully if total block cost exceeds budget_left (preserving >= 1 per active arm)
    tot_planned = sum(best_counts.values())
    if tot_planned > budget_left and budget_left >= len(best_counts):
        scale = float(budget_left - len(best_counts)) / max(1.0, float(tot_planned - len(best_counts)))
        scaled: dict[int, int] = {}
        for x, nx in best_counts.items():
            scaled[x] = max(1, 1 + int(math.floor((nx - 1) * scale)))
        # Trim any residual excess from largest arms
        excess = sum(scaled.values()) - budget_left
        if excess > 0:
            for x in sorted(scaled.keys(), key=lambda k: -scaled[k]):
                if excess <= 0:
                    break
                take = min(excess, scaled[x] - 1)
                scaled[x] -= take
                excess -= take
        best_counts = scaled

    return mixtures_by_z, best_counts, best_fams


# =============================================================================
# 3. Complete GP-Guided Distribution-Free Localized Validation Campaign Runner
# =============================================================================


@dataclass
class DFLCVResult:
    """Standardized result for one GP-guided DF-LCV / DF-LCV-SE campaign."""

    certified: bool
    recommended_root: int
    n_evaluations: int
    pilot_evaluations: int
    val_evaluations: int
    n_epochs: int
    n_action_switches: int
    kl_frac_epoch1: float
    survivors_after_epoch1: int
    true_root_regret: float
    false_certificate: bool
    pilot_time_s: float
    val_plan_time_s: float
    val_test_time_s: float
    total_runtime_s: float


def _epoch_alpha_schedule(delta: float, epoch_idx: int, *, mode: str = "front_geom") -> float:
    """Strictly summable epoch error budget ``sum_{j>=1} alpha_j <= delta``."""
    d = float(delta)
    j = int(epoch_idx)
    if mode == "front_geom":
        # alpha_1 = 0.45 d, alpha_2 = 0.25 d, alpha_j = 0.30 d * 2^{-(j-2)} for j >= 3 (sum = d!)
        if j == 1:
            return 0.45 * d
        if j == 2:
            return 0.25 * d
        return 0.30 * d * (0.5 ** (j - 2))
    # Classic quadratic 6 * delta / (pi^2 * j^2)
    return (6.0 * d) / (math.pi * math.pi * float(j * j))


def run_df_lcv_campaign(
    *,
    supports: SupportStructure,
    leaf_to_actions: Sequence[Sequence[int]],
    kernel: np.ndarray,
    prior_mean: float,
    obs_std: float,
    oracle: Any,
    regrets: Sequence[float],
    epsilon: float,
    delta: float = 0.05,
    cap: int = 25000,
    pilot_policy: str = "adaptive_lma_cd_tail_coupled",
    pilot_delta: float = 0.05,
    pilot_cap: int = 1200,
    test_family: TestFamily = "adaptive",
    protocol: ProtocolMode = "survivor_elim",
    mixture_mode: Literal["singleton", "top_mix"] = "top_mix",
    reuse_val_for_planning: bool = True,
    power_buffer_e1: float = 1.18,
    power_buffer_later: float = 1.32,
    seed: int = 0,
) -> DFLCVResult:
    """Run one complete GP-guided Distribution-Free Localized Contrast Validation campaign.

    Phase 1 (GP Pilot): Runs correlated GP exploration (``pilot_policy``) until the GP
    Summed-Tail certificate triggers at ``pilot_delta`` (or ``pilot_cap`` assays).
    Phase 2 (Fresh Validation Blocks ``j = 1, 2, ...``): Freezes ``(a_j, {p_{j,z}}, {n_{j,x}}, {T_{j,z}})``
    strictly from ``F_tilde_j``, draws fresh independent ``[0, 1]`` validation observations,
    and certifies ``a_j`` when all active outsiders pass at level ``alpha_j`` (with ZERO
    Bonferroni over outsiders and ZERO reliance on GP correctness!).
    """
    t0 = time.perf_counter()
    m = supports.m
    leaves = supports.leaves
    r_rank = int(np.linalg.matrix_rank(kernel))
    post = SharedGaussianPosterior(kernel, prior_mean, obs_std, delta=pilot_delta, contrast_rank=min(m - 1, r_rank))
    st_cert = SummedTailCertifier(
        supports, epsilon=epsilon, delta=pilot_delta, max_pool=24, max_qp_outsiders=20,
        optimize_qp=True, check_singular=False,
    )
    ell_cert = JointEllipsoidCertifier(supports, epsilon=epsilon, solver="colgen_lazy", exact_linear_mean=False)
    pstate = AdaptiveProgressState()
    acq_rng = np.random.default_rng((int(seed) * 1000003 + 7331) & 0xFFFFFFFFFFFFFFFF)

    # Running empirical arm stats (for predictable variance estimation, strictly updated AFTER each step/block!)
    emp_n = np.zeros(m, dtype=np.int64)
    emp_sum = np.zeros(m, dtype=np.float64)
    emp_sum2 = np.zeros(m, dtype=np.float64)

    def _record_obs(arm_idx: int, y_val: float, update_gp: bool = True) -> None:
        emp_n[arm_idx] += 1
        emp_sum[arm_idx] += y_val
        emp_sum2[arm_idx] += y_val * y_val
        if update_gp:
            post.observe(arm_idx, y_val)

    # ------------------------------------------------------------------
    # Phase 1: Correlated GP-Guided Pilot Exploration
    # ------------------------------------------------------------------
    tp0 = time.perf_counter()
    eff_pilot_cap = min(int(pilot_cap), max(10, int(cap) // 4))
    pilot_action: int | None = None
    pilot_evals = 0
    beta_pilot = float(post.beta())

    for step in range(1, eff_pilot_cap + 1):
        t_done = step - 1
        if t_done >= 12 and (t_done % 10 == 0 or t_done == eff_pilot_cap):
            ok_p, act_p, _, _ = check_summed_tail_stopping(st_cert, post.mean, post.sigma_mat)
            if ok_p:
                pilot_action = int(act_p)
                break

        if pilot_policy == "adaptive_lma_cd_tail_coupled":
            sel = select_tail_coupled_adaptive_lma_query(
                supports=supports,
                leaf_to_actions=leaf_to_actions,
                posterior=post,
                st_certifier=st_cert,
                delta=pilot_delta,
                epsilon=epsilon,
                step_idx=t_done,
                gamma=0.75,
                credit_cap=4.0,
                progress_state=pstate,
                use_cpp=True,
            )
            arm = int(sel.arm)
        elif pilot_policy == "adaptive_lma_cd":
            sel = select_adaptive_ma_query(
                supports=supports,
                leaf_to_actions=leaf_to_actions,
                posterior=post,
                certifier=ell_cert,
                beta=beta_pilot,
                epsilon=epsilon,
                step_idx=t_done,
                objective="lma_cubic",
                gamma=0.75,
                kappa_scale=0.5,
                gate_mode="credit",
                credit_cap=4.0,
                progress_state=pstate,
                cd_stop_if_above_eps=True,
                cached_root_cert=None,
                root_selection_mode="mean_tiebreak",
                use_cpp=True,
            )
            arm = int(sel.arm)
        else:
            arm = int(
                select_gp_arm_with_beta(
                    pilot_policy,
                    supports,
                    leaf_to_actions,
                    post,
                    ell_cert,
                    beta_pilot,
                    epsilon,
                    step=step,
                    delta=pilot_delta,
                    rng=acq_rng,
                    use_cpp=True,
                )
            )
        y_val = float(oracle.sample(leaves[arm]))
        _record_obs(arm, y_val, update_gp=True)
        pilot_evals += 1

    if pilot_action is None:
        # Pick empirical GP best root action
        means_p = post.mean
        pilot_action = int(max(range(supports.k), key=lambda a: (float(np.max(means_p[supports.supports[a]])), -a)))
    pilot_time_s = time.perf_counter() - tp0

    # Snapshot pilot-only GP state if reuse_val_for_planning is False (for ablation!)
    pilot_mean_snap = post.mean.copy()
    pilot_sig_snap = post.sigma_mat.copy()
    pilot_emp_n_snap = emp_n.copy()
    pilot_emp_sum_snap = emp_sum.copy()
    pilot_emp_sum2_snap = emp_sum2.copy()

    def _predictable_means_and_vars() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Strictly F_tilde_j-measurable arm mean & variance estimates."""
        if reuse_val_for_planning:
            gm, gs = post.mean, post.sigma_mat
            en, es, es2 = emp_n, emp_sum, emp_sum2
        else:
            gm, gs = pilot_mean_snap, pilot_sig_snap
            en, es, es2 = pilot_emp_n_snap, pilot_emp_sum_snap, pilot_emp_sum2_snap

        # Pooled empirical variance estimate across all observed arms with >= 2 samples
        obs_mask = en >= 2
        if np.any(obs_mask):
            ss_tot = float(np.sum(np.maximum(0.0, es2[obs_mask] - (es[obs_mask] ** 2) / en[obs_mask])))
            dof_tot = float(np.sum(en[obs_mask] - 1))
            pooled_var = max(1e-4, ss_tot / max(1.0, dof_tot))
        else:
            pooled_var = float(obs_std) ** 2
        # Mild upward regularization (1.15x) protects against underestimating noise on unseen arms
        base_var = min(0.25, max(1e-4, 1.15 * pooled_var))

        p_means = np.clip(gm.copy(), 0.01, 0.99)
        p_vars = np.full(m, base_var, dtype=np.float64)
        for i in range(m):
            ni = int(en[i])
            if ni >= 1:
                mi_emp = float(es[i]) / float(ni)
                # Empirical Bayes shrinkage toward GP mean
                w_emp = float(ni) / (float(ni) + 3.0)
                p_means[i] = min(0.99, max(0.01, w_emp * mi_emp + (1.0 - w_emp) * float(p_means[i])))
            if ni >= 3:
                vi_emp = max(0.0, (float(es2[i]) - (float(es[i]) ** 2) / float(ni)) / float(ni - 1))
                w_v = float(ni - 1) / (float(ni - 1) + 6.0)
                p_vars[i] = min(0.25, max(1e-4, w_v * vi_emp + (1.0 - w_v) * base_var))
        return p_means, p_vars, gs

    # ------------------------------------------------------------------
    # Phase 2: Sequential Fresh Validation Blocks (DF-LCV / DF-LCV-SE)
    # ------------------------------------------------------------------
    cur_action = int(pilot_action)
    survivors: list[int] = [int(z) for z in supports.complements[cur_action]]
    val_evals = 0
    n_epochs = 0
    n_switches = 0
    val_plan_time_s = 0.0
    val_test_time_s = 0.0
    kl_frac_e1 = 0.0
    surv_after_e1 = len(survivors)
    certified = False

    if not survivors:
        certified = True

    while (not certified) and (pilot_evals + val_evals < int(cap)):
        n_epochs += 1
        alpha_j = _epoch_alpha_schedule(delta, n_epochs, mode="front_geom")
        budget_left = int(cap) - (pilot_evals + val_evals)
        if budget_left < len(survivors) + 1:
            break

        # Plan block strictly from F_tilde_j
        tpl0 = time.perf_counter()
        p_means, p_vars, gp_sig = _predictable_means_and_vars()
        pbuf = power_buffer_e1 if (n_epochs == 1 and protocol == "survivor_elim") else (
            power_buffer_later if protocol == "survivor_elim" else max(1.45, power_buffer_later)
        )
        # In survivor_elim Epoch 1, avoid inflating all 500 far outsiders by gp_sd (survivors get refined in Epoch 2!)
        gp_k = 0.0 if (protocol == "survivor_elim" and n_epochs == 1) else (0.20 if protocol == "full_block" else 0.10)
        mix_by_z, counts_by_arm, fam_by_z = plan_validation_block(
            action=cur_action,
            survivors=survivors,
            supports=supports,
            pred_means=p_means,
            pred_vars=p_vars,
            gp_sigma_mat=gp_sig if reuse_val_for_planning else pilot_sig_snap,
            epsilon=epsilon,
            alpha=alpha_j,
            test_family=test_family,
            budget_left=budget_left,
            mixture_mode=mixture_mode,
            power_buffer=pbuf,
            gp_unc_kappa=gp_k,
        )
        val_plan_time_s += time.perf_counter() - tpl0
        if n_epochs == 1 and fam_by_z:
            kl_frac_e1 = float(sum(1 for f in fam_by_z.values() if f == "linear_kl")) / float(len(fam_by_z))

        # Draw FRESH independent observations strictly according to frozen counts_by_arm!
        obs_by_arm: dict[int, np.ndarray] = {}
        for x_arm in sorted(counts_by_arm.keys()):
            nx = int(counts_by_arm[x_arm])
            lf = leaves[x_arm]
            arr = np.fromiter((float(oracle.sample(lf)) for _ in range(nx)), dtype=np.float64, count=nx)
            obs_by_arm[x_arm] = arr
            val_evals += nx

        # Evaluate exact distribution-free level-alpha_j tests on each z in survivors!
        tt0 = time.perf_counter()
        next_survivors: list[int] = []
        inv_alpha = 1.0 / max(1e-300, alpha_j)
        for z in survivors:
            ret_arms, ret_weights = mix_by_z[z]
            fam = fam_by_z[z]
            passed = False
            if fam == "hoeffding":
                u_z, _, _ = weighted_hoeffding_upper(obs_by_arm, z, ret_arms, ret_weights, alpha_j)
                passed = bool(u_z <= float(epsilon) + 1e-15)
            elif fam == "emp_bernstein":
                u_z, _ = weighted_emp_bernstein_upper(
                    obs_by_arm, z, ret_arms, ret_weights, p_means, p_vars, alpha_j
                )
                passed = bool(u_z <= float(epsilon) + 1e-15)
            else:  # linear_kl
                e_val, _ = linear_tilt_kl_evalue(obs_by_arm, z, ret_arms, ret_weights, p_means, epsilon)
                passed = bool(e_val >= inv_alpha - 1e-12)
            if not passed:
                next_survivors.append(z)
        val_test_time_s += time.perf_counter() - tt0

        if n_epochs == 1:
            surv_after_e1 = len(next_survivors)

        if not next_survivors:
            certified = True
            break

        # Update empirical stats & GP posterior with epoch j's observations (strictly AFTER testing block j!)
        for x_arm, arr in obs_by_arm.items():
            nx = len(arr)
            s_arr = float(np.sum(arr))
            emp_n[x_arm] += nx
            emp_sum[x_arm] += s_arr
            emp_sum2[x_arm] += float(np.sum(arr * arr))
            if reuse_val_for_planning:
                post.arm_counts[x_arm] += nx
                post.raw_sums[x_arm] += s_arr
                post.total_pulls += nx
        if reuse_val_for_planning:
            post.resync_exact()

        # Decide whether to switch candidate action (if a surviving outsider beats cur_action cleanly!)
        p_means_new, _, _ = _predictable_means_and_vars()
        cur_best_m = float(np.max(p_means_new[supports.supports[cur_action]]))
        best_alt_a = int(max(range(supports.k), key=lambda a: (float(np.max(p_means_new[supports.supports[a]])), -a)))
        best_alt_m = float(np.max(p_means_new[supports.supports[best_alt_a]]))

        if best_alt_a != cur_action and (best_alt_m > cur_best_m + 0.5 * float(epsilon)):
            # Switch candidate action -> MUST reset survivors to ALL outsiders of best_alt_a!
            cur_action = best_alt_a
            survivors = [int(z) for z in supports.complements[cur_action]]
            n_switches += 1
        elif protocol == "survivor_elim":
            # Same action -> exact IUT allows testing ONLY surviving outsiders next epoch!
            survivors = next_survivors
        else:
            # full_block protocol -> re-test all outsiders of cur_action
            survivors = [int(z) for z in supports.complements[cur_action]]

        if n_epochs >= 12:
            break

    total_evals = pilot_evals + val_evals
    rec_a = int(cur_action)
    tr = float(regrets[rec_a])
    return DFLCVResult(
        certified=bool(certified),
        recommended_root=rec_a,
        n_evaluations=int(total_evals) if certified else int(cap),
        pilot_evaluations=int(pilot_evals),
        val_evaluations=int(val_evals),
        n_epochs=int(n_epochs),
        n_action_switches=int(n_switches),
        kl_frac_epoch1=round(float(kl_frac_e1), 4),
        survivors_after_epoch1=int(surv_after_e1),
        true_root_regret=round(tr, 6),
        false_certificate=bool(certified and tr > float(epsilon) + 1e-12),
        pilot_time_s=round(float(pilot_time_s), 5),
        val_plan_time_s=round(float(val_plan_time_s), 5),
        val_test_time_s=round(float(val_test_time_s), 5),
        total_runtime_s=round(time.perf_counter() - t0, 5),
    )


# =============================================================================
# 6. Exact Instance-Dependent Distribution-Free Lower Bound T_DF^*(P; eps, delta)
# =============================================================================

_DF_GL_X, _DF_GL_W = np.polynomial.legendre.leggauss(16)
_DF_GL_T = 0.5 * (_DF_GL_X + 1.0)
_DF_GL_WT = 0.5 * _DF_GL_W


def binary_kl(p: float, q: float) -> float:
    """Exact binary KL divergence kl(p, q) = p log(p/q) + (1-p) log((1-p)/(1-q))."""
    pc = min(1.0 - 1e-15, max(1e-15, float(p)))
    qc = min(1.0 - 1e-15, max(1e-15, float(q)))
    if abs(pc - qc) <= 1e-15:
        return 0.0
    return float(pc * math.log(pc / qc) + (1.0 - pc) * math.log((1.0 - pc) / (1.0 - qc)))


def kl_inf_nonparam_up(pts: np.ndarray, wts: np.ndarray, mu: float, nu: float) -> float:
    """Exact Honda-Takemura (2010) nonparametric [0, 1] KL_inf^+(P, nu) = inf_{Q in P([0,1]): E_Q>=nu} KL(P||Q).

    Solved to < 1e-12 accuracy via safeguarded 1-D Newton on the strictly concave dual:
        max_{lam in [0, 1/(1-nu))} E_P[ log(1 - lam * (Y - nu)) ].
    """
    if nu <= mu + 1e-13:
        return 0.0
    if nu >= 1.0 - 1e-12:
        p1 = float(np.sum(wts[pts >= 1.0 - 1e-12]))
        return -math.log(p1) if p1 > 0.0 else math.inf
    hi = 1.0 / (1.0 - float(nu)) - 1e-12
    d = pts - float(nu)
    denom_hi = 1.0 - hi * d
    if np.all(denom_hi > 1e-14):
        gp_hi = -float(np.dot(wts, d / denom_hi))
        if gp_hi >= 0.0:
            return max(0.0, float(np.dot(wts, np.log(denom_hi))))
    lo = 0.0
    var_p = max(1e-6, float(np.dot(wts, (pts - float(mu)) ** 2)))
    lam = min(0.5 * hi, max(1e-9, (float(nu) - float(mu)) / var_p))
    for _ in range(20):
        denom = 1.0 - lam * d
        if np.any(denom <= 1e-14):
            lam = 0.5 * (lo + lam)
            continue
        r = d / denom
        gp = -float(np.dot(wts, r))
        if gp > 0.0:
            lo = lam
        else:
            hi = lam
        if abs(gp) < 1e-11 or (hi - lo) <= 1e-12 * (1.0 + hi):
            break
        gpp = -float(np.dot(wts, r * r))
        nxt = lam - gp / min(-1e-15, gpp)
        lam = nxt if (lo < nxt < hi) else 0.5 * (lo + hi)
    return max(0.0, float(np.dot(wts, np.log(np.maximum(1e-15, 1.0 - lam * d)))))


def kl_inf_nonparam_down(pts: np.ndarray, wts: np.ndarray, mu: float, nu: float) -> float:
    """Exact Honda-Takemura KL_inf^-(P, nu) = KL_inf^+(1 - P, 1 - nu)."""
    return kl_inf_nonparam_up(1.0 - pts, wts, 1.0 - float(mu), 1.0 - float(nu))


def protein_oracle_quadrature(mu: float, lam: float, hw: float) -> tuple[np.ndarray, np.ndarray]:
    """Exact 16-pt Gauss-Legendre quadrature for the 1- or 2-interval uniform mixture protein oracle on [0, 1]."""
    mu_f, lam_f, hw_f = float(mu), float(lam), float(hw)
    if hw_f <= 1e-14:
        if lam_f <= 1e-14:
            return np.array([mu_f], dtype=np.float64), np.array([1.0], dtype=np.float64)
        return (
            np.array([(1.0 - lam_f) * mu_f, (1.0 - lam_f) * mu_f + lam_f], dtype=np.float64),
            np.array([1.0 - mu_f, mu_f], dtype=np.float64),
        )
    lo0 = (1.0 - lam_f) * (mu_f - hw_f)
    hi0 = (1.0 - lam_f) * (mu_f + hw_f)
    pts0 = lo0 + (hi0 - lo0) * _DF_GL_T
    if lam_f <= 1e-14:
        return pts0, _DF_GL_WT.copy()
    pts1 = pts0 + lam_f
    return np.concatenate([pts0, pts1]), np.concatenate([(1.0 - mu_f) * _DF_GL_WT, mu_f * _DF_GL_WT])


def solve_df_characteristic_time(
    in_set: set[int],
    means: np.ndarray,
    pts_list: Sequence[np.ndarray],
    wts_list: Sequence[np.ndarray],
    epsilon: float,
    *,
    mode: Literal["nonparam", "bernoulli"] = "nonparam",
    rel_tol: float = 5e-4,
    max_iter: int = 18,
) -> tuple[float, float, float, int]:
    """Certified Kelley cutting-plane LP solver for exact characteristic time ``T_DF^*(P; S, eps)``.

    Computes ``inf_{w in Delta_M} [ min_{z notin S} inf_{t in [eps, 1]} (w_z KL_+(P_z, t) + sum_{y in S: mu_y > t-eps} w_y KL_-(P_y, t-eps)) ]^{-1}``.

    Returns ``(t_char_lb, t_char_ub, outsider_only_lb, n_iters)``, where ``t_char_lb`` is a proven
    conservative lower bound (LP relaxation on finite cuts) and ``t_char_ub`` is a proven feasible
    upper bound (attained by the LP allocation ``w`` evaluated at the exact worst-case ``t_z^*(w)``).
    """
    m = len(means)
    in_list = sorted(int(y) for y in in_set)
    out_list = [x for x in range(m) if x not in in_set]
    if not out_list or not in_list:
        return 0.0, 0.0, 0.0, 0
    mu_in_max = max(float(means[y]) for y in in_list)
    eps = float(epsilon)

    def _kup(x: int, nu: float) -> float:
        if mode == "bernoulli":
            return binary_kl(float(means[x]), nu) if nu > float(means[x]) + 1e-13 else 0.0
        return kl_inf_nonparam_up(pts_list[x], wts_list[x], float(means[x]), nu)

    def _kdn(x: int, nu: float) -> float:
        if mode == "bernoulli":
            return binary_kl(float(means[x]), nu) if nu < float(means[x]) - 1e-13 else 0.0
        return kl_inf_nonparam_down(pts_list[x], wts_list[x], float(means[x]), nu)

    # Closed-form outsider-only lower bound (treating inside optimum mu_in_max as known, t = min(1, mu_in_max + eps))
    t_top = min(1.0 - 1e-7, mu_in_max + eps)
    out_only_lb = 0.0
    if mu_in_max + eps < 1.0 - 1e-9:
        for z in out_list:
            kz = _kup(z, t_top)
            if kz > 1e-14:
                out_only_lb += 1.0 / kz

    cuts: list[np.ndarray] = []
    for z in out_list:
        t_mid = max(eps + 1e-6, min(t_top, 0.5 * (float(means[z]) + t_top)))
        for t_val in (t_top, t_mid):
            row = np.zeros(m, dtype=np.float64)
            row[z] = _kup(z, t_val)
            for y in in_list:
                if float(means[y]) > t_val - eps + 1e-13:
                    row[y] = _kdn(y, t_val - eps)
            cuts.append(row)

    r_lb = 0.0
    r_ub = math.inf
    for it in range(1, int(max_iter) + 1):
        a_ub = -np.asarray(cuts, dtype=np.float64)
        b_ub = -np.ones(len(cuts), dtype=np.float64)
        res = linprog(np.ones(m, dtype=np.float64), A_ub=a_ub, b_ub=b_ub, bounds=(0.0, None), method="highs")
        if not res.success or res.x is None:
            break
        v = np.maximum(0.0, res.x)
        t_lb = float(np.sum(v))
        if t_lb <= 1e-15:
            return 0.0, 0.0, out_only_lb, it
        w = v / t_lb
        r_ub = 1.0 / t_lb
        active_in = [y for y in in_list if w[y] > 1e-12]

        worst_val = math.inf
        new_cuts: list[np.ndarray] = []
        for z in out_list:
            lo_t = max(eps + 1e-8, float(means[z]))
            hi_t = min(1.0 - 1e-8, mu_in_max + eps)

            def _obj_t(t_v: float, z_i: int = z) -> float:
                val = float(w[z_i]) * _kup(z_i, t_v)
                for y in active_in:
                    if float(means[y]) > t_v - eps + 1e-13:
                        val += float(w[y]) * _kdn(y, t_v - eps)
                return val

            if lo_t >= hi_t:
                t_star = hi_t
                v_star = _obj_t(t_star)
            else:
                opt = minimize_scalar(_obj_t, bounds=(lo_t, hi_t), method="bounded", options={"xatol": 1e-6})
                t_star = float(opt.x)
                v_star = float(opt.fun)
            if v_star < worst_val:
                worst_val = v_star
            if v_star < r_ub * (1.0 - 0.25 * rel_tol):
                row = np.zeros(m, dtype=np.float64)
                row[z] = _kup(z, t_star)
                for y in in_list:
                    if float(means[y]) > t_star - eps + 1e-13:
                        row[y] = _kdn(y, t_star - eps)
                new_cuts.append(row)

        r_lb = max(r_lb, worst_val)
        if not new_cuts or (r_ub - r_lb) <= rel_tol * max(1e-12, r_ub):
            return 1.0 / r_ub, 1.0 / max(1e-15, r_lb), out_only_lb, it
        cuts.extend(new_cuts)

    return 1.0 / max(1e-15, r_ub), 1.0 / max(1e-15, r_lb), out_only_lb, int(max_iter)


@dataclass
class DFLowerBoundResult:
    """Certified instance-dependent distribution-free sample-complexity lower bounds on a search DAG."""

    n_eps_optimal_actions: int
    n_outsiders_best_action: int
    n_common_outsiders: int
    # Nonparametric [0, 1] Honda-Takemura bounds (exact for the actual oracle P_x!)
    t_ver_np_lb: float
    t_ver_np_ub: float
    t_pac_np_lb: float
    t_out_only_np_lb: float
    # Worst-case Bernoulli bounds (identical means, maximum [0, 1] variance)
    t_ver_bern_lb: float
    t_ver_bern_ub: float
    t_pac_bern_lb: float
    t_out_only_bern_lb: float
    solve_time_s: float


def compute_exact_df_lower_bounds(
    supports: SupportStructure,
    means: np.ndarray,
    pts_list: Sequence[np.ndarray],
    wts_list: Sequence[np.ndarray],
    regrets: Sequence[float],
    *,
    epsilon: float,
    delta: float = 0.05,
) -> DFLowerBoundResult:
    """Compute certified nonparametric [0, 1] & Bernoulli distribution-free PAC/verification lower bounds.

    Handles both unique (|A_eps| = 1) and multi-correct-answer (|A_eps| > 1) DAG instances rigorously:
      - ``t_ver_*``: ``kl(1 - delta, delta) * min_{a in A_eps} T_DF^*(P; S(a), eps)``
        (exact lower bound for unique-answer instances and for fixed-action verification).
      - ``t_pac_*``: ``max(kl(1-delta, delta) * T_DF^*(P; union_{a in A_eps} S(a), eps),
                          kl((1-delta)/|A_eps|, delta) * min_{a in A_eps} T_DF^*(P; S(a), eps))``
        (100% rigorous non-asymptotic finite-delta universal lower bound for ANY (eps, delta)-PAC algorithm,
        including randomized multi-answer algorithms).
    """
    t0 = time.perf_counter()
    eps = float(epsilon)
    d = float(delta)
    kl_full = binary_kl(1.0 - d, d)
    eps_acts = [a for a, r in enumerate(regrets) if float(r) <= eps + 1e-12]
    if not eps_acts:
        eps_acts = [int(np.argmin(regrets))]
    m_eps = len(eps_acts)
    p_mode = (1.0 - d) / float(m_eps)
    kl_mode = binary_kl(p_mode, d) if p_mode > d + 1e-12 else 0.0

    # Union support across all eps-optimal actions -> simultaneous invalidation set!
    union_in: set[int] = set()
    for a in eps_acts:
        union_in.update(int(x) for x in supports.supports[a])
    n_common_out = len(means) - len(union_in)

    def _solve_family(mode: Literal["nonparam", "bernoulli"]) -> tuple[float, float, float, float, int]:
        best_lb = math.inf
        best_ub = math.inf
        best_out_lb = 0.0
        best_n_out = 0
        for a in eps_acts:
            in_a = set(int(x) for x in supports.supports[a])
            lb_a, ub_a, olb_a, _ = solve_df_characteristic_time(
                in_a, means, pts_list, wts_list, eps, mode=mode
            )
            if lb_a < best_lb:
                best_lb, best_ub, best_out_lb = lb_a, ub_a, olb_a
                best_n_out = len(means) - len(in_a)
        ver_lb = kl_full * best_lb
        ver_ub = kl_full * best_ub
        out_lb = kl_full * best_out_lb
        if m_eps == 1:
            pac_lb = ver_lb
        else:
            all_lb, _, _, _ = solve_df_characteristic_time(
                union_in, means, pts_list, wts_list, eps, mode=mode
            )
            pac_lb = max(kl_full * all_lb, kl_mode * best_lb)
        return ver_lb, ver_ub, pac_lb, out_lb, best_n_out

    v_np_lo, v_np_hi, pac_np, out_np, n_out_best = _solve_family("nonparam")
    v_b_lo, v_b_hi, pac_b, out_b, _ = _solve_family("bernoulli")

    return DFLowerBoundResult(
        n_eps_optimal_actions=int(m_eps),
        n_outsiders_best_action=int(n_out_best),
        n_common_outsiders=int(n_common_out),
        t_ver_np_lb=round(v_np_lo, 2),
        t_ver_np_ub=round(v_np_hi, 2),
        t_pac_np_lb=round(pac_np, 2),
        t_out_only_np_lb=round(out_np, 2),
        t_ver_bern_lb=round(v_b_lo, 2),
        t_ver_bern_ub=round(v_b_hi, 2),
        t_pac_bern_lb=round(pac_b, 2),
        t_out_only_bern_lb=round(out_b, 2),
        solve_time_s=round(time.perf_counter() - t0, 4),
    )


__all__ = [
    "DFLCVResult",
    "DFLowerBoundResult",
    "ProtocolMode",
    "TestFamily",
    "binary_kl",
    "compute_exact_df_lower_bounds",
    "dual_bernoulli_psi_upper",
    "kl_inf_nonparam_down",
    "kl_inf_nonparam_up",
    "linear_tilt_kl_evalue",
    "plan_validation_block",
    "protein_oracle_quadrature",
    "run_df_lcv_campaign",
    "solve_df_characteristic_time",
    "weighted_emp_bernstein_upper",
    "weighted_hoeffding_upper",
]
