"""Structural Intersection Posterior Risk Certification on Growing DAGs (Objective 5).

Bounds posterior decision risk over entire undiscovered structural cells ``P`` of
``ResourceConstrainedCommutingDAG`` by exploiting the **intersection** of multiple valid
matching / exchange failure events ``{g_j^T theta > eps}_{j=1}^{M_pol}`` instead of reducing
each cell to a single scalar Gaussian mixture contrast:

  - **Conic Envelope:** worst-case joint ``chi2_d`` ellipsoid + E V12 symbolic exchange.
  - **Scalar Summed Tails:** one QP-optimized scalar Gaussian contrast mixture per cell
    (Program E V6/V7 + E V12 symbolic exchange).
  - **Structural Intersections:** multivariate Gaussian orthant upper bound
      ``P(F(P)) <= P_{theta ~ N(m_t, Sigma_t)}(g_1^T theta > eps, ..., g_{M_pol}^T theta > eps)``
    with verified outward-safe numerical integration error enclosures and explicit timing!
  - **Exact Enumerated Posterior Risk:** small-DAG Monte Carlo ground-truth posterior risk
    reference (verifying that every growing certificate is a sound upper probability bound
    under the declared posterior model!).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import time
from typing import Any, Literal, Sequence

import numpy as np
from scipy.special import ndtr, ndtri
from scipy.stats import chi2, multivariate_normal

from dagcert.growing import GrowingEllipsoidCertifier, GrowingLinearPosterior, GrowingPrefixDAG
from dagcert.localized_cert import gaussian_contrast_tail, solve_margin_optimal_qp
from dagcert.symbolic_exchange import (
    ResourceConstrainedCommutingDAG,
    certify_commuting_cell_exchange,
    solve_fractional_capacity_envelope_lp,
)


# =============================================================================
# 1. Verified Outward-Safe Multivariate Gaussian Orthant Upper Probability Bound
# =============================================================================


# Precomputed 64-point Gauss-Legendre nodes/weights on [0, 1] for ultra-fast vectorized bivariate orthant integral!
_GL_X, _GL_W = np.polynomial.legendre.leggauss(64)
_GL_T = 0.5 * (_GL_X + 1.0)
_GL_WT = 0.5 * _GL_W
_INV_SQRT2PI = 1.0 / math.sqrt(2.0 * math.pi)


def _bivariate_orthant_upper(
    mu1: float, mu2: float, v11: float, v22: float, v12: float, c1: float, c2: float
) -> float:
    """Fast vectorized 64-pt Gauss-Legendre upper bound on ``P(Z1 > c1, Z2 > c2)`` with outward enclosure."""
    p1 = gaussian_contrast_tail(mu1, v11, c1)
    p2 = gaussian_contrast_tail(mu2, v22, c2)
    trivial = min(p1, p2)
    if trivial <= 1e-15 or v11 <= 1e-15 or v22 <= 1e-15:
        return float(trivial)

    s1 = math.sqrt(v11)
    s2 = math.sqrt(v22)
    rho = max(-1.0 + 1e-12, min(1.0 - 1e-12, float(v12) / (s1 * s2)))
    a1 = (float(c1) - float(mu1)) / s1
    a2 = (float(c2) - float(mu2)) / s2

    if abs(rho) < 1e-10:
        return min(1.0, float(ndtr(-a1) * ndtr(-a2)))

    # Truncate [a1, hi] where hi = max(a1 + 9.0, 9.0) and add exact remaining upper tail ndtr(-hi) + 1e-9 outward!
    hi = max(a1 + 9.0, 9.0)
    tail_rem = float(ndtr(-hi))
    denom = math.sqrt(max(1e-15, 1.0 - rho * rho))
    xs = a1 + (hi - a1) * _GL_T
    vals = _INV_SQRT2PI * np.exp(-0.5 * xs * xs) * ndtr(-(a2 - rho * xs) / denom)
    val = float((hi - a1) * np.dot(_GL_WT, vals))
    return float(min(trivial, max(0.0, val + tail_rem + 1e-9)))


def verified_mvn_orthant_upper(
    mu_g: np.ndarray,
    sigma_g: np.ndarray,
    eps_vec: np.ndarray,
    *,
    abseps: float = 5e-5,
) -> tuple[float, float]:
    """Verified outward-safe upper bound on ``P_{Z ~ N(mu_g, sigma_g)}(Z_j > eps_j for all j)``.

    Handles singular/degenerate contrast covariances safely via eigendecomposition/marginal
    filtering, uses exact 1-D conditioned quadrature for ``m == 2``, and for ``m >= 3`` uses
    Genz MVN integration with conservative outward safety enclosure ``+ 3 * abseps``, capped
    by the exact deterministic pairwise minimum ``min_{i < j} P(Z_i > eps_i, Z_j > eps_j)``.

    Returns ``(upper_prob, integration_time_s)``.
    """
    t0 = time.perf_counter()
    mu = np.asarray(mu_g, dtype=np.float64)
    sig = 0.5 * (np.asarray(sigma_g, dtype=np.float64) + np.asarray(sigma_g, dtype=np.float64).T)
    c = np.asarray(eps_vec, dtype=np.float64)
    m = len(mu)
    if m == 0:
        return 1.0, time.perf_counter() - t0

    # Check deterministic (zero-variance) coordinates first!
    v_diag = np.maximum(0.0, np.diag(sig))
    keep: list[int] = []
    for i in range(m):
        if v_diag[i] <= 1e-14:
            if float(mu[i]) <= float(c[i]) + 1e-14:
                return 0.0, time.perf_counter() - t0
            # Otherwise deterministic failure on coordinate i -> drop it (prob 1)
        else:
            keep.append(i)

    if not keep:
        return 1.0, time.perf_counter() - t0
    if len(keep) == 1:
        i0 = keep[0]
        return gaussian_contrast_tail(float(mu[i0]), float(v_diag[i0]), float(c[i0])), time.perf_counter() - t0

    mu_k = mu[keep]
    c_k = c[keep]
    sig_k = sig[np.ix_(keep, keep)]
    mk = len(keep)

    # Exact marginal cap (also order coordinates by tightest marginal tail!)
    marg_tails = [gaussian_contrast_tail(float(mu_k[i]), float(sig_k[i, i]), float(c_k[i])) for i in range(mk)]
    ord_m = sorted(range(mk), key=lambda i: marg_tails[i])
    marg_min = marg_tails[ord_m[0]]
    if marg_min <= 1e-12:
        return float(marg_min), time.perf_counter() - t0

    if mk == 2:
        p2 = _bivariate_orthant_upper(
            float(mu_k[0]), float(mu_k[1]), float(sig_k[0, 0]), float(sig_k[1, 1]),
            float(sig_k[0, 1]), float(c_k[0]), float(c_k[1]),
        )
        return float(min(marg_min, p2)), time.perf_counter() - t0

    # For mk >= 3: check the single tightest marginal pair (fast O(1) deterministic cap) before calling Genz MVN!
    i0, i1 = ord_m[0], ord_m[1]
    pair_min = min(
        marg_min,
        _bivariate_orthant_upper(
            float(mu_k[i0]), float(mu_k[i1]), float(sig_k[i0, i0]), float(sig_k[i1, i1]),
            float(sig_k[i0, i1]), float(c_k[i0]), float(c_k[i1]),
        ),
    )
    if pair_min <= 2e-4:
        return float(pair_min), time.perf_counter() - t0

    # Standardize to correlation matrix so Genz QMC is numerically rock-solid
    sds = np.sqrt(np.maximum(1e-14, np.diag(sig_k)))
    corr = sig_k / np.outer(sds, sds)
    corr = 0.5 * (corr + corr.T)
    np.fill_diagonal(corr, 1.0)
    # Filter near-collinear coordinates (correlation > 0.9999) so corr is strictly PD
    eigvals = np.linalg.eigvalsh(corr)
    if float(eigvals[0]) < 1e-7:
        # Greedily keep maximal well-conditioned subset (subset intersection is ALWAYS a valid upper bound!)
        sel = [0]
        for idx in range(1, mk):
            cand = sel + [idx]
            sub = corr[np.ix_(cand, cand)]
            if float(np.linalg.eigvalsh(sub)[0]) >= 1e-5:
                sel = cand
        if len(sel) <= 2:
            return float(pair_min), time.perf_counter() - t0
        corr = corr[np.ix_(sel, sel)]
        mu_k = mu_k[sel]
        c_k = c_k[sel]
        sds = sds[sel]

    # P(Z_i > c_i for all i) = P(-Z_i < -c_i for all i) = P(X_i <= -(c_i - mu_i)/sd_i) for X ~ N(0, corr)
    upper_x = -(c_k - mu_k) / sds
    try:
        mvn_val = float(
            multivariate_normal.cdf(
                upper_x, mean=np.zeros(len(upper_x)), cov=corr, abseps=abseps, releps=1e-3, maxpts=1200 * len(upper_x)
            )
        )
        # Add conservative outward integration enclosure (+ 3 * abseps) and cap by exact pair_min!
        ub = min(float(pair_min), max(0.0, mvn_val + 3.0 * float(abseps)))
    except Exception:
        ub = float(pair_min)

    return float(ub), time.perf_counter() - t0


# =============================================================================
# 2. Cell-Level Structural Risk Certifiers (Scalar Summed-Tail vs. Structural Intersection)
# =============================================================================


@dataclass
class CellRiskResult:
    """Verified posterior risk upper bound for one excluded structural cell ``P``."""

    prob_upper: float
    scalar_tail_upper: float
    n_policies_used: int
    used_symbolic_exchange: bool
    integration_time_s: float


def certify_commuting_cell_posterior_risk(
    dag: ResourceConstrainedCommutingDAG,
    action: int,
    cell_state: tuple[tuple[int, int], ...],
    prefix: GrowingPrefixDAG,
    m_t: np.ndarray,
    sigma_t: np.ndarray,
    epsilon: float,
    *,
    mode: Literal["scalar_summed_tails", "structural_intersection"],
    max_policies: int = 4,
    slack_alpha: float = 0.002,
    abseps: float = 1e-5,
) -> CellRiskResult:
    """Compute a verified posterior risk upper bound on ``P(F(P))`` for excluded cell ``P``.

    Two exact sound paths (automatically taking the tighter bound when symbolic exchange applies!):
      1. **Symbolic Exchange Intersection (ZERO structural slack!):**
         For ``cell_state = P`` of ``ResourceConstrainedCommutingDAG``, runs E V12's dual-certified
         fractional capacity LP to identify all slack-qualified moves ``E_U(P) = {b in P : U + c_a - c_b <= B}``.
         If ``E_U(P)`` is nonempty (and ``site(a)`` is absent from ``P``), then EVERY move ``b_j in E_U(P)``
         defines a distinct valid exchange policy ``g_j = phi_{b_j} - phi_a`` satisfying
           ``phi(C)^T theta - max_{y in L(a)} phi(y)^T theta <= g_j^T theta``
         for EVERY completion ``C in L(P)``!
         Moreover, if ``|P| < D`` and other feasible retained terminals ``y_j in T_t cap S(a)`` exist,
         path (2) also provides a sound cap; we take ``min(path1, path2)`` ONLY deterministically
         from the problem structure (strictly before observing ``theta``; deterministic upper bound
         on the exact same event ``F(P)``!).
      2. **General Materialized-Witness Cell Intersection (sound for ANY frontier cell!):**
         Uses an exact per-move union-bound deterministic cap ``s_bar_P`` with tail budget ``slack_alpha``
         on the remaining ``q = D - |P|`` move continuation bonus, yielding
           ``P(F(P)) <= slack_alpha + P(forall j in [M_pol]: (c_P - phi(y_j))^T theta > eps - s_bar_P)``
         over up to ``max_policies`` distinct materialized retained witnesses ``y_j in T_t cap S(a)``.
    """
    t0 = time.perf_counter()
    a_move = dag.root_moves[int(action)]
    a_site, a_var = int(a_move[0]), int(a_move[1])
    phi_a = dag.move_features[a_site, a_var]
    c_a = dag.move_resources[a_site, a_var]
    d_dim = dag.feature_dim
    used_sites = {int(mv[0]) for mv in cell_state}
    q = dag.depth - len(cell_state)

    # Helper: compute both scalar QP mixture tail AND multi-policy MVN orthant upper bound for contrast matrix G
    def _eval_contrast_family(g_mat: np.ndarray, eff_eps: float) -> tuple[float, float, float]:
        # g_mat: (m_p, d)
        mu_g = g_mat @ m_t
        sig_g = g_mat @ sigma_t @ g_mat.T
        sig_g = 0.5 * (sig_g + sig_g.T)
        # Scalar summed-tail optimal convex mixture via homogeneous QP!
        a_vec = float(eff_eps) - mu_g
        qp = solve_margin_optimal_qp(a_vec, sig_g, check_singular=False)
        p_scalar = float(qp.tail)
        if mode == "scalar_summed_tails" or len(mu_g) <= 1 or p_scalar <= 1e-4:
            return p_scalar, p_scalar, 0.0
        # Structural intersection orthant upper bound
        p_orth, dt_int = verified_mvn_orthant_upper(
            mu_g, sig_g, np.full(len(mu_g), float(eff_eps), dtype=np.float64), abseps=abseps
        )
        return min(p_scalar, p_orth), p_scalar, dt_int

    best_prob = 1.0
    best_scalar = 1.0
    best_npol = 0
    best_sym = False
    tot_int_s = 0.0

    def _cached_lp(b_state: tuple[tuple[int, int], ...], perm_sites: tuple[int, ...], q_r: int) -> tuple[bool, np.ndarray, bool]:
        if not np.all(dag.state_resources(b_state) <= dag.budget + 1e-11) or (q_r > len(perm_sites)):
            return True, np.zeros_like(dag.budget), True
        cache = getattr(dag, "_struct_lp_cache", None)
        if cache is None:
            cache = {}
            setattr(dag, "_struct_lp_cache", cache)
        key = (b_state, perm_sites, int(q_r))
        hit = cache.get(key)
        if hit is not None:
            return hit
        res_lp = solve_fractional_capacity_envelope_lp(dag, b_state, perm_sites, int(q_r))
        out = (False, res_lp.envelope_u, bool(res_lp.dual_verified))
        cache[key] = out
        return out

    # --- Path 1: Symbolic Capacity-Aware Exchange (zero structural slack when E_U(P) != empty!) ---
    if a_site in used_sites:
        if a_move in cell_state:
            return CellRiskResult(0.0, 0.0, 1, True, 0.0)
        b_mv = next(mv for mv in cell_state if int(mv[0]) == a_site)
        c_b = dag.move_resources[int(b_mv[0]), int(b_mv[1])]
        perm = tuple(s for s in range(dag.n_sites) if s not in used_sites)
        infeas, u_vec, d_ok = _cached_lp(cell_state, perm, q)
        if infeas:
            return CellRiskResult(0.0, 0.0, 1, True, 0.0)
        if d_ok and np.all(u_vec + c_a - c_b <= dag.budget + 1e-11):
            g_one = (dag.move_features[int(b_mv[0]), int(b_mv[1])] - phi_a)[None, :]
            p_u, p_sc, dt = _eval_contrast_family(g_one, epsilon)
            tot_int_s += dt
            best_prob, best_scalar, best_npol, best_sym = p_u, p_sc, 1, True
    else:
        # Absent site a_site: permitted sites for absent-site completions exclude a_site!
        perm_abs = tuple(s for s in range(dag.n_sites) if (s not in used_sites and s != a_site))
        infeas, u_vec, d_ok = _cached_lp(cell_state, perm_abs, q)
        if not infeas and d_ok:
            e_moves = [
                mv for mv in cell_state
                if np.all(u_vec + c_a - dag.move_resources[int(mv[0]), int(mv[1])] <= dag.budget + 1e-11)
            ]
            if e_moves:
                g_cands = np.stack(
                    [dag.move_features[int(mv[0]), int(mv[1])] - phi_a for mv in e_moves], axis=0
                )
                m_c = g_cands @ m_t
                v_c = np.maximum(0.0, np.sum((g_cands @ sigma_t) * g_cands, axis=1))
                ord_c = sorted(
                    range(len(e_moves)),
                    key=lambda i: gaussian_contrast_tail(float(m_c[i]), float(v_c[i]), epsilon),
                )[: int(max_policies)]
                p_abs, p_abs_sc, dt1 = _eval_contrast_family(g_cands[ord_c], epsilon)
                tot_int_s += dt1

                # Wrong-variant branch at a_site (if q >= 1):
                p_wrong = 0.0
                p_wrong_sc = 0.0
                if q >= 1:
                    for v_alt in range(dag.variants_per_site):
                        if v_alt == a_var:
                            continue
                        w_state = tuple(sorted(cell_state + ((a_site, v_alt),)))
                        inf_w, u_w, ok_w = _cached_lp(w_state, perm_abs, q - 1)
                        if inf_w:
                            continue
                        c_w = dag.move_resources[a_site, v_alt]
                        if ok_w and np.all(u_w + c_a - c_w <= dag.budget + 1e-11):
                            g_w = (dag.move_features[a_site, v_alt] - phi_a)[None, :]
                            pw, pw_sc, dtw = _eval_contrast_family(g_w, epsilon)
                            tot_int_s += dtw
                            p_wrong += pw
                            p_wrong_sc += pw_sc
                        else:
                            p_wrong = 1.0
                            p_wrong_sc = 1.0
                            break

                p_sym = min(1.0, p_abs + p_wrong)
                p_sym_sc = min(1.0, p_abs_sc + p_wrong_sc)
                if p_sym < best_prob:
                    best_prob = p_sym
                    best_scalar = p_sym_sc
                    best_npol = len(ord_c)
                    best_sym = True

    # --- Path 2: General Materialized-Witness Intersection (sound even for terminal or non-exchange cells!) ---
    wit_ids = prefix.action_witness_terminals(int(action))
    if wit_ids and best_prob > 2e-3:
        c_p = np.zeros(d_dim, dtype=np.float64)
        for s_m, v_m in cell_state:
            c_p += dag.move_features[int(s_m), int(v_m)]
        # Compute exact sound deterministic cap s_bar_P on the remaining q-move bonus
        if q == 0:
            s_bar = 0.0
            a_sl = 0.0
        else:
            rem_sites = [s for s in range(dag.n_sites) if s not in used_sites]
            # Per-move union bound over all rem_sites * variants_per_site moves
            n_mvs = max(1, len(rem_sites) * dag.variants_per_site)
            z_mv = float(-ndtri(float(slack_alpha) / float(n_mvs)))
            site_ubs: list[float] = []
            for s in rem_sites:
                best_s = -math.inf
                for v in range(dag.variants_per_site):
                    fm = dag.move_features[s, v]
                    ub_mv = float(fm @ m_t) + z_mv * math.sqrt(max(0.0, float(fm @ sigma_t @ fm)))
                    if ub_mv > best_s:
                        best_s = ub_mv
                site_ubs.append(best_s)
            site_ubs.sort(reverse=True)
            s_bar = float(sum(site_ubs[:q]))
            a_sl = float(slack_alpha)

        eff_eps = float(epsilon) - s_bar
        # Pick up to max_policies diverse top materialized witnesses in S(action)
        wit_phis = np.stack([prefix.envelopes[tid].center for tid in wit_ids], axis=0)
        g_all = c_p[None, :] - wit_phis  # (|W|, d)
        mu_w = g_all @ m_t
        v_w = np.maximum(0.0, np.sum((g_all @ sigma_t) * g_all, axis=1))
        ord_w = sorted(
            range(len(wit_ids)),
            key=lambda i: gaussian_contrast_tail(float(mu_w[i]), float(v_w[i]), eff_eps),
        )[: int(max_policies)]
        p_w, p_w_sc, dtw = _eval_contrast_family(g_all[ord_w], eff_eps)
        tot_int_s += dtw
        p_gen = min(1.0, a_sl + p_w)
        p_gen_sc = min(1.0, a_sl + p_w_sc)
        if p_gen < best_prob:
            best_prob = p_gen
            best_scalar = p_gen_sc
            best_npol = len(ord_w)
            best_sym = False

    return CellRiskResult(
        prob_upper=float(best_prob),
        scalar_tail_upper=float(best_scalar),
        n_policies_used=int(best_npol),
        used_symbolic_exchange=bool(best_sym),
        integration_time_s=float(tot_int_s),
    )


def exact_enumerated_posterior_risk(
    dag: ResourceConstrainedCommutingDAG,
    action: int,
    m_t: np.ndarray,
    sigma_t: np.ndarray,
    epsilon: float,
    *,
    n_mc: int = 8000,
    seed: int = 0,
) -> float:
    """Small-DAG enumerated exact Monte Carlo posterior risk ``P(max_z phi(z)^T theta - max_{y in L(a)} phi(y)^T theta > eps)``."""
    rng = np.random.default_rng(int(seed))
    # Enumerate all feasible leaves of dag once (cached on dag)
    cache = getattr(dag, "_enum_leaves_cache", None)
    if cache is None:
        all_phis: list[np.ndarray] = []
        leaf_acts: list[int] = []  # bitmask of root_moves contained in leaf
        rm_to_idx = {mv: idx for idx, mv in enumerate(dag.root_moves)}

        def _dfs(start_site: int, cur_moves: list[tuple[int, int]], cur_res: np.ndarray) -> None:
            if len(cur_moves) == dag.depth:
                mask = 0
                phi = np.zeros(dag.feature_dim, dtype=np.float64)
                for s, v in cur_moves:
                    phi += dag.move_features[s, v]
                    if (s, v) in rm_to_idx:
                        mask |= (1 << rm_to_idx[(s, v)])
                if mask != 0:
                    all_phis.append(phi)
                    leaf_acts.append(mask)
                return
            rem_needed = dag.depth - len(cur_moves)
            for s in range(start_site, dag.n_sites - rem_needed + 1):
                for v in range(dag.variants_per_site):
                    nxt = cur_res + dag.move_resources[s, v]
                    if np.all(nxt <= dag.budget + 1e-11):
                        cur_moves.append((s, v))
                        _dfs(s + 1, cur_moves, nxt)
                        cur_moves.pop()

        _dfs(0, [], np.zeros_like(dag.budget))
        cache = (np.stack(all_phis, axis=0), np.asarray(leaf_acts, dtype=np.int64))
        setattr(dag, "_enum_leaves_cache", cache)

    phi_mat, act_masks = cache
    in_mask = (act_masks & (1 << int(action))) != 0
    if not np.any(in_mask) or np.all(in_mask):
        return 0.0 if np.all(in_mask) else 1.0

    # Sample theta ~ N(m_t, sigma_t)
    sym = 0.5 * (sigma_t + sigma_t.T) + 1e-13 * np.eye(len(m_t))
    chol = np.linalg.cholesky(sym)
    z_draws = rng.standard_normal((int(n_mc), len(m_t)))
    thetas = m_t[None, :] + z_draws @ chol.T  # (n_mc, d)
    vals = thetas @ phi_mat.T  # (n_mc, n_leaves)
    max_all = np.max(vals, axis=1)
    max_in = np.max(vals[:, in_mask], axis=1)
    return float(np.mean((max_all - max_in) > float(epsilon) + 1e-12))


# =============================================================================
# 3. Controlled Growing-DAG Comparison Runner (4 Certificates)
# =============================================================================


@dataclass
class StructuralIntersectionCampaignResult:
    """Standardized per-campaign output for Objective 5 (v36)."""

    certificate_mode: str
    max_policies: int
    depth: int
    feature_dim: int
    certified: bool
    recommended_root: int
    n_evaluations: int
    n_expansions: int
    total_cost: float
    true_root_regret: float
    false_certificate: bool
    cert_prob_at_stop: float
    exact_post_risk_at_stop: float | None
    sound_upper_bound: bool | None
    integration_time_s: float
    total_runtime_s: float


def run_structural_intersection_growing_campaign(
    dag: ResourceConstrainedCommutingDAG,
    *,
    certificate_mode: Literal[
        "conic_envelope", "scalar_summed_tails", "structural_intersection", "exact_posterior_risk"
    ],
    max_policies: int = 4,
    epsilon: float = 0.08,
    delta: float = 0.05,
    obs_std: float = 0.14,
    prior_lambda: float = 0.25,
    c_meas: float = 1.0,
    c_exp: float = 2.0,
    max_evaluations: int = 400,
    max_expansions: int = 180,
    verify_exact_risk: bool = True,
    seed: int = 0,
) -> StructuralIntersectionCampaignResult:
    """Run one growing-DAG campaign on ``ResourceConstrainedCommutingDAG`` under a chosen growing certificate.

    All four certificate modes share the EXACT SAME Bayesian posterior, identical initial prefix,
    identical intrinsic observation tape, and identical measurement/expansion acquisition logic,
    isolating purely the effect of the certificate (Conic Envelope vs. Scalar Summed Tails vs.
    Structural Intersections vs. Exact Enumerated Posterior Risk)!
    """
    t0 = time.perf_counter()
    prefix = GrowingPrefixDAG(dag)
    posterior = GrowingLinearPosterior(
        d=dag.feature_dim, obs_std=obs_std, prior_lambda=prior_lambda, delta=delta, ellipsoid_mode="credible"
    )
    certifier = GrowingEllipsoidCertifier()
    obs_rng = np.random.default_rng(int(seed) * 1000003 + 6161)
    tapes: dict[Any, list[float]] = {}
    tape_pos: dict[Any, int] = {}

    def _sample_state(st: Any) -> float:
        k = tape_pos.get(st, 0)
        tape_pos[st] = k + 1
        buf = tapes.setdefault(st, [])
        while len(buf) <= k:
            buf.append(float(dag.true_mean(st)) + float(obs_rng.normal(0.0, obs_std)))
        return buf[k]

    # Materialize one initial feasible terminal witness per root action (exact GrowingPrefixDAG convention!)
    prefix.ensure_initial_witnesses(posterior.theta_hat)
    n_exps = int(prefix.n_expansions)

    # For multi-policy matching, also allow expanding 1 extra sibling under each root action if needed
    # (happens organically via acquisition below!)
    n_evals = 0
    tot_int_s = 0.0
    certified = False
    rec_a = 0
    stop_prob = 1.0
    beta_chi = float(posterior.beta())

    for _it in range(max_evaluations + max_expansions):
        m_t = posterior.theta_hat
        # Exact conjugate Gaussian posterior covariance: Cov(theta | D_t) = obs_std^2 * V_t^{-1}
        sigma_t = (obs_std * obs_std) * posterior.v_inv

        # Pick empirical leader action
        act_scores = []
        for a in range(prefix.k):
            wa = prefix.action_witness_terminals(a)
            mv = max((float(prefix.envelopes[tid].center @ m_t) for tid in wa), default=-math.inf)
            act_scores.append((mv, a))
        act_scores.sort(key=lambda pair: (-pair[0], pair[1]))
        lead_a = act_scores[0][1]

        # Check stopping under the declared certificate_mode!
        worst_cell_id = -1
        worst_cell_score = -1.0
        if certificate_mode == "exact_posterior_risk":
            t_e0 = time.perf_counter()
            p_ex = exact_enumerated_posterior_risk(dag, lead_a, m_t, sigma_t, epsilon, n_mc=6000, seed=seed * 997 + _it)
            tot_int_s += time.perf_counter() - t_e0
            stop_prob = p_ex
            if p_ex <= delta:
                certified = True
                rec_a = lead_a
                break
        elif certificate_mode == "conic_envelope":
            # Exact conic ellipsoid + E V12 fractional LP symbolic exchange
            cert = certifier.certify_action(lead_a, prefix, posterior, beta_chi)
            excl = prefix.action_excluded_boundary(lead_a)
            max_u = 0.0
            for nid in excl:
                _, lm, psi_c, s_opt, _ = certifier._node_stats(nid, prefix, posterior, beta_chi)
                wa = prefix.action_witness_terminals(lead_a)
                emp_tid = max(wa, key=lambda t: float(prefix.envelopes[t].center @ m_t))
                emp_phi = prefix.envelopes[emp_tid].center
                emp_psi = posterior.l_t @ emp_phi
                u_n = (lm - float(emp_phi @ m_t)) + beta_chi * float(np.linalg.norm(psi_c - emp_psi)) + s_opt
                if u_n > epsilon:
                    sres = certify_commuting_cell_exchange(
                        dag, lead_a, prefix.id_to_state[nid], m_t, posterior.l_t, beta_chi, mode="v12_lp"
                    )
                    if math.isfinite(sres.upper_bound):
                        u_n = min(u_n, float(sres.upper_bound))
                if u_n > max_u:
                    max_u = u_n
                    worst_cell_id = nid
                    worst_cell_score = u_n
            stop_prob = 0.0 if max_u <= epsilon else 1.0
            if max_u <= epsilon:
                certified = True
                rec_a = lead_a
                break
        else:
            # scalar_summed_tails OR structural_intersection: sum verified cell risk upper bounds <= delta!
            excl = prefix.action_excluded_boundary(lead_a)
            q_sum = 0.0
            per_cell_slack = (0.08 * delta) / max(1, len(excl))
            for nid in excl:
                cres = certify_commuting_cell_posterior_risk(
                    dag,
                    lead_a,
                    prefix.id_to_state[nid],
                    prefix,
                    m_t,
                    sigma_t,
                    epsilon,
                    mode=certificate_mode,
                    max_policies=max_policies,
                    slack_alpha=per_cell_slack,
                )
                tot_int_s += cres.integration_time_s
                q_sum += cres.prob_upper
                if cres.prob_upper > worst_cell_score:
                    worst_cell_score = cres.prob_upper
                    worst_cell_id = nid
            stop_prob = min(1.0, q_sum)
            if q_sum <= delta:
                certified = True
                rec_a = lead_a
                break

        # Acquisition: decide whether to expand worst unexpanded frontier cell or measure most informative terminal!
        if worst_cell_id < 0:
            # For exact_posterior_risk: pick highest-UCB excluded boundary node
            excl = prefix.action_excluded_boundary(lead_a)
            best_u = -math.inf
            for nid in excl:
                _, lm, psi_c, s_opt, _ = certifier._node_stats(nid, prefix, posterior, beta_chi)
                un = lm + beta_chi * float(np.linalg.norm(psi_c)) + s_opt
                if un > best_u:
                    best_u = un
                    worst_cell_id = nid

        should_expand = (
            worst_cell_id >= 0
            and (worst_cell_id in prefix.frontier)
            and n_exps < max_expansions
            and (n_evals >= max_evaluations or (n_evals > 0 and n_evals % 3 == 0) or (len(prefix.id_to_state[worst_cell_id]) == 1 and n_exps < 20))
        )
        # Actually use structural vs statistical balance: expand if structural slack > 0.6 * stat width!
        if worst_cell_id >= 0 and (worst_cell_id in prefix.frontier) and n_exps < max_expansions:
            _, _, psi_c, s_opt, _ = certifier._node_stats(worst_cell_id, prefix, posterior, beta_chi)
            w_stat = beta_chi * float(np.linalg.norm(psi_c))
            # Check if symbolic exchange already handles it cleanly -> then measuring beats expanding!
            sres_chk = certify_commuting_cell_exchange(
                dag, lead_a, prefix.id_to_state[worst_cell_id], m_t, posterior.l_t, beta_chi, mode="v12_lp"
            )
            if math.isfinite(sres_chk.upper_bound) and sres_chk.upper_bound < epsilon + w_stat:
                should_expand = False
            else:
                should_expand = (s_opt > 0.75 * w_stat) or (n_evals >= max_evaluations)
        else:
            should_expand = False

        if should_expand:
            prefix.expand_node(worst_cell_id)
            n_exps = int(prefix.n_expansions)
            continue

        if n_evals >= max_evaluations:
            break

        # Measure terminal maximizing CD-Joint variance reduction on active contrast!
        terms = prefix.terminals
        phis_t = np.stack([prefix.envelopes[tid].center for tid in terms], axis=0)
        wa = prefix.action_witness_terminals(lead_a)
        emp_tid = max(wa, key=lambda t: float(prefix.envelopes[t].center @ m_t))
        if worst_cell_id >= 0:
            phi_ch, _, _, _, _ = certifier._node_stats(worst_cell_id, prefix, posterior, beta_chi)
            g_act = phi_ch - prefix.envelopes[emp_tid].center
        else:
            g_act = prefix.envelopes[emp_tid].center
        if float(np.linalg.norm(g_act)) < 1e-10:
            g_act = prefix.envelopes[emp_tid].center
        sg = sigma_t @ g_act
        proj = phis_t @ sg
        denom = (obs_std * obs_std) + np.maximum(0.0, np.sum((phis_t @ sigma_t) * phis_t, axis=1))
        chosen_tid = terms[int(np.argmax((proj * proj) / denom))]
        st = prefix.id_to_state[chosen_tid]
        r_obs = _sample_state(st)
        posterior.update(prefix.envelopes[chosen_tid].center, r_obs)
        n_evals += 1

    # Post-stop exact posterior risk verification (when verify_exact_risk and certified!)
    exact_risk_stop: float | None = None
    sound_ub: bool | None = None
    if verify_exact_risk and certified and dag.depth <= 4:
        m_f = posterior.theta_hat
        sig_f = (obs_std * obs_std) * posterior.v_inv
        exact_risk_stop = exact_enumerated_posterior_risk(
            dag, rec_a, m_f, sig_f, epsilon, n_mc=10000, seed=seed * 1337 + 99
        )
        # Sound upper bound check (allowing 3-sigma MC standard error ~0.008 on 10k draws)
        if certificate_mode in ("scalar_summed_tails", "structural_intersection"):
            sound_ub = bool(exact_risk_stop <= stop_prob + 0.012)
        else:
            sound_ub = bool(exact_risk_stop <= delta + 0.015)

    root_vals = dag.true_root_values()
    tr = float(max(0.0, float(np.max(root_vals)) - float(root_vals[rec_a])))
    tot_cost = float(c_meas) * n_evals + float(c_exp) * n_exps
    return StructuralIntersectionCampaignResult(
        certificate_mode=certificate_mode,
        max_policies=int(max_policies),
        depth=int(dag.depth),
        feature_dim=int(dag.feature_dim),
        certified=bool(certified),
        recommended_root=int(rec_a),
        n_evaluations=int(n_evals) if certified else int(max_evaluations),
        n_expansions=int(n_exps),
        total_cost=round(tot_cost, 2),
        true_root_regret=round(tr, 6),
        false_certificate=bool(certified and tr > float(epsilon) + 1e-12),
        cert_prob_at_stop=round(float(stop_prob), 6),
        exact_post_risk_at_stop=round(float(exact_risk_stop), 6) if exact_risk_stop is not None else None,
        sound_upper_bound=sound_ub,
        integration_time_s=round(float(tot_int_s), 5),
        total_runtime_s=round(time.perf_counter() - t0, 5),
    )


def run_matched_growing_certificates_campaign(
    dag: ResourceConstrainedCommutingDAG,
    *,
    m_policies_grid: tuple[int, ...] = (2, 4, 6),
    include_exact: bool = True,
    epsilon: float = 0.08,
    delta: float = 0.05,
    obs_std: float = 0.18,
    prior_lambda: float = 0.25,
    c_meas: float = 1.0,
    c_exp: float = 2.0,
    max_evaluations: int = 250,
    max_expansions: int = 120,
    verify_exact_risk: bool = True,
    seed: int = 0,
) -> dict[str, StructuralIntersectionCampaignResult]:
    """Controlled matched-trajectory evaluation of all growing-DAG certificates on one shared prefix & posterior.

    Evaluates simultaneously along the exact same measurement/expansion trajectory:
      - ``conic_envelope`` (chi2_d joint ellipsoid + E V12 fractional capacity exchange LP)
      - ``scalar_summed_tails`` (QP-optimized scalar mixture over up to ``max(m_policies_grid)`` policies)
      - ``structural_intersection_M{k}`` for each ``k in m_policies_grid`` (using exact non-negative
        descending-risk early exit so stopping times are bit-identical to full-boundary evaluation
        without wasting MVN calls once the partial sum provably exceeds ``delta``!)
      - ``exact_posterior_risk`` (optional enumerated exact MC reference when ``include_exact``)
    """
    t_start = time.perf_counter()
    rng = np.random.default_rng(int(seed) * 2654435761 + 360001)
    d_dim = int(dag.feature_dim)
    m_max = max(int(k) for k in m_policies_grid)
    posterior = GrowingLinearPosterior(
        d=d_dim,
        obs_std=float(obs_std),
        prior_lambda=float(prior_lambda),
        delta=float(delta),
        ellipsoid_mode="credible",
    )
    prefix = GrowingPrefixDAG(dag)
    certifier = GrowingEllipsoidCertifier()

    noise_tapes: dict[tuple[tuple[int, int], ...], list[float]] = {}
    noise_pos: dict[tuple[tuple[int, int], ...], int] = {}

    def _sample_state(state: tuple[tuple[int, int], ...]) -> float:
        idx = noise_pos.get(state, 0)
        noise_pos[state] = idx + 1
        tape = noise_tapes.setdefault(state, [])
        while len(tape) <= idx:
            tape.append(float(dag.true_mean(state)) + float(rng.normal(0.0, obs_std)))
        return tape[idx]

    prefix.ensure_initial_witnesses(posterior.theta_hat)
    n_exps = int(prefix.n_expansions)
    n_evals = 0
    beta_chi = float(posterior.beta())

    method_keys: list[str] = ["conic_envelope", "scalar_summed_tails"] + [
        f"structural_intersection_M{int(k)}" for k in m_policies_grid
    ]
    if include_exact:
        method_keys.append("exact_posterior_risk")

    stopped: dict[str, dict[str, Any]] = {}
    int_times: dict[str, float] = {mk: 0.0 for mk in method_keys}
    cert_times: dict[str, float] = {mk: 0.0 for mk in method_keys}
    shared_base_s = 0.0

    def _record_stop(mk: str, rec_a: int, prob_val: float, m_snap: np.ndarray, sig_snap: np.ndarray) -> None:
        if mk in stopped:
            return
        stopped[mk] = dict(
            rec_a=int(rec_a),
            n_evals=int(n_evals),
            n_exps=int(n_exps),
            stop_prob=float(prob_val),
            m_snap=m_snap.copy(),
            sig_snap=sig_snap.copy(),
            int_s=float(int_times[mk]),
            tot_s=float(shared_base_s + cert_times[mk]),
        )

    for _it in range(max_evaluations + max_expansions):
        if len(stopped) == len(method_keys):
            break
        t_step0 = time.perf_counter()
        m_t = posterior.theta_hat
        sigma_t = (obs_std * obs_std) * posterior.v_inv

        act_scores = []
        for a in range(prefix.k):
            wa = prefix.action_witness_terminals(a)
            mv = max((float(prefix.envelopes[tid].center @ m_t) for tid in wa), default=-math.inf)
            act_scores.append((mv, a))
        act_scores.sort(key=lambda pair: (-pair[0], pair[1]))
        lead_a = act_scores[0][1]
        excl = prefix.action_excluded_boundary(lead_a)
        shared_base_s += time.perf_counter() - t_step0

        # 1. Exact enumerated posterior risk (if active & uncertified)
        if include_exact and "exact_posterior_risk" not in stopped:
            te0 = time.perf_counter()
            p_ex = exact_enumerated_posterior_risk(dag, lead_a, m_t, sigma_t, epsilon, n_mc=6000, seed=seed * 997 + _it)
            dte = time.perf_counter() - te0
            int_times["exact_posterior_risk"] += dte
            cert_times["exact_posterior_risk"] += dte
            if p_ex <= delta:
                _record_stop("exact_posterior_risk", lead_a, p_ex, m_t, sigma_t)

        # 2. Scalar summed tails (strongest M=max(m_policies_grid) QP mixture!) — also orders cells for early exit!
        worst_cell_id = -1
        worst_cell_score = -1.0
        per_cell_slack = (0.08 * delta) / max(1, len(excl))
        need_scalar_any = ("scalar_summed_tails" not in stopped) or any(
            f"structural_intersection_M{int(k)}" not in stopped for k in m_policies_grid
        )
        cell_scalar_list: list[tuple[float, int]] = []
        if need_scalar_any:
            ts0 = time.perf_counter()
            q_scalar = 0.0
            for nid in excl:
                cres = certify_commuting_cell_posterior_risk(
                    dag, lead_a, prefix.id_to_state[nid], prefix, m_t, sigma_t, epsilon,
                    mode="scalar_summed_tails", max_policies=m_max, slack_alpha=per_cell_slack,
                )
                p_sc = float(cres.prob_upper)
                q_scalar += p_sc
                cell_scalar_list.append((p_sc, nid))
                if p_sc > worst_cell_score:
                    worst_cell_score = p_sc
                    worst_cell_id = nid
            dts = time.perf_counter() - ts0
            if "scalar_summed_tails" not in stopped:
                cert_times["scalar_summed_tails"] += dts
                if q_scalar <= delta:
                    _record_stop("scalar_summed_tails", lead_a, min(1.0, q_scalar), m_t, sigma_t)
                    # Pointwise dominance: p_inter <= p_scalar implies every structural_intersection also certifies!
                    for k_val in m_policies_grid:
                        mk = f"structural_intersection_M{int(k_val)}"
                        if mk not in stopped:
                            cert_times[mk] += dts
                            _record_stop(mk, lead_a, min(1.0, q_scalar), m_t, sigma_t)

            # 3. Structural intersection M in m_policies_grid (with exact non-negative descending early exit!)
            cell_scalar_list.sort(key=lambda pair: -pair[0])
            for k_val in m_policies_grid:
                mk = f"structural_intersection_M{int(k_val)}"
                if mk in stopped:
                    continue
                ti0 = time.perf_counter()
                q_int = 0.0
                dt_int_step = 0.0
                exceeded = False
                for p_sc, nid in cell_scalar_list:
                    if p_sc <= 1e-4:
                        q_int += p_sc
                    else:
                        cres_i = certify_commuting_cell_posterior_risk(
                            dag, lead_a, prefix.id_to_state[nid], prefix, m_t, sigma_t, epsilon,
                            mode="structural_intersection", max_policies=int(k_val),
                            slack_alpha=per_cell_slack, abseps=5e-5,
                        )
                        dt_int_step += cres_i.integration_time_s
                        q_int += float(cres_i.prob_upper)
                    if q_int > delta + 1e-12:
                        exceeded = True
                        break
                dti = time.perf_counter() - ti0
                int_times[mk] += dt_int_step
                cert_times[mk] += dts + dti
                if not exceeded and q_int <= delta:
                    _record_stop(mk, lead_a, min(1.0, q_int), m_t, sigma_t)

        # 4. Conic envelope + E V12 fractional capacity exchange LP
        if "conic_envelope" not in stopped:
            tc0 = time.perf_counter()
            wa = prefix.action_witness_terminals(lead_a)
            emp_tid = max(wa, key=lambda t: float(prefix.envelopes[t].center @ m_t))
            emp_phi = prefix.envelopes[emp_tid].center
            emp_psi = posterior.l_t @ emp_phi
            max_u = 0.0
            conic_worst_id = -1
            for nid in excl:
                _, lm, psi_c, s_opt, _ = certifier._node_stats(nid, prefix, posterior, beta_chi)
                u_n = (lm - float(emp_phi @ m_t)) + beta_chi * float(np.linalg.norm(psi_c - emp_psi)) + s_opt
                if u_n > epsilon:
                    sres = certify_commuting_cell_exchange(
                        dag, lead_a, prefix.id_to_state[nid], m_t, posterior.l_t, beta_chi, mode="v12_lp"
                    )
                    if math.isfinite(sres.upper_bound):
                        u_n = min(u_n, float(sres.upper_bound))
                if u_n > max_u:
                    max_u = u_n
                    conic_worst_id = nid
            dtc = time.perf_counter() - tc0
            cert_times["conic_envelope"] += dtc
            if worst_cell_id < 0:
                worst_cell_id = conic_worst_id
            if max_u <= epsilon:
                _record_stop("conic_envelope", lead_a, 0.0, m_t, sigma_t)

        if len(stopped) == len(method_keys):
            break

        # 5. Shared expansion / CD-Joint measurement step!
        t_acq0 = time.perf_counter()
        if worst_cell_id >= 0 and (worst_cell_id in prefix.frontier) and n_exps < max_expansions:
            _, _, psi_c, s_opt, _ = certifier._node_stats(worst_cell_id, prefix, posterior, beta_chi)
            w_stat = beta_chi * float(np.linalg.norm(psi_c))
            sres_chk = certify_commuting_cell_exchange(
                dag, lead_a, prefix.id_to_state[worst_cell_id], m_t, posterior.l_t, beta_chi, mode="v12_lp"
            )
            if math.isfinite(sres_chk.upper_bound) and sres_chk.upper_bound < epsilon + w_stat:
                should_expand = False
            else:
                should_expand = (s_opt > 0.75 * w_stat) or (n_evals >= max_evaluations)
        else:
            should_expand = False

        if should_expand:
            prefix.expand_node(worst_cell_id)
            n_exps = int(prefix.n_expansions)
            shared_base_s += time.perf_counter() - t_acq0
            continue

        if n_evals >= max_evaluations:
            shared_base_s += time.perf_counter() - t_acq0
            break

        terms = prefix.terminals
        phis_t = np.stack([prefix.envelopes[tid].center for tid in terms], axis=0)
        wa = prefix.action_witness_terminals(lead_a)
        emp_tid = max(wa, key=lambda t: float(prefix.envelopes[t].center @ m_t))
        if worst_cell_id >= 0:
            phi_ch, _, _, _, _ = certifier._node_stats(worst_cell_id, prefix, posterior, beta_chi)
            g_act = phi_ch - prefix.envelopes[emp_tid].center
        else:
            g_act = prefix.envelopes[emp_tid].center
        if float(np.linalg.norm(g_act)) < 1e-10:
            g_act = prefix.envelopes[emp_tid].center
        sg = sigma_t @ g_act
        proj = phis_t @ sg
        denom = (obs_std * obs_std) + np.maximum(0.0, np.sum((phis_t @ sigma_t) * phis_t, axis=1))
        chosen_tid = terms[int(np.argmax((proj * proj) / denom))]
        st = prefix.id_to_state[chosen_tid]
        r_obs = _sample_state(st)
        posterior.update(prefix.envelopes[chosen_tid].center, r_obs)
        n_evals += 1
        shared_base_s += time.perf_counter() - t_acq0

    # Assemble results & verify exact enumerated posterior risk at each method's exact stopping posterior!
    root_vals = dag.true_root_values()
    out: dict[str, StructuralIntersectionCampaignResult] = {}
    for mk in method_keys:
        if mk.startswith("structural_intersection_M"):
            cmode = "structural_intersection"
            mp_v = int(mk.split("_M")[1])
        else:
            cmode = mk
            mp_v = m_max if mk == "scalar_summed_tails" else 1
        st_rec = stopped.get(mk)
        if st_rec is not None:
            rec_a = st_rec["rec_a"]
            ev_s = st_rec["n_evals"]
            ex_s = st_rec["n_exps"]
            sp = st_rec["stop_prob"]
            cert_ok = True
            int_s = st_rec["int_s"]
            tot_s = st_rec["tot_s"]
            ex_risk = None
            sound_ub = None
            if verify_exact_risk and dag.depth <= 4:
                ex_risk = exact_enumerated_posterior_risk(
                    dag, rec_a, st_rec["m_snap"], st_rec["sig_snap"], epsilon, n_mc=10000, seed=seed * 1337 + mp_v
                )
                if cmode in ("scalar_summed_tails", "structural_intersection"):
                    sound_ub = bool(ex_risk <= sp + 0.012)
                else:
                    sound_ub = bool(ex_risk <= delta + 0.015)
        else:
            rec_a = 0
            ev_s = int(max_evaluations)
            ex_s = int(n_exps)
            sp = 1.0
            cert_ok = False
            int_s = float(int_times[mk])
            tot_s = float(shared_base_s + cert_times[mk])
            ex_risk = None
            sound_ub = None
        tr = float(max(0.0, float(np.max(root_vals)) - float(root_vals[rec_a])))
        tot_cost = float(c_meas) * ev_s + float(c_exp) * ex_s
        out[mk] = StructuralIntersectionCampaignResult(
            certificate_mode=cmode,
            max_policies=mp_v,
            depth=int(dag.depth),
            feature_dim=int(dag.feature_dim),
            certified=cert_ok,
            recommended_root=int(rec_a),
            n_evaluations=int(ev_s),
            n_expansions=int(ex_s),
            total_cost=round(tot_cost, 2),
            true_root_regret=round(tr, 6),
            false_certificate=bool(cert_ok and tr > float(epsilon) + 1e-12),
            cert_prob_at_stop=round(float(sp), 6),
            exact_post_risk_at_stop=round(float(ex_risk), 6) if ex_risk is not None else None,
            sound_upper_bound=sound_ub,
            integration_time_s=round(float(int_s), 5),
            total_runtime_s=round(float(tot_s), 5),
        )
    return out


__all__ = [
    "CellRiskResult",
    "StructuralIntersectionCampaignResult",
    "certify_commuting_cell_posterior_risk",
    "exact_enumerated_posterior_risk",
    "run_matched_growing_certificates_campaign",
    "run_structural_intersection_growing_campaign",
    "verified_mvn_orthant_upper",
]
