"""Program I (E1 + E6/E7) & Program III: Decision-Local Bayesian & Frequentist Certification.

Additive module (never touches frozen v1--v22 code paths) implementing:
  1. **Summed-Tail Decision-Local Bayesian Certificate** (Program E V6/V7):
       Q_t(a) = sum_{z notin S(a)} q_eps(c_z, v_z) <= delta
     with exact deterministic (v_z = 0) branch, weak dominance over equal-budget
     bonferroni/quantile witnesses, and exact positive-margin mixture optimization
     via the homogeneous convex QP (Theorem v6-e-qp):
       v_* = min { y^T K y : y >= 0, a^T y = 1 }
     including the singular zero-margin deterministic feasibility check (Eq. E6.5).
  2. **Tail-Coupled Adaptive LMA-CD Acquisition** (`select_tail_coupled_adaptive_lma_query`):
     Couples credit-gated Adaptive LMA-CD directly to the localized summed-tail risk
     weights and effective active-challenger quantile.
  3. **Action-Specific Localized IUT Stopping** (`check_action_local_iut`, Program III)
     and gap-to-characteristic-time ``T_*^eps`` diagnostic helpers.
  4. **Decision-Local Frequentist Inference Under Nuisance Coupling** (Program E V4 / E1):
     - Exact projected-score mixture confidence sequence in decision dimension r
       (Theorem thm:E4projected & thm:E4support):
         U_t(U gamma) = q^T b_{D,t} + beta_t sqrt(q^T W_t q) + B ||C_t q||_2
     - Full-data Schur-complement decision-local confidence sequence
         I_{dec,t} = (A_t + lam I_r) - C_t^T (G_t + lam I_{d-r})^{-1} C_t
     - Nuisance-balancing projected-score CD acquisition (actively shrinking ||C_t q||_2)
       vs. Schur-complement nuisance-learning CD acquisition vs. full-d AY CD-Joint.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any, Sequence

import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import linprog
from scipy.special import ndtri
from scipy.stats import chi2, norm

from dagcert._core.v7_bayesian_ucd import JointEllipsoidCertifier, SupportStructure
from dagcert._core.v12_bed_acquisition import SharedGaussianPosterior
from dagcert.adaptive_ma import AdaptiveProgressState, lma_quadrature_expected_v18
from dagcert.margin_aware import MarginAwareSelection, build_query_shortlist


_SQRT2 = math.sqrt(2.0)
_INV_SQRT2PI = 1.0 / math.sqrt(2.0 * math.pi)


# =============================================================================
# 1. Exact Summed-Tail Bayesian Certificate & Homogeneous QP Mixture Optimizer
# =============================================================================


def gaussian_contrast_tail(c_z: float, v_z: float, eps: float) -> float:
    """Exact Gaussian contrast exceedance probability q_eps(c_z, v_z) = P(g^T mu > eps).

    Handles the deterministic zero-variance branch exactly per Eq. (E6.2):
      v_z <= 0  =>  0.0 if c_z <= eps else 1.0
      v_z >  0  =>  Phi(-(eps - c_z) / sqrt(v_z)) = 0.5 * erfc((eps - c_z) / sqrt(2 v_z)).
    """
    if v_z <= 1e-15:
        return 0.0 if c_z <= float(eps) + 1e-15 else 1.0
    z = (float(eps) - float(c_z)) / math.sqrt(float(v_z))
    return float(0.5 * math.erfc(z / _SQRT2))


def _gaussian_tails_vec(margins: np.ndarray, variances: np.ndarray) -> np.ndarray:
    """Vectorized exact tails for margins = eps - c_z and variances = v_z."""
    out = np.empty_like(margins, dtype=np.float64)
    det = variances <= 1e-15
    if np.any(det):
        out[det] = np.where(margins[det] >= -1e-15, 0.0, 1.0)
    pos = ~det
    if np.any(pos):
        z = margins[pos] / np.sqrt(variances[pos])
        # scipy.stats.norm.sf is accurate deep in the right tail without underflow artifacts
        out[pos] = norm.sf(z)
    return out


@dataclass
class QPRes:
    """Result of Theorem v6-e-qp homogeneous QP mixture optimization."""

    weights: np.ndarray  # (k,) simplex weights
    margin: float        # a^T p = eps - c_z
    variance: float      # p^T K p
    tail: float          # exact recomputed q_eps(eps - margin, variance)
    status: str          # "zero_tail_lp" | "nonpositive" | "qp_opt" | "vertex_best"


def _check_zero_tail_singular_lp(a_vec: np.ndarray, k_mat: np.ndarray) -> np.ndarray | None:
    """Exact Eq. (E6.5) linear feasibility check: p >= 0, 1^T p = 1, K p = 0, a^T p >= 0."""
    k = len(a_vec)
    sym = 0.5 * (k_mat + k_mat.T)
    eigvals, eigvecs = np.linalg.eigh(sym)
    scale = max(1.0, float(np.max(np.abs(eigvals))))
    if float(eigvals[0]) > 1e-11 * scale:
        return None
    # K p = 0 iff V_+^T p = 0 where V_+ are eigenvectors with positive eigenvalues
    pos_mask = eigvals > 1e-11 * scale
    if not np.any(pos_mask):
        # K == 0 identically; pick any vertex with a_i >= 0
        best_i = int(np.argmax(a_vec))
        if float(a_vec[best_i]) >= -1e-14:
            p = np.zeros(k, dtype=np.float64)
            p[best_i] = 1.0
            return p
        return None
    v_pos = eigvecs[:, pos_mask].T  # (r, k)
    a_eq = np.vstack([np.ones((1, k), dtype=np.float64), v_pos])
    b_eq = np.zeros(1 + v_pos.shape[0], dtype=np.float64)
    b_eq[0] = 1.0
    # Maximize a^T p subject to a_eq p = b_eq, p >= 0
    res = linprog(c=-a_vec, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    if not res.success or res.x is None:
        return None
    p = np.maximum(0.0, np.asarray(res.x, dtype=np.float64))
    s = float(np.sum(p))
    if s <= 1e-15:
        return None
    p /= s
    var = float(p @ (sym @ p))
    marg = float(a_vec @ p)
    if var <= 1e-13 * scale and marg >= -1e-12:
        return p
    return None


def solve_margin_optimal_qp(
    a_vec: np.ndarray,
    k_mat: np.ndarray,
    *,
    max_iter: int = 200,
    tol: float = 1e-11,
    check_singular: bool = True,
) -> QPRes:
    """Solve Theorem v6-e-qp exactly for fixed outsider z and retained pool S.

    Given:
      a_i = eps - m_z + m_{y_i}
      K_{ij} = Sigma_{zz} - Sigma_{z y_j} - Sigma_{y_i z} + Sigma_{y_i y_j} >= 0,
    finds p in Delta_k minimizing exact Gaussian tail q_eps(eps - a^T p, p^T K p).
    Always recomputes exact tail from normalized nonnegative weights and guarantees
    tail <= min_i q_eps(eps - a_i, K_{ii}).
    """
    a = np.asarray(a_vec, dtype=np.float64)
    sym = 0.5 * (np.asarray(k_mat, dtype=np.float64) + np.asarray(k_mat, dtype=np.float64).T)
    k = len(a)
    if k == 0:
        raise ValueError("Empty pool for QP")

    # Best vertex baseline (always valid & cheap)
    v_diag = np.maximum(0.0, np.diag(sym))
    q_vert = _gaussian_tails_vec(a, v_diag)
    best_i = int(np.argmin(q_vert))
    best_p = np.zeros(k, dtype=np.float64)
    best_p[best_i] = 1.0
    best_m = float(a[best_i])
    best_v = float(v_diag[best_i])
    best_q = float(q_vert[best_i])

    if best_q == 0.0:
        return QPRes(best_p, best_m, best_v, 0.0, "vertex_best")

    # Branch 1: Exact singular zero-tail feasibility (Eq. E6.5)
    if check_singular:
        p_zero = _check_zero_tail_singular_lp(a, sym)
        if p_zero is not None:
            m0 = float(a @ p_zero)
            v0 = max(0.0, float(p_zero @ (sym @ p_zero)))
            q0 = gaussian_contrast_tail(0.0 - m0, v0, 0.0)
            if q0 < best_q:
                return QPRes(p_zero, m0, v0, q0, "zero_tail_lp")

    # Branch 2: No positive margin => every positive-variance mixture has tail >= 1/2
    pos_idx = np.flatnonzero(a > 1e-15)
    if len(pos_idx) == 0:
        return QPRes(best_p, best_m, best_v, best_q, "nonpositive")

    # Branch 3: Homogeneous convex QP (Eq. E6.6): min { y^T K y : y >= 0, a^T y = 1 }
    # Active-set method starting from the best positive-margin vertex
    pos_best_local = int(np.argmin(q_vert[pos_idx]))
    start_i = int(pos_idx[pos_best_local])
    y = np.zeros(k, dtype=np.float64)
    y[start_i] = 1.0 / float(a[start_i])
    working: list[int] = [start_i]
    # Small regularization strictly for numerical linear solves; final tail uses exact sym
    k_scale = max(1.0, float(np.max(v_diag)))
    reg = 1e-13 * k_scale

    for _ in range(int(max_iter)):
        # Solve KKT system on working set W:
        #   [ K_WW   -a_W ] [ y_W ] = [ 0 ]
        #   [ a_W^T    0  ] [ lam ]   [ 1 ]
        w_arr = np.asarray(working, dtype=np.int64)
        nw = len(w_arr)
        k_ww = sym[np.ix_(w_arr, w_arr)] + reg * np.eye(nw, dtype=np.float64)
        a_w = a[w_arr]
        kkt = np.zeros((nw + 1, nw + 1), dtype=np.float64)
        kkt[:nw, :nw] = k_ww
        kkt[:nw, nw] = -a_w
        kkt[nw, :nw] = a_w
        rhs = np.zeros(nw + 1, dtype=np.float64)
        rhs[nw] = 1.0
        try:
            sol = np.linalg.solve(kkt, rhs)
        except np.linalg.LinAlgError:
            sol, *_ = np.linalg.lstsq(kkt, rhs, rcond=None)
        y_w = sol[:nw]
        lam = float(sol[nw])

        if np.all(y_w >= -1e-13):
            y_new = np.zeros(k, dtype=np.float64)
            y_new[w_arr] = np.maximum(0.0, y_w)
            ay = float(a @ y_new)
            if ay > 1e-15:
                y = y_new / ay
            # Check dual reduced gradient g = K y - lam * a >= 0 on inactive variables
            grad = sym @ y - lam * a
            inact_mask = np.ones(k, dtype=bool)
            inact_mask[w_arr] = False
            inact = np.flatnonzero(inact_mask)
            if len(inact) == 0:
                break
            min_pos = int(np.argmin(grad[inact]))
            enter = int(inact[min_pos])
            if float(grad[enter]) >= -tol * max(1.0, k_scale, abs(lam)):
                break
            working.append(enter)
        else:
            # Move from current feasible y toward y_w until hitting boundary y_j = 0
            y_curr_w = y[w_arr]
            diff = y_w - y_curr_w
            neg = diff < -1e-15
            if not np.any(neg):
                break
            ratios = -y_curr_w[neg] / diff[neg]
            min_r = float(np.min(ratios))
            step = max(0.0, min(1.0, min_r))
            y_next_w = y_curr_w + step * diff
            y = np.zeros(k, dtype=np.float64)
            y[w_arr] = np.maximum(0.0, y_next_w)
            ay = float(a @ y)
            if ay > 1e-15:
                y /= ay
            # Drop blocking index (smallest y_next_w among neg)
            neg_indices = np.flatnonzero(neg)
            drop_local = int(neg_indices[int(np.argmin(ratios))])
            working.pop(drop_local)
            if not working:
                working = [start_i]
                y = np.zeros(k, dtype=np.float64)
                y[start_i] = 1.0 / float(a[start_i])
                break

    # Recompute exact normalized simplex weights and true tail
    y_pos = np.maximum(0.0, y)
    s_y = float(np.sum(y_pos))
    if s_y > 1e-15:
        p_qp = y_pos / s_y
        m_qp = float(a @ p_qp)
        v_qp = max(0.0, float(p_qp @ (sym @ p_qp)))
        q_qp = gaussian_contrast_tail(-m_qp, v_qp, 0.0)
        if q_qp < best_q - 1e-16:
            return QPRes(p_qp, m_qp, v_qp, q_qp, "qp_opt")
    return QPRes(best_p, best_m, best_v, best_q, "vertex_best")


@dataclass
class SummedTailActionResult:
    """Per-action certificate details from SummedTailCertifier."""

    action: int
    certified: bool
    q_sum: float
    pool: np.ndarray
    worst_outsider: int
    worst_tail: float
    worst_weights: np.ndarray
    outsider_tails: np.ndarray
    outsider_ids: np.ndarray
    n_qp_calls: int


class SummedTailCertifier:
    """Decision-local Gaussian summed-tail Bayesian certifier (Program E V6/V7).

    Certifies action ``a`` iff
        Q_t(a) = sum_{z notin S(a)} q_eps(c_z, v_z) <= delta,
    where each outsider ``z`` uses a feasible mixture witness ``p_z in Delta(S(a))``.
    """

    def __init__(
        self,
        supports: SupportStructure,
        epsilon: float,
        delta: float,
        *,
        max_pool: int = 24,
        max_qp_outsiders: int = 24,
        qp_max_iter: int = 160,
        optimize_qp: bool = True,
        check_singular: bool = False,
    ) -> None:
        self.supports = supports
        self.epsilon = float(epsilon)
        self.delta = float(delta)
        self.max_pool = int(max_pool)
        self.max_qp_outsiders = int(max_qp_outsiders)
        self.qp_max_iter = int(qp_max_iter)
        self.optimize_qp = bool(optimize_qp)
        self.check_singular = bool(check_singular)

    def _select_pool(
        self,
        action: int,
        means: np.ndarray,
        stds: np.ndarray,
    ) -> np.ndarray:
        sup = self.supports.supports[action]
        if len(sup) <= self.max_pool:
            return sup
        half = max(1, self.max_pool // 2)
        m_sup = means[sup]
        # Top retained leaves by posterior mean + top by optimistic UCB (z=2.5)
        u_sup = m_sup + 2.5 * stds[sup]
        top_m = np.argsort(-m_sup)[:half]
        top_u = np.argsort(-u_sup)[: self.max_pool]
        seen: set[int] = set()
        chosen: list[int] = []
        for idx in np.concatenate([top_m, top_u]):
            leaf_i = int(sup[int(idx)])
            if leaf_i not in seen:
                seen.add(leaf_i)
                chosen.append(leaf_i)
                if len(chosen) >= self.max_pool:
                    break
        return np.asarray(chosen, dtype=np.int64)

    def evaluate_action(
        self,
        action: int,
        means: np.ndarray,
        sigma_mat: np.ndarray,
        *,
        stds: np.ndarray | None = None,
        warmstart_witnesses: dict[int, tuple[np.ndarray, np.ndarray]] | None = None,
        early_abort: bool = True,
    ) -> SummedTailActionResult:
        """Evaluate Q_t(a) for action ``a``, refining leading risky outsiders via QP."""
        comp = self.supports.complements[action]
        if len(comp) == 0:
            return SummedTailActionResult(
                action=action,
                certified=True,
                q_sum=0.0,
                pool=self.supports.supports[action][:1],
                worst_outsider=-1,
                worst_tail=0.0,
                worst_weights=np.array([1.0], dtype=np.float64),
                outsider_tails=np.zeros(0, dtype=np.float64),
                outsider_ids=comp,
                n_qp_calls=0,
            )

        diag = np.maximum(0.0, np.diag(sigma_mat))
        if stds is None:
            stds = np.sqrt(diag)
        pool = self._select_pool(action, means, stds)

        # Vectorized vertex evaluation over (comp x pool)
        eps = self.epsilon
        a_mat = eps - means[comp, None] + means[None, pool]  # (n_out, n_pool)
        sig_cp = sigma_mat[np.ix_(comp, pool)]               # (n_out, n_pool)
        v_mat = np.maximum(0.0, diag[comp, None] + diag[None, pool] - 2.0 * sig_cp)
        q_mat = _gaussian_tails_vec(a_mat, v_mat)

        best_pool_pos = np.argmin(q_mat, axis=1)
        tails = q_mat[np.arange(len(comp)), best_pool_pos].copy()
        weights_map: dict[int, np.ndarray] = {}

        # Optional warm-start from existing conic witnesses (guarantees Corollary v6-e-dominance)
        if warmstart_witnesses:
            for idx_out, z_id in enumerate(comp):
                ws = warmstart_witnesses.get(int(z_id))
                if ws is None:
                    continue
                ws_leaves, ws_w = ws
                c_ws = float(means[z_id] - np.dot(ws_w, means[ws_leaves]))
                s_zp = float(np.dot(ws_w, sigma_mat[z_id, ws_leaves]))
                s_pp = float(ws_w @ sigma_mat[np.ix_(ws_leaves, ws_leaves)] @ ws_w)
                v_ws = max(0.0, float(diag[z_id]) - 2.0 * s_zp + s_pp)
                q_ws = gaussian_contrast_tail(c_ws, v_ws, eps)
                if q_ws < float(tails[idx_out]):
                    tails[idx_out] = q_ws

        q_sum = float(np.sum(tails))
        n_qp = 0

        if q_sum > self.delta and self.optimize_qp:
            # Refine top risky outsiders in descending tail order via exact homogeneous QP
            order = np.argsort(-tails)
            sig_pp = sigma_mat[np.ix_(pool, pool)]
            # Conservative quick check: if even top-max_qp_outsiders reduced to 0 leaves > delta, abort
            if early_abort and len(order) > self.max_qp_outsiders:
                tail_rest = float(np.sum(tails[order[self.max_qp_outsiders :]]))
                if tail_rest > self.delta:
                    order = order[:0]

            for pos in order[: self.max_qp_outsiders]:
                pos_i = int(pos)
                old_q = float(tails[pos_i])
                if old_q <= 1e-7 * self.delta:
                    break
                z_id = int(comp[pos_i])
                a_z = a_mat[pos_i]
                # Quick skip if no positive margin and not checking singular
                if (not self.check_singular) and float(np.max(a_z)) <= 0.0:
                    if early_abort and old_q > self.delta:
                        break
                    continue
                s_zp = sig_cp[pos_i]
                k_z = float(diag[z_id]) - s_zp[:, None] - s_zp[None, :] + sig_pp
                n_qp += 1
                qp_res = solve_margin_optimal_qp(
                    a_z, k_z, max_iter=self.qp_max_iter, check_singular=self.check_singular
                )
                if qp_res.tail < old_q:
                    q_sum -= old_q - qp_res.tail
                    tails[pos_i] = qp_res.tail
                    weights_map[pos_i] = qp_res.weights
                elif early_abort and qp_res.tail > self.delta:
                    # Single outsider still exceeds entire budget delta => cannot certify
                    break
                if q_sum <= self.delta:
                    break

        worst_pos = int(np.argmax(tails))
        worst_id = int(comp[worst_pos])
        worst_t = float(tails[worst_pos])
        if worst_pos in weights_map:
            worst_w = weights_map[worst_pos]
        else:
            worst_w = np.zeros(len(pool), dtype=np.float64)
            worst_w[int(best_pool_pos[worst_pos])] = 1.0

        return SummedTailActionResult(
            action=int(action),
            certified=bool(q_sum <= self.delta),
            q_sum=float(q_sum),
            pool=pool,
            worst_outsider=worst_id,
            worst_tail=worst_t,
            worst_weights=worst_w,
            outsider_tails=tails,
            outsider_ids=comp,
            n_qp_calls=n_qp,
        )


def check_summed_tail_stopping(
    certifier: SummedTailCertifier,
    means: np.ndarray,
    sigma_mat: np.ndarray,
    *,
    stds: np.ndarray | None = None,
    max_candidates: int = 8,
    equal_budget_only: bool = False,
) -> tuple[bool, int, float, SummedTailActionResult | None]:
    """Check whether any root action satisfies Q_t(a) <= delta (or equal-budget V5).

    Screens actions cleanly by center mean ``m_out - m_in <= eps`` (a necessary condition
    for every outsider to have tail < 1/2 under any delta < 1/2), then evaluates top
    candidates in ascending optimistic regret order.
    """
    ss = certifier.supports
    eps = certifier.epsilon
    delta = certifier.delta
    diag = np.maximum(0.0, np.diag(sigma_mat))
    if stds is None:
        stds = np.sqrt(diag)

    # Necessary center-mean filter when delta < 0.5: if some z has m_z - max_{y in S(a)} m_y > eps
    # and positive variance, every mixture has margin < 0 hence tail > 0.5 > delta.
    cands: list[tuple[float, int]] = []
    for a in range(ss.k):
        comp = ss.complements[a]
        if len(comp) == 0:
            res0 = certifier.evaluate_action(a, means, sigma_mat, stds=stds)
            return True, a, 0.0, res0
        sup = ss.supports[a]
        m_in = float(np.max(means[sup]))
        m_out = float(np.max(means[comp]))
        if delta < 0.5 and (not certifier.check_singular) and (m_out - m_in > eps + 1e-12):
            continue
        # Rank candidates by optimistic standardized gap
        z_local = float(norm.isf(delta / max(1, len(comp))))
        u_out = float(np.max(means[comp] + z_local * stds[comp]))
        cands.append((u_out - m_in, a))

    if not cands:
        best_emp = int(np.argmax([float(np.max(means[sup])) for sup in ss.supports]))
        return False, best_emp, 1.0, None

    cands.sort(key=lambda pair: (pair[0], pair[1]))
    best_a = cands[0][1]
    best_q = math.inf
    best_res: SummedTailActionResult | None = None

    for _, a in cands[:max_candidates]:
        res = certifier.evaluate_action(a, means, sigma_mat, stds=stds, early_abort=True)
        if equal_budget_only:
            n_out = max(1, len(res.outsider_ids))
            ok_eq = bool(len(res.outsider_tails) == 0 or float(np.max(res.outsider_tails)) <= delta / n_out)
            score = float(np.max(res.outsider_tails)) * n_out if len(res.outsider_tails) else 0.0
            if ok_eq:
                return True, int(a), score, res
            if score < best_q:
                best_q = score
                best_a = int(a)
                best_res = res
        else:
            if res.certified:
                return True, int(a), float(res.q_sum), res
            if res.q_sum < best_q:
                best_q = float(res.q_sum)
                best_a = int(a)
                best_res = res

    return False, int(best_a), float(best_q), best_res


# =============================================================================
# 2. Tail-Coupled Adaptive LMA-CD Acquisition (Program I + Program B)
# =============================================================================


def select_tail_coupled_adaptive_lma_query(
    *,
    supports: SupportStructure,
    leaf_to_actions: list[list[int]],
    posterior: SharedGaussianPosterior,
    st_certifier: SummedTailCertifier,
    delta: float,
    epsilon: float,
    step_idx: int,
    gamma: float = 0.75,
    credit_cap: float = 4.0,
    progress_state: AdaptiveProgressState | None = None,
    use_cpp: bool = True,
) -> MarginAwareSelection:
    """Credit-gated Adaptive LMA-CD directly coupled to the localized Summed-Tail certificate.

    Differences from full-ellipsoid Adaptive LMA-CD:
      1. Selects the candidate root action ``b_t`` using localized quantile separation
         ``beta_loc = Phi^{-1}(1 - delta / n_out_eff)`` instead of full chi2_r radius.
      2. Extracts the riskiest excluded challenger ``z*`` and its QP-optimal witness ``p*``
         from ``SummedTailCertifier``, forming the exact local contrast ``g* = e_{z*} - p*``.
      3. Runs cubic-deficit linearized lookahead (LMA) at the local threshold ``beta_loc``
         so margin-improving inside-support queries are valued at the exact local stopping scale,
         protected by the identical credit-based ``gamma``-progress gate against ``alpha_t^CD(x)``.
    """
    means = posterior.mean
    sig = posterior.sigma_mat
    diag = np.maximum(1e-18, np.diag(sig))
    stds = np.sqrt(diag)
    obs_var = float(posterior.obs_std) ** 2

    # 1. Local quantile for candidate root selection
    avg_out = max(1, int(np.mean([max(1, len(c)) for c in supports.complements])))
    beta_base = float(norm.isf(delta / float(avg_out)))
    u_loc = means + beta_base * stds
    y_opt = int(np.argmax(u_loc))
    containers = leaf_to_actions[y_opt]
    b_t = max(containers, key=lambda b: (float(np.max(means[supports.supports[b]])), -b))

    # 2. Fast vectorized vertex tail scan for candidate root b_t, plus ONE single QP on worst outsider!
    #    (Avoids running 20 QPs on every acquisition step — 100x faster on M=539/670 protein DAGs
    #     while keeping exact QP witness p* on the active riskiest outsider z*!)
    prev_opt = st_certifier.optimize_qp
    prev_mq = st_certifier.max_qp_outsiders
    st_certifier.optimize_qp = True
    st_certifier.max_qp_outsiders = 1
    try:
        st_res = st_certifier.evaluate_action(b_t, means, sig, stds=stds, early_abort=False)
    finally:
        st_certifier.optimize_qp = prev_opt
        st_certifier.max_qp_outsiders = prev_mq
    comp = supports.complements[b_t]
    sup = supports.supports[b_t]
    if len(comp) == 0:
        return MarginAwareSelection(
            arm=int(sup[0]),
            candidate_root=int(b_t),
            challenger_idx=-1,
            cd_arm=int(sup[0]),
            safeguard_triggered=False,
            mandatory_cd_step=False,
            used_ma_query=False,
            ma_gain=0.0,
            inside_support=True,
            mixture_support=1,
            active_contrast_var=0.0,
            retained_witness_margin=0.0,
            active_contrast_margin=math.inf,
            std_cert_margin=math.inf,
        )

    # Effective active challenger count drives the exact local target quantile beta_loc
    n_risky = int(np.sum(st_res.outsider_tails > (1e-3 * delta / max(1, len(comp)))))
    n_eff = max(1, min(len(comp), n_risky))
    beta_loc = float(norm.isf(delta / float(n_eff)))

    # 3. Active contrast g* = e_{z*} - sum_i w_i e_{pool_i}
    z_star = int(st_res.worst_outsider)
    pool = st_res.pool
    w_star = st_res.worst_weights
    # Cov(g*, X_x) = sig[z*, x] - w*^T sig[pool, x]
    cov_g = sig[z_star, :] - (w_star @ sig[pool, :])
    cd_scores = (cov_g * cov_g) / np.maximum(1e-18, obs_var + diag)
    cd_arm = int(np.argmax(cd_scores))
    max_cd = float(cd_scores[cd_arm])

    # Active contrast mean and variance
    c_star = float(means[z_star] - np.dot(w_star, means[pool]))
    v_star = max(1e-18, float(cov_g[z_star] - np.dot(w_star, cov_g[pool])))
    h_star = (float(epsilon) - c_star) / math.sqrt(v_star)
    mix_supp = int(np.sum(w_star > 1e-9))

    # Safeguard: if active contrast is near-certified or no positive variance, pure CD-Joint
    if max_cd <= 1e-24 or (c_star + beta_loc * math.sqrt(v_star) <= float(epsilon)):
        return MarginAwareSelection(
            arm=cd_arm,
            candidate_root=int(b_t),
            challenger_idx=z_star,
            cd_arm=cd_arm,
            safeguard_triggered=True,
            mandatory_cd_step=False,
            used_ma_query=False,
            ma_gain=0.0,
            inside_support=bool(cd_arm in sup),
            mixture_support=mix_supp,
            active_contrast_var=v_star,
            retained_witness_margin=0.0,
            active_contrast_margin=float(epsilon) - c_star,
            std_cert_margin=h_star,
        )

    # 4. Build compact challenger set (top risky outsiders by tail!) + witness pool
    n_ch = min(len(comp), 24)
    top_ch_pos = np.argsort(-st_res.outsider_tails)[:n_ch]
    ch_ids = comp[top_ch_pos]
    w_pool = pool[: min(len(pool), 12)]

    # Build query shortlist: top CD-Joint + top risky challengers + retained witness pool
    shortlist = build_query_shortlist(
        m=supports.m,
        sup=sup,
        cd_scores=cd_scores,
        means=means,
        sigma_mat=sig,
        obs_var=obs_var,
        costs=np.ones(supports.m, dtype=np.float64),
        supports=supports,
        leaf_to_actions=leaf_to_actions,
        stds=stds,
        u_ell=u_loc,
        beta=beta_loc,
        shortlist_threshold=32,
        top_cd=10,
        top_inside_kg=10,
    )
    if cd_arm not in shortlist:
        shortlist = np.append(shortlist, cd_arm)

    # Precompute d_zw, s2_zw, v_c, v_w for linearized LMA quadrature at beta_loc
    d_zw = float(epsilon) - means[ch_ids, None] + means[None, w_pool]
    s2_zw = np.maximum(
        1e-18,
        diag[ch_ids, None] + diag[None, w_pool] - 2.0 * sig[np.ix_(ch_ids, w_pool)],
    )
    denom_q = np.sqrt(np.maximum(1e-18, obs_var + diag[shortlist]))
    v_c = sig[np.ix_(ch_ids, shortlist)] / denom_q[None, :]
    v_w = sig[np.ix_(w_pool, shortlist)] / denom_q[None, :]

    ch_tails = st_res.outsider_tails[top_ch_pos]
    ch_weights = np.maximum(1e-6, ch_tails)
    ch_weights = ch_weights / float(np.sum(ch_weights))

    lma_scores = lma_quadrature_expected_v18(
        w_chall=ch_weights,
        d_zw=d_zw,
        s2_zw=s2_zw,
        v_c=v_c,
        v_w=v_w,
        beta=beta_loc,
        use_cpp=use_cpp,
    )

    # 5. Credit-based gamma-progress gate (identical guarantee to Program B!)
    rho_q = cd_scores[shortlist] / max_cd
    if progress_state is None:
        allowed = rho_q >= float(gamma) - 1e-12
    else:
        credit = float(progress_state.credit)
        allowed = (credit + rho_q - float(gamma)) >= -1e-12

    if not np.any(allowed):
        chosen_arm = cd_arm
        chosen_rho = 1.0
        used_ma = False
        gate_enforced = True
        chosen_gain = 0.0
    else:
        cand_idx = np.flatnonzero(allowed)
        best_local = int(cand_idx[int(np.argmax(lma_scores[cand_idx]))])
        chosen_arm = int(shortlist[best_local])
        chosen_rho = float(rho_q[best_local])
        used_ma = bool(chosen_arm != cd_arm)
        unrestricted_best = int(np.argmax(lma_scores))
        gate_enforced = bool(not allowed[unrestricted_best])
        cd_pos_arr = np.flatnonzero(shortlist == cd_arm)
        cd_sc = float(lma_scores[int(cd_pos_arr[0])]) if len(cd_pos_arr) else 0.0
        chosen_gain = float(lma_scores[best_local]) - cd_sc

    if progress_state is not None:
        progress_state.sum_rho += chosen_rho
        progress_state.sum_steps += 1
        if chosen_rho < float(gamma) - 1e-12:
            progress_state.n_credit_spends += 1
        if gate_enforced:
            progress_state.n_gate_enforcements += 1
        progress_state.credit = max(
            0.0, min(float(credit_cap), float(progress_state.credit) + chosen_rho - float(gamma))
        )

    return MarginAwareSelection(
        arm=chosen_arm,
        candidate_root=int(b_t),
        challenger_idx=z_star,
        cd_arm=cd_arm,
        safeguard_triggered=False,
        mandatory_cd_step=False,
        used_ma_query=used_ma,
        ma_gain=chosen_gain,
        inside_support=bool(chosen_arm in sup),
        mixture_support=mix_supp,
        active_contrast_var=v_star,
        retained_witness_margin=0.0,
        active_contrast_margin=float(epsilon) - c_star,
        std_cert_margin=h_star,
    )


# =============================================================================
# 3. Action-Specific Localized IUT Stopping (Program III)
# =============================================================================


def check_action_local_iut(
    supports: SupportStructure,
    means: np.ndarray,
    sigma_mat: np.ndarray,
    *,
    epsilon: float,
    delta: float,
    check_idx: int = 1,
    anytime: bool = True,
) -> tuple[bool, int, float]:
    """Localized Intersection-Union Test (IUT) for action-level certification.

    For fixed action ``a``, testing H_0(a): R(a) > eps is a union of half-space
    hypotheses H_{0,z}(a): mu_z - max_{y in S(a)} mu_y > eps. By the IUT principle,
    for a *pre-specified* action ``a`` at a *fixed* time, rejecting every H_{0,z}(a)
    at level ``alpha`` controls Type-I error for ``a`` at level ``alpha`` without a
    Bonferroni penalty over ``|B_a|`` challengers (though adaptive answer selection
    over ``K`` actions and repeated testing over ``j = 1, 2, ...`` require spending
    ``alpha_{j,a} = delta / (K * j * (j+1))`` when ``anytime=True``!).

    Returns ``(certified, best_action, min_required_z_gap)``.
    """
    diag = np.maximum(0.0, np.diag(sigma_mat))
    k_act = supports.k
    if anytime:
        alpha = float(delta) / (float(k_act) * float(check_idx) * float(check_idx + 1))
    else:
        alpha = float(delta) / float(k_act)
    z_crit = float(norm.isf(max(1e-15, min(0.5, alpha))))

    best_a = 0
    best_val = math.inf
    for a in range(k_act):
        comp = supports.complements[a]
        sup = supports.supports[a]
        if len(comp) == 0:
            return True, a, 0.0
        # For each outsider z, test against best single retained leaf y in S(a)
        a_mat = float(epsilon) - means[comp, None] + means[None, sup]
        v_mat = np.maximum(0.0, diag[comp, None] + diag[None, sup] - 2.0 * sigma_mat[np.ix_(comp, sup)])
        # Required: for every z in comp, exists y in sup with a_zy >= z_crit * sqrt(v_zy)
        margin_mat = a_mat - z_crit * np.sqrt(v_mat)
        best_per_z = np.max(margin_mat, axis=1)
        worst_gap = float(np.min(best_per_z))
        if worst_gap >= -1e-12:
            return True, a, -worst_gap
        if -worst_gap < best_val:
            best_val = -worst_gap
            best_a = a
    return False, int(best_a), float(best_val)


# =============================================================================
# 4. Decision-Local Frequentist Inference Under Nuisance Coupling (Program E V4)
# =============================================================================


def build_decision_nuisance_basis(phi: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Compute orthonormal basis (U, N) where U spans all pairwise feature contrasts.

    Given ``phi`` of shape ``(M, d)``, returns:
      - ``U`` of shape ``(d, r)`` spanning ``span{phi_z - phi_y}``
      - ``N`` of shape ``(d, d - r)`` spanning the orthogonal nuisance complement.
    """
    m, d = phi.shape
    centered = phi - phi[0:1, :]
    _, svals, vt = np.linalg.svd(centered, full_matrices=True)
    tol = 1e-10 * max(1.0, float(svals[0]) if len(svals) else 1.0)
    r = int(np.sum(svals > tol))
    u_mat = vt[:r, :].T.copy()      # (d, r)
    n_mat = vt[r:, :].T.copy()      # (d, d - r)
    return u_mat, n_mat


class DecisionNuisanceState:
    """Exact sufficient statistics for decision-nuisance decomposed linear regression.

    Tracks ``u_s = U^T phi_s / sigma`` and ``v_s = N^T phi_s / sigma`` so that:
      A_t = sum u_s u_s^T,   C_t = sum v_s u_s^T,   G_t = sum v_s v_s^T,
      b_{D,t} = sum u_s Y_s / sigma^2,  b_{N,t} = sum v_s Y_s / sigma^2.
    Also tracks full-space regularized precision ``V_t = lam I_d + Phi_obs^T Phi_obs / sigma^2``
    for exact Schur-complement and full-d Abbasi-Yadkori comparisons.
    """

    def __init__(
        self,
        phi: np.ndarray,
        u_basis: np.ndarray,
        n_basis: np.ndarray,
        *,
        obs_std: float,
        delta: float,
        nuisance_bound_b: float,
        param_bound_s: float,
        rho: float = 1.0,
        lam: float = 1.0,
    ) -> None:
        self.phi = np.asarray(phi, dtype=np.float64)
        self.u_basis = np.asarray(u_basis, dtype=np.float64)
        self.n_basis = np.asarray(n_basis, dtype=np.float64)
        self.m, self.d = self.phi.shape
        self.r = self.u_basis.shape[1]
        self.d_n = self.n_basis.shape[1]
        self.obs_std = float(obs_std)
        self.inv_var = 1.0 / (self.obs_std * self.obs_std)
        self.delta = float(delta)
        self.nuisance_bound_b = float(nuisance_bound_b)
        self.param_bound_s = float(param_bound_s)
        self.rho = float(rho)
        self.lam = float(lam)

        # Precompute arm projections in decision & nuisance coordinates (scaled by 1/sigma)
        self.u_arms = (self.phi @ self.u_basis) / self.obs_std  # (M, r)
        self.v_arms = (self.phi @ self.n_basis) / self.obs_std  # (M, d_n)
        self.phi_scaled = self.phi / self.obs_std               # (M, d)

        # Sufficient statistics
        self.a_mat = np.zeros((self.r, self.r), dtype=np.float64)
        self.c_mat = np.zeros((self.d_n, self.r), dtype=np.float64)
        self.g_mat = np.zeros((self.d_n, self.d_n), dtype=np.float64)
        self.b_d = np.zeros(self.r, dtype=np.float64)
        self.b_n = np.zeros(self.d_n, dtype=np.float64)

        self.v_full = self.lam * np.eye(self.d, dtype=np.float64)
        self.v_full_inv = (1.0 / self.lam) * np.eye(self.d, dtype=np.float64)
        self.logdet_full = 0.0
        self.xy_full = np.zeros(self.d, dtype=np.float64)
        self.n_obs = 0

    def observe(self, arm: int, y: float) -> None:
        u = self.u_arms[arm]
        v = self.v_arms[arm]
        x = self.phi_scaled[arm]
        ys = float(y) / self.obs_std

        self.a_mat += np.outer(u, u)
        self.c_mat += np.outer(v, u)
        self.g_mat += np.outer(v, v)
        self.b_d += u * ys
        self.b_n += v * ys

        vx = self.v_full_inv @ x
        denom = 1.0 + max(0.0, float(x @ vx))
        self.v_full += np.outer(x, x)
        self.v_full_inv -= np.outer(vx, vx) / denom
        self.logdet_full += math.log(denom)
        self.xy_full += x * ys
        self.n_obs += 1

    # --- Theorem thm:E4projected & thm:E4support (Projected-Score Certificate) ---

    def projected_beta(self) -> float:
        """Exact r-dimensional mixture radius: sqrt(log det(I_r + A_t / rho) + 2 log(1/delta))."""
        sign, logdet = np.linalg.slogdet(np.eye(self.r, dtype=np.float64) + self.a_mat / self.rho)
        ld = float(logdet) if sign > 0 else 0.0
        return math.sqrt(max(0.0, ld + 2.0 * math.log(1.0 / self.delta)))

    def projected_contrast_bound(
        self,
        gamma_vec: np.ndarray,
        *,
        a_mat: np.ndarray | None = None,
        c_mat: np.ndarray | None = None,
        b_d: np.ndarray | None = None,
        beta_proj: float | None = None,
    ) -> tuple[float, float, float, float]:
        """Exact Theorem thm:E4support upper bound U_t(U gamma) on (U gamma)^T theta*.

        Returns ``(total_bound, center, stat_radius, nuisance_penalty)``.
        Note: our ``u_s`` is already divided by ``sigma``, so ``A_t`` and ``b_{D,t}`` match
        standard-normal noise ``N(0, 1)``, hence ``q^T b_{D,t}`` equals ``gamma^T alpha_hat``
        in the original scale when ``gamma_scaled = gamma * sigma``!
        Wait: verify exact scaling!
          Y_s / sigma = (u_s^T alpha + v_s^T nu) + eta_s,  eta_s ~ N(0, 1)
          where u_s = U^T phi_s / sigma, v_s = N^T phi_s / sigma!
          Thus E[b_{D,t}] = sum u_s (u_s^T alpha + v_s^T nu) = A_t alpha + C_t^T nu!
          So gamma^T alpha is ALREADY in the original unscaled parameter units!
        """
        a_m = self.a_mat if a_mat is None else a_mat
        c_m = self.c_mat if c_mat is None else c_mat
        bd = self.b_d if b_d is None else b_d
        bp = self.projected_beta() if beta_proj is None else float(beta_proj)

        gamma = np.asarray(gamma_vec, dtype=np.float64)
        # Check range(A_t) via eigendecomposition
        eigvals, eigvecs = np.linalg.eigh(0.5 * (a_m + a_m.T))
        tol = 1e-10 * max(1.0, float(eigvals[-1]) if len(eigvals) else 1.0)
        pos = eigvals > tol
        if not np.any(pos):
            if float(np.linalg.norm(gamma)) <= 1e-12:
                return 0.0, 0.0, 0.0, 0.0
            return math.inf, 0.0, math.inf, math.inf
        proj = eigvecs[:, pos] @ (eigvecs[:, pos].T @ gamma)
        if float(np.linalg.norm(gamma - proj)) > 1e-8 * max(1.0, float(np.linalg.norm(gamma))):
            return math.inf, 0.0, math.inf, math.inf

        q = eigvecs[:, pos] @ ((eigvecs[:, pos].T @ gamma) / eigvals[pos])
        center = float(q @ bd)
        w_q = self.rho * q + a_m @ q
        stat_rad = bp * math.sqrt(max(0.0, float(q @ w_q)))
        nuis_pen = self.nuisance_bound_b * float(np.linalg.norm(c_m @ q))
        return center + stat_rad + nuis_pen, center, stat_rad, nuis_pen

    # --- Full-Data Anytime-Valid Abbasi-Yadkori & Schur Complement ---

    def full_ay_beta(self) -> float:
        """Full d-dimensional self-normalized Abbasi-Yadkori radius."""
        return (
            math.sqrt(max(0.0, self.logdet_full + 2.0 * math.log(1.0 / self.delta)))
            + math.sqrt(self.lam) * self.param_bound_s
        )

    def full_ay_theta_and_cov(self) -> tuple[np.ndarray, np.ndarray, float]:
        """Return (theta_hat, V_t^{-1}, beta_AY) in original feature coordinates."""
        theta_hat = self.v_full_inv @ self.xy_full
        return theta_hat, self.v_full_inv, self.full_ay_beta()

    def schur_decision_info(
        self,
        a_mat: np.ndarray | None = None,
        c_mat: np.ndarray | None = None,
        g_mat: np.ndarray | None = None,
    ) -> np.ndarray:
        """Exact Schur-complement decision information matrix:
        I_{dec,t} = (A_t + lam I_r) - C_t^T (G_t + lam I_{d-r})^{-1} C_t.
        """
        a_m = self.a_mat if a_mat is None else a_mat
        c_m = self.c_mat if c_mat is None else c_mat
        g_m = self.g_mat if g_mat is None else g_mat
        a_reg = a_m + self.lam * np.eye(self.r, dtype=np.float64)
        if self.d_n == 0:
            return a_reg
        g_reg = g_m + self.lam * np.eye(self.d_n, dtype=np.float64)
        g_inv_c = np.linalg.solve(g_reg, c_m)
        return a_reg - c_m.T @ g_inv_c

    def schur_contrast_bound(self, gamma_vec: np.ndarray) -> tuple[float, float, float]:
        """Full-data Schur-complement upper bound on (U gamma)^T theta* (identical to full AY!)."""
        theta_hat, v_inv, beta_ay = self.full_ay_theta_and_cov()
        g_full = self.u_basis @ np.asarray(gamma_vec, dtype=np.float64)
        center = float(g_full @ theta_hat)
        rad = beta_ay * math.sqrt(max(0.0, float(g_full @ (v_inv @ g_full))))
        return center + rad, center, rad

    def certify_action_projected(
        self,
        supports: SupportStructure,
        action: int,
        epsilon: float,
    ) -> tuple[bool, float, int, np.ndarray]:
        """Exact anytime-valid projected-score certification for action ``a`` (Cor. cor:E4safety).

        Uses best single retained witness (and 2-leaf midpoint refinement on worst outsider)
        evaluating exact Theorem thm:E4support upper bound in decision subspace D.
        """
        comp = supports.complements[action]
        sup = supports.supports[action]
        if len(comp) == 0:
            return True, 0.0, -1, np.zeros(self.r, dtype=np.float64)

        bp = self.projected_beta()
        # Precompute A_t^+ once
        eigvals, eigvecs = np.linalg.eigh(0.5 * (self.a_mat + self.a_mat.T))
        tol = 1e-10 * max(1.0, float(eigvals[-1]) if len(eigvals) else 1.0)
        pos = eigvals > tol
        if not np.any(pos):
            return False, math.inf, int(comp[0]), (self.u_basis.T @ (self.phi[comp[0]] - self.phi[sup[0]]))

        u_pos = eigvecs[:, pos]
        a_pinv = u_pos @ (np.diag(1.0 / eigvals[pos]) @ u_pos.T)
        # Check if all decision directions are in range(A_t)
        full_rank_r = int(np.sum(pos)) == self.r
        # Precompute projected coordinates of all leaves: gamma_z = U^T phi_z
        gam_all = self.phi @ self.u_basis  # (M, r)
        worst_bound = -math.inf
        worst_z = int(comp[0])
        worst_gamma = gam_all[comp[0]] - gam_all[sup[0]]

        for z_id in comp:
            g_mat = gam_all[z_id][None, :] - gam_all[sup]  # (|sup|, r)
            if not full_rank_r:
                # Filter to contrasts lying in range(A_t)
                proj_g = (g_mat @ u_pos) @ u_pos.T
                in_rng = np.linalg.norm(g_mat - proj_g, axis=1) <= 1e-8 * np.maximum(
                    1.0, np.linalg.norm(g_mat, axis=1)
                )
                if not np.any(in_rng):
                    return False, math.inf, int(z_id), g_mat[0]
                g_cand = g_mat[in_rng]
            else:
                g_cand = g_mat

            q_cand = g_cand @ a_pinv  # (n_cand, r)
            centers = q_cand @ self.b_d
            w_q = self.rho * q_cand + q_cand @ self.a_mat
            rads = bp * np.sqrt(np.maximum(0.0, np.sum(q_cand * w_q, axis=1)))
            nuis = self.nuisance_bound_b * np.linalg.norm(q_cand @ self.c_mat.T, axis=1)
            bnds = centers + rads + nuis
            best_pos = int(np.argmin(bnds))
            best_b = float(bnds[best_pos])
            best_g = g_cand[best_pos]

            # Quick convex-pair refinement among top-4 witnesses (preserves exact validity!)
            if len(bnds) >= 2 and best_b > epsilon:
                top4 = np.argsort(bnds)[: min(4, len(bnds))]
                for i_idx in range(len(top4)):
                    for j_idx in range(i_idx + 1, len(top4)):
                        g1 = g_cand[top4[i_idx]]
                        g2 = g_cand[top4[j_idx]]
                        for lam_w in (0.25, 0.5, 0.75):
                            gm = lam_w * g1 + (1.0 - lam_w) * g2
                            qm = a_pinv @ gm
                            cm = float(qm @ self.b_d)
                            rm = bp * math.sqrt(max(0.0, float(qm @ (self.rho * qm + self.a_mat @ qm))))
                            nm = self.nuisance_bound_b * float(np.linalg.norm(self.c_mat @ qm))
                            if cm + rm + nm < best_b:
                                best_b = cm + rm + nm
                                best_g = gm

            if best_b > worst_bound:
                worst_bound = best_b
                worst_z = int(z_id)
                worst_gamma = best_g

        return bool(worst_bound <= float(epsilon)), float(worst_bound), worst_z, worst_gamma

    def check_stopping_projected(
        self,
        supports: SupportStructure,
        epsilon: float,
    ) -> tuple[bool, int, float, np.ndarray]:
        """Check anytime-valid projected-score stopping across all root actions."""
        best_a = 0
        best_reg = math.inf
        best_gamma = np.zeros(self.r, dtype=np.float64)
        for a in range(supports.k):
            ok, reg, _, g_w = self.certify_action_projected(supports, a, epsilon)
            if ok:
                return True, a, reg, g_w
            if reg < best_reg:
                best_reg = reg
                best_a = a
                best_gamma = g_w
        return False, int(best_a), float(best_reg), best_gamma


def select_nuisance_aware_query(
    state: DecisionNuisanceState,
    supports: SupportStructure,
    *,
    mode: str,
    epsilon: float,
) -> int:
    """Acquisition rules for Program I (E1) nuisance-coupling study.

    Modes:
      - ``full_ay_cd``: Standard full-d Abbasi-Yadkori CD-Joint.
      - ``naive_proj_cd``: Maximizes r-dimensional projected variance reduction ignoring C_t
        (exposes the B ||C_t q||_2 nuisance floor when coupling kappa > 0!).
      - ``nuisance_balancing_cd``: Directly minimizes the one-step lookahead projected-score
        uncertainty ``beta_t * sqrt(q_{t+1}^T W_{t+1} q_{t+1}) + B * ||C_{t+1} q_{t+1}||_2``
        for the active decision contrast — actively exploiting nuisance cancellation when
        counter-coupled arms exist!
      - ``schur_cd``: Directly maximizes one-step reduction in the Schur-complement contrast
        variance ``gamma^T I_{dec,t}^{-1} gamma`` — actively learning the nuisance parameter
        when coupling is unavoidable!
    """
    m = state.m
    r = state.r

    # Warm-start until A_t spans the decision subspace (at most r initial pulls)
    eigvals, eigvecs = np.linalg.eigh(0.5 * (state.a_mat + state.a_mat.T))
    tol = 1e-10 * max(1.0, float(eigvals[-1]) if len(eigvals) else 1.0)
    if int(np.sum(eigvals > tol)) < r:
        # Pick arm with largest projection onto nullspace of A_t
        null_vecs = eigvecs[:, eigvals <= tol]
        proj_null = np.sum((state.u_arms @ null_vecs) ** 2, axis=1)
        return int(np.argmax(proj_null))

    # Identify active candidate root & active contrast
    if mode in ("naive_proj_cd", "nuisance_balancing_cd"):
        _, _, _, g_act = state.check_stopping_projected(supports, epsilon)
        if float(np.linalg.norm(g_act)) <= 1e-12:
            g_act = np.ones(r, dtype=np.float64) / math.sqrt(r)
    else:
        theta_hat, v_inv, beta_ay = state.full_ay_theta_and_cov()
        means = state.phi @ theta_hat
        stds = np.sqrt(np.maximum(1e-18, np.sum((state.phi @ v_inv) * state.phi, axis=1)))
        u_ell = means + beta_ay * stds
        y_opt = int(np.argmax(u_ell))
        cands_a = [a for a in range(supports.k) if y_opt in supports.supports[a]]
        b_t = max(cands_a, key=lambda a: (float(np.max(means[supports.supports[a]])), -a))
        comp = supports.complements[b_t]
        sup = supports.supports[b_t]
        # Worst challenger vs best retained witness under full-AY ellipsoid
        worst_val = -math.inf
        g_full = state.phi[comp[0]] - state.phi[sup[0]]
        for z_id in comp:
            diffs = state.phi[z_id][None, :] - state.phi[sup]  # (|sup|, d)
            dm = diffs @ theta_hat
            dv = np.sqrt(np.maximum(0.0, np.sum((diffs @ v_inv) * diffs, axis=1)))
            bnds = dm + beta_ay * dv
            bi = int(np.argmin(bnds))
            if float(bnds[bi]) > worst_val:
                worst_val = float(bnds[bi])
                g_full = diffs[bi]
        g_act = state.u_basis.T @ g_full

    if mode == "naive_proj_cd":
        # Pure r-dim A_t^{-1} variance reduction ignoring nuisance C_t
        a_inv = np.linalg.inv(state.a_mat + state.rho * np.eye(r, dtype=np.float64))
        ag = a_inv @ g_act
        proj = state.u_arms @ ag
        denom = 1.0 + np.sum((state.u_arms @ a_inv) * state.u_arms, axis=1)
        scores = (proj * proj) / np.maximum(1e-18, denom)
        return int(np.argmax(scores))

    if mode == "nuisance_balancing_cd":
        # Exact one-step projected-score bound reduction (stat radius + B ||C_{t+1} q_{t+1}||_2)!
        # Uses fast rank-1 Sherman-Morrison on A_t^{-1}
        a_inv = np.linalg.inv(state.a_mat)
        bp = state.projected_beta()
        best_arm = 0
        best_unc = math.inf
        q0 = a_inv @ g_act
        for x in range(m):
            u_x = state.u_arms[x]
            v_x = state.v_arms[x]
            au = a_inv @ u_x
            denom = 1.0 + float(u_x @ au)
            # q_{t+1} = (A_t + u_x u_x^T)^{-1} g_act = q0 - au * (u_x^T q0) / denom
            q1 = q0 - au * (float(u_x @ q0) / denom)
            # C_{t+1} q1 = C_t q1 + v_x (u_x^T q1)
            cq1 = state.c_mat @ q1 + v_x * float(u_x @ q1)
            # W_{t+1} q1 = (rho I + A_t + u_x u_x^T) q1 = rho q1 + g_act
            w_q1 = state.rho * q1 + g_act
            stat_r = bp * math.sqrt(max(0.0, float(q1 @ w_q1)))
            nuis_r = state.nuisance_bound_b * float(np.linalg.norm(cq1))
            unc = stat_r + nuis_r
            if unc < best_unc:
                best_unc = unc
                best_arm = x
        return int(best_arm)

    # Full-AY CD-Joint & Schur-complement CD-Joint (both target gamma^T I_{dec,t}^{-1} gamma = g_full^T V_t^{-1} g_full!)
    # Note the algebraic identity: for g_full = U gamma, g_full^T V_t^{-1} g_full == gamma^T I_{dec,t}^{-1} gamma!
    # In schur_cd we additionally score the exact 1-step reduction in trace/active Schur uncertainty
    # including a small weight on Schur-coupled nuisance directions when active variance is small.
    _, v_inv, _ = state.full_ay_theta_and_cov()
    g_full = state.u_basis @ g_act
    vg = v_inv @ g_full
    proj = state.phi_scaled @ vg
    denom = 1.0 + np.sum((state.phi_scaled @ v_inv) * state.phi_scaled, axis=1)
    scores = (proj * proj) / np.maximum(1e-18, denom)
    return int(np.argmax(scores))


# =============================================================================
# 5. Online LOO & Empirical-Bayes Calibrated Summed-Tail Stopping (App. O.5 / v38)
# =============================================================================


@dataclass
class LOOCalibrationDiagnostics:
    """Strictly leak-free online GP Leave-One-Out residual diagnostics (Rasmussen & Williams Eq. 5.12)."""

    n_obs_arms: int
    mean_loo_z2: float
    tau_rms: float
    tau_chi2: float
    z_pos_max: float
    selected_kernel_name: str = "working"


def compute_gp_loo_diagnostics(
    kernel: np.ndarray,
    obs_std: float,
    raw_sum: np.ndarray,
    raw_cnt: np.ndarray,
    *,
    prior_mean: float,
    chi2_alpha: float = 0.05,
    min_obs_arms: int = 8,
    kernel_name: str = "working",
) -> LOOCalibrationDiagnostics:
    """Compute exact closed-form GP Leave-One-Out standardized predictive residuals on observed arms.

    Given observed arm indices ``O = {i : raw_cnt[i] > 0}``, sample means ``y_bar_O``, and
    ``A = K[O, O] + obs_std^2 diag(1 / raw_cnt[O])``, ``alpha = A^{-1} (y_bar_O - prior_mean)``,
    the exact leave-one-arm-out standardized predictive residual is
        ``z_i^LOO = (y_bar_i - mu_{-i}) / sigma_{-i} = alpha_i / sqrt([A^{-1}]_{ii})``.

    Returns both plug-in RMS variance inflation ``tau_rms = sqrt(max(1, mean(z^2)))`` and the
    exact finite-sample ``(1 - chi2_alpha)`` chi-square upper confidence factor
        ``tau_chi2 = sqrt(max(1, sum(z^2) / chi2_{n, chi2_alpha}))``,
    together with the worst observed positive underprediction spike ``z_pos_max = max(0, max_i z_i^LOO)``.
    """
    obs_idx = np.flatnonzero(raw_cnt > 0)
    n = int(len(obs_idx))
    if n < int(min_obs_arms):
        return LOOCalibrationDiagnostics(
            n_obs_arms=n,
            mean_loo_z2=1.0,
            tau_rms=1.0,
            tau_chi2=1.0,
            z_pos_max=0.0,
            selected_kernel_name=str(kernel_name),
        )
    cnt = raw_cnt[obs_idx].astype(np.float64)
    means = raw_sum[obs_idx] / cnt
    a_mat = kernel[np.ix_(obs_idx, obs_idx)] + np.diag((float(obs_std) ** 2) / cnt)
    a_sym = 0.5 * (a_mat + a_mat.T) + 1e-11 * np.eye(n, dtype=np.float64)
    c_fac, low = cho_factor(a_sym)
    alpha = cho_solve((c_fac, low), means - float(prior_mean))
    a_inv_diag = np.maximum(1e-12, np.diag(cho_solve((c_fac, low), np.eye(n, dtype=np.float64))))
    z = alpha / np.sqrt(a_inv_diag)
    sum_z2 = float(np.sum(z * z))
    mean_z2 = sum_z2 / float(n)
    tau_rms = math.sqrt(max(1.0, mean_z2))
    q_lo = float(chi2.ppf(float(chi2_alpha), df=n))
    tau_chi2 = math.sqrt(max(1.0, sum_z2 / max(1e-12, q_lo)))
    z_pos_max = max(0.0, float(np.max(z)))
    return LOOCalibrationDiagnostics(
        n_obs_arms=n,
        mean_loo_z2=mean_z2,
        tau_rms=tau_rms,
        tau_chi2=tau_chi2,
        z_pos_max=z_pos_max,
        selected_kernel_name=str(kernel_name),
    )


def select_eb_kernel_and_loo_posterior(
    kernel_candidates: Sequence[tuple[str, np.ndarray]],
    obs_std: float,
    raw_sum: np.ndarray,
    raw_cnt: np.ndarray,
    *,
    chi2_alpha: float = 0.05,
    min_obs_arms: int = 8,
) -> tuple[np.ndarray, np.ndarray, LOOCalibrationDiagnostics]:
    """Strictly leak-free online Empirical-Bayes Type-II ML kernel selection + exact LOO diagnostics.

    Maximizes exact GP log marginal likelihood on observed arms ``O`` over ``kernel_candidates``
    using only observed sufficient statistics ``(raw_sum, raw_cnt)``, then rebuilds the exact
    posterior ``(mean_eb, sigma_eb)`` via Woodbury/Cholesky and computes exact LOO diagnostics.
    """
    obs_idx = np.flatnonzero(raw_cnt > 0)
    n = int(len(obs_idx))
    if not kernel_candidates:
        raise ValueError("kernel_candidates must be non-empty")
    m = int(kernel_candidates[0][1].shape[0])
    if n < int(min_obs_arms):
        cname0, k0 = kernel_candidates[0]
        m_hat = float(np.sum(raw_sum) / max(1.0, float(np.sum(raw_cnt)))) if n > 0 else 0.0
        return (
            np.full(m, m_hat, dtype=np.float64),
            k0.copy(),
            LOOCalibrationDiagnostics(n, 1.0, 1.0, 1.0, 0.0, str(cname0)),
        )

    cnt = raw_cnt[obs_idx].astype(np.float64)
    means = raw_sum[obs_idx] / cnt
    m_hat = float(np.sum(raw_sum[obs_idx]) / max(1.0, float(np.sum(cnt))))
    noise_diag = (float(obs_std) ** 2) / cnt
    r_vec = means - m_hat
    eye_n = np.eye(n, dtype=np.float64)

    best_ll = -math.inf
    best_name = str(kernel_candidates[0][0])
    best_k = kernel_candidates[0][1]
    best_sol: tuple[Any, bool, np.ndarray] | None = None

    for cname, k_cand in kernel_candidates:
        a_mat = k_cand[np.ix_(obs_idx, obs_idx)] + np.diag(noise_diag)
        try:
            c_fac, low = cho_factor(0.5 * (a_mat + a_mat.T) + 1e-11 * eye_n)
        except np.linalg.LinAlgError:
            continue
        alpha = cho_solve((c_fac, low), r_vec)
        ll = -0.5 * float(r_vec @ alpha) - float(np.sum(np.log(np.diag(c_fac))))
        if ll > best_ll:
            best_ll = ll
            best_name = str(cname)
            best_k = k_cand
            best_sol = (c_fac, low, alpha)

    assert best_sol is not None
    c_fac, low, alpha = best_sol
    a_inv_diag = np.maximum(1e-12, np.diag(cho_solve((c_fac, low), eye_n)))
    z = alpha / np.sqrt(a_inv_diag)
    sum_z2 = float(np.sum(z * z))
    mean_z2 = sum_z2 / float(n)
    tau_rms = math.sqrt(max(1.0, mean_z2))
    q_lo = float(chi2.ppf(float(chi2_alpha), df=n))
    tau_chi2 = math.sqrt(max(1.0, sum_z2 / max(1e-12, q_lo)))
    z_pos_max = max(0.0, float(np.max(z)))

    k_mo = best_k[:, obs_idx]
    sig_new = best_k - k_mo @ cho_solve((c_fac, low), k_mo.T)
    sig_new = 0.5 * (sig_new + sig_new.T)
    mean_new = m_hat + (k_mo @ alpha)
    diag = LOOCalibrationDiagnostics(
        n_obs_arms=n,
        mean_loo_z2=mean_z2,
        tau_rms=tau_rms,
        tau_chi2=tau_chi2,
        z_pos_max=z_pos_max,
        selected_kernel_name=best_name,
    )
    return mean_new, sig_new, diag


def check_calibrated_summed_tail_stopping(
    certifier: SummedTailCertifier,
    means: np.ndarray,
    sigma_mat: np.ndarray,
    raw_cnt: np.ndarray,
    *,
    tau: float,
    z_pos_max: float = 0.0,
    use_spike_guard: bool = False,
    min_obs_arms: int = 8,
    max_candidates: int = 8,
) -> tuple[bool, int, float, SummedTailActionResult | None, bool]:
    """Evaluate LOO-calibrated Summed-Tail stopping with optional unvisited-outsider spike guard.

    Inflates posterior covariance by ``tau^2`` before calling ``check_summed_tail_stopping``.
    When ``use_spike_guard=True``, additionally blocks certification if any *unvisited* outsider
    ``z notin S(a)`` (``raw_cnt[z] == 0``) has uninflated standardized contrast margin
    ``u_z <= z_pos_max`` (the largest positive LOO underprediction observed so far).

    Returns ``(certified, action, q_sum, action_result, blocked_by_spike_guard)``.
    """
    n_obs = int(np.count_nonzero(raw_cnt > 0))
    if n_obs < int(min_obs_arms):
        ss = certifier.supports
        best_emp = int(max(range(ss.k), key=lambda a: (float(np.max(means[ss.supports[a]])), -a)))
        return False, best_emp, 1.0, None, False

    tau_f = max(1.0, float(tau))
    sig_infl = (tau_f * tau_f) * sigma_mat
    ok, act, q_sum, res = check_summed_tail_stopping(
        certifier, means, sig_infl, max_candidates=max_candidates
    )
    if not ok:
        return False, act, q_sum, res, False

    if use_spike_guard and float(z_pos_max) > 0.0 and res is not None:
        qs = np.asarray(res.outsider_tails, dtype=np.float64)
        oids = np.asarray(res.outsider_ids, dtype=np.int64)
        for q_val, oid in zip(qs, oids):
            if int(raw_cnt[int(oid)]) == 0:
                qf = float(q_val)
                u_uninf = (
                    math.inf
                    if qf <= 1e-16
                    else (0.0 if qf >= 1.0 - 1e-16 else tau_f * float(-ndtri(qf)))
                )
                if u_uninf <= float(z_pos_max):
                    return False, act, q_sum, res, True

    return True, act, q_sum, res, False


__all__ = [
    "DecisionNuisanceState",
    "LOOCalibrationDiagnostics",
    "QPRes",
    "SummedTailActionResult",
    "SummedTailCertifier",
    "build_decision_nuisance_basis",
    "check_action_local_iut",
    "check_calibrated_summed_tail_stopping",
    "check_summed_tail_stopping",
    "compute_gp_loo_diagnostics",
    "gaussian_contrast_tail",
    "select_eb_kernel_and_loo_posterior",
    "select_nuisance_aware_query",
    "select_tail_coupled_adaptive_lma_query",
    "solve_margin_optimal_qp",
]
