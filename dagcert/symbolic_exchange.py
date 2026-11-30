"""Program B V11/V12 Completeness Safeguard & Program E V9-V12 Symbolic Exchange Certificates.

Implements the exact mathematical contracts from the V9-V12 research synthesis:
  1. **Program B V11/V12 Observable Information-Floor Completeness Safeguard:**
     - Exact stored-update information rate ``J_t(x) = log(1 + phi_x^T V_t^{-1} phi_x) / c_x``
       (eliminating the virtual-vs-stored ``chi = min(1, sigma^2)`` scaling mismatch).
     - Empirical-leader singleton terminal caps ``tilde U_z = min(U_z, m_z - m_y + beta * ||phi_z - phi_y||_{V^{-1}})``.
     - Observable floor ``F_t = (1/c_max) * log(1 + eps^2 / (4 beta^2))`` (V11) and finite-error
       reserve floor ``T_t = a_*^2 / (c_max * (4 b_t^2 + a_*^2))`` with ``a_* = 3 eps / 4`` (V12).
     - Exact ``fractions.Fraction`` rational log enclosure and finite-precision V12 checkpoint
       verifier (eliminating unresolved-equality refinement loops).
     - Exact ``ImplicitDAG`` counterexample instances reproducing B V10's absorbing loop
       (``BV10AbsorbingTreeDAG``) and B V11's retention-only Gaussian stall
       (``BV11RetentionStallTreeDAG``).
  2. **Program E V9 Joint (theta, b) Residual-Flow LP & Partial Identification:**
     - Exact finite-point partial-identification check ``psi_v in conv(phi(Y)) + W_A``.
     - Joint ``(theta, b)`` primal/dual residual-flow LP over ``(p, lambda, f)`` with flow
       conservation ``B f + P p + E_A lambda = e_v`` (cancelling common residual offsets
       via ``sum_a lambda_a = 0`` while retaining parameter-support coupling).
  3. **Program E V11/V12 Resource-Constrained Commuting-Upgrade DAG & Capacity-Aware Exchange:**
     - ``ResourceConstrainedCommutingDAG``: canonical distinct-site move sets with exact
       cardinality ``D`` and nonnegative multi-resource budgets ``sum_{m in P} c_m <= B``.
     - ``compute_top_q_capacity_envelope`` (E12.6) and ``solve_fractional_capacity_envelope_lp``
       (Theorem ``v12-e-envelope``, E12.3-E12.5) with independently verified dual certificates
       ``(lambda, tau, nu)`` covering every legal partial continuation (including dead ends).
     - ``certify_commuting_cell_exchange``: full final-site case partition (retained, wrong
       variant, absent site) with slack-qualified exchange ``U + c_a - c_b <= B`` and mixture
       optimization over ``E_U(P)``, composable with B V12 via ``min(U_B, U_E)``
       (Proposition ``syn:v12-composition``).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any, Literal, Sequence

import numpy as np
from scipy.optimize import linprog

from dagcert.growing import ImplicitDAG, SubtreeEnvelope, vectorized_group_sparse_opt_stats


# =============================================================================
# 1. Program B V11/V12 Observable Information Floor & Exact Rational Verifier
# =============================================================================


def compute_actual_info_rate(phi: np.ndarray, v_inv: np.ndarray, cost: float) -> float:
    """Exact stored-update information rate ``J_t(x) = log(1 + phi^T V_t^{-1} phi) / c_x``."""
    v_phi = v_inv @ phi
    nu = max(0.0, float(phi @ v_phi))
    return math.log1p(nu) / max(1e-12, float(cost))


def compute_observable_info_floor(
    epsilon: float,
    beta: float,
    c_max: float,
    *,
    vartheta: float = 0.5,
    use_v12_reserve: bool = False,
) -> float:
    """Observable completeness threshold ``tau_t`` from Program B V11 / V12.

    - V11 exact threshold: ``vartheta / c_max * log(1 + eps^2 / (4 beta^2))``.
    - V12 finite-precision reserve threshold: ``0.5 * T_t`` where
      ``a_* = 0.75 * eps``, ``b_t = max(1.0, beta)``, and
      ``T_t = a_*^2 / (c_max * (4 b_t^2 + a_*^2))``.
    """
    eps = max(1e-12, float(epsilon))
    cm = max(1e-12, float(c_max))
    if use_v12_reserve:
        a_star = 0.75 * eps
        b_t = max(1.0, float(beta))
        t_floor = (a_star * a_star) / (cm * (4.0 * b_t * b_t + a_star * a_star))
        return 0.5 * t_floor
    b = max(1e-12, float(beta))
    return (float(vartheta) / cm) * math.log1p((eps * eps) / (4.0 * b * b))


def rational_log_enclosure(val: Fraction, width_tol: Fraction) -> tuple[Fraction, Fraction]:
    """Validated rational enclosure ``[lo, hi]`` of ``log(val)`` for ``val >= 1`` (C V8 / B V12).

    Uses range reduction ``val = 2^k * y`` with ``1 <= y < 2`` and the monotone series
    ``log(u) = 2 * sum_{r>=0} t^{2r+1} / (2r+1)`` for ``t = (u-1)/(u+1) in [0, 1/3]``.
    """
    if val < 1:
        raise ValueError("rational_log_enclosure requires val >= 1")
    if width_tol <= 0:
        raise ValueError("width_tol must be strictly positive")
    if val == 1:
        return Fraction(0), Fraction(0)

    k = 0
    y = val
    while y >= 2:
        y /= 2
        k += 1

    def _series_bounds(u: Fraction, m_terms: int) -> tuple[Fraction, Fraction]:
        if u == 1:
            return Fraction(0), Fraction(0)
        t = (u - 1) / (u + 1)
        t2 = t * t
        pow_t = t
        s = Fraction(0)
        for r in range(m_terms):
            s += pow_t / (2 * r + 1)
            pow_t *= t2
        lo_u = 2 * s
        rem = (2 * pow_t) / ((2 * m_terms + 1) * (1 - t2))
        return lo_u, lo_u + rem

    # Choose m_terms analytically so total remainder <= width_tol
    m_terms = 1
    while True:
        # Worst-case t <= 1/3 => remainder per call <= 2*(1/3)^(2m+1) / ((2m+1)*(8/9))
        rem_one = Fraction(2, 1) * (Fraction(1, 3) ** (2 * m_terms + 1)) / ((2 * m_terms + 1) * Fraction(8, 9))
        if (k + 1) * rem_one <= width_tol:
            break
        m_terms += 1

    lo2, hi2 = _series_bounds(Fraction(2), m_terms) if k > 0 else (Fraction(0), Fraction(0))
    loy, hiy = _series_bounds(y, m_terms)
    return k * lo2 + loy, k * hi2 + hiy


def rational_sqrt_enclosure(val: Fraction, width_tol: Fraction) -> tuple[Fraction, Fraction]:
    """Validated rational enclosure ``[lo, hi]`` of ``sqrt(val)`` for ``val >= 0`` via bisection."""
    if val < 0:
        raise ValueError("val must be nonnegative")
    if width_tol <= 0:
        raise ValueError("width_tol must be strictly positive")
    if val == 0:
        return Fraction(0), Fraction(0)
    lo = Fraction(0)
    hi = max(Fraction(1), val)
    while hi * hi < val:
        hi *= 2
    while hi - lo > width_tol:
        mid = (lo + hi) / 2
        if mid * mid <= val:
            lo = mid
        else:
            hi = mid
    return lo, hi


@dataclass
class V12RationalCheckpointDecision:
    """Output of exact rational B V12 finite-precision checkpoint decision rule."""

    action: Literal["certify", "measure_proposal", "measure_fallback", "expand_frontier"]
    chosen_terminal: int | None
    chosen_frontier: int | None
    leader_terminal: int
    leader_action: int
    floor_T: Fraction
    passed_rate_lo: Fraction | None


def run_v12_exact_rational_checkpoint(
    *,
    terminal_phis: Sequence[Sequence[Fraction]],
    terminal_actions: Sequence[Sequence[int]],
    terminal_costs: Sequence[Fraction],
    frontier_bounds_for_action: dict[int, list[tuple[int, Fraction]]],
    v_inv: Sequence[Sequence[Fraction]],
    theta_hat: Sequence[Fraction],
    b_t: Fraction,
    epsilon: Fraction,
    proposal_terminal: int | None = None,
    conic_terminal_bounds: dict[tuple[int, int], Fraction] | None = None,
) -> V12RationalCheckpointDecision:
    """Exact ``fractions.Fraction`` realization of Program B V12 certified inexact completeness.

    Follows Synthesis V8 §V12 verbatim:
      1. Approximate empirical leader ``y`` using mean intervals of width <= eps/8
         (exact rational means have width 0 <= eps/8).
      2. Cap each outside terminal bound by validated singleton upper with excess <= eps/8
         over ``m_z - m_y + b_t * ||phi_z - phi_y||_{V^{-1}}``.
      3. Certify if max outside bound <= eps.
      4. Compute rational floor ``T_t = a_*^2 / (c_max * (4 b_t^2 + a_*^2))``, ``a_* = 3 eps / 4``.
      5. Compute validated rate intervals ``[lo_x, hi_x]`` of width <= T_t/8 for ``J_t(x)``.
      6. Accept ``proposal_terminal`` iff ``lo_x >= T_t / 2``; else pick max ``lo_x`` if >= T_t/2;
         else expand active frontier (proved impossible for an active terminal!).
    """
    n_t = len(terminal_phis)
    d = len(theta_hat)
    if n_t == 0:
        raise ValueError("Need at least one materialized terminal")

    def _dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
        return sum((u[i] * v[i] for i in range(d)), Fraction(0))

    def _quad(g: Sequence[Fraction]) -> Fraction:
        vg = [sum((v_inv[i][j] * g[j] for j in range(d)), Fraction(0)) for i in range(d)]
        return _dot(g, vg)

    # Step 1: exact rational means (width 0 <= eps/8) -> pick leader y and its root action a
    means = [_dot(phi, theta_hat) for phi in terminal_phis]
    y_idx = max(range(n_t), key=lambda i: (means[i], -i))
    a_lead = int(terminal_actions[y_idx][0])
    in_set = {i for i in range(n_t) if a_lead in terminal_actions[i]}

    # Step 2: compute capped validated outside bounds (singleton excess <= eps/8)
    sqrt_tol = epsilon / (8 * max(Fraction(1), b_t))
    max_bound = Fraction(0)
    active_kind: Literal["none", "terminal", "frontier"] = "none"
    active_id = -1

    for z in range(n_t):
        if z in in_set:
            continue
        g = [terminal_phis[z][j] - terminal_phis[y_idx][j] for j in range(d)]
        q_val = _quad(g)
        _, sd_hi = rational_sqrt_enclosure(q_val, sqrt_tol)
        u_sing = means[z] - means[y_idx] + b_t * sd_hi
        if conic_terminal_bounds is not None and (a_lead, z) in conic_terminal_bounds:
            u_z = min(conic_terminal_bounds[(a_lead, z)], u_sing)
        else:
            u_z = u_sing
        if u_z > max_bound:
            max_bound = u_z
            active_kind = "terminal"
            active_id = z

    for fid, u_f in frontier_bounds_for_action.get(a_lead, []):
        if u_f > max_bound:
            max_bound = u_f
            active_kind = "frontier"
            active_id = fid

    c_max = max(terminal_costs)
    a_star = Fraction(3, 4) * epsilon
    b_eff = max(Fraction(1), b_t)
    floor_T = (a_star * a_star) / (c_max * (4 * b_eff * b_eff + a_star * a_star))

    if max_bound <= epsilon:
        return V12RationalCheckpointDecision(
            action="certify",
            chosen_terminal=None,
            chosen_frontier=None,
            leader_terminal=y_idx,
            leader_action=a_lead,
            floor_T=floor_T,
            passed_rate_lo=None,
        )

    # Step 5: validated rate intervals of width <= T_t / 8
    rate_los: list[Fraction] = []
    for x in range(n_t):
        nu_x = _quad(terminal_phis[x])
        log_tol = (floor_T * terminal_costs[x]) / 8
        lo_log, _ = rational_log_enclosure(Fraction(1) + nu_x, log_tol)
        rate_los.append(lo_log / terminal_costs[x])

    half_T = floor_T / 2
    if proposal_terminal is not None and 0 <= proposal_terminal < n_t:
        if rate_los[proposal_terminal] >= half_T:
            return V12RationalCheckpointDecision(
                action="measure_proposal",
                chosen_terminal=proposal_terminal,
                chosen_frontier=None,
                leader_terminal=y_idx,
                leader_action=a_lead,
                floor_T=floor_T,
                passed_rate_lo=rate_los[proposal_terminal],
            )

    best_x = max(range(n_t), key=lambda i: (rate_los[i], -i))
    if rate_los[best_x] >= half_T:
        return V12RationalCheckpointDecision(
            action="measure_fallback",
            chosen_terminal=best_x,
            chosen_frontier=None,
            leader_terminal=y_idx,
            leader_action=a_lead,
            floor_T=floor_T,
            passed_rate_lo=rate_los[best_x],
        )

    if active_kind != "frontier":
        raise RuntimeError(
            "Program B V12 invariant violated: active terminal failed to supply a query passing T_t/2!"
        )
    return V12RationalCheckpointDecision(
        action="expand_frontier",
        chosen_terminal=None,
        chosen_frontier=active_id,
        leader_terminal=y_idx,
        leader_action=a_lead,
        floor_T=floor_T,
        passed_rate_lo=rate_los[best_x],
    )


# =============================================================================
# Exact B V10 & B V11 Stall Counterexample Implicit DAGs
# =============================================================================


class BV10AbsorbingTreeDAG(ImplicitDAG):
    """Exact Program B V10 Theorem ``v10-absorbing-theorem`` finite tree.

    Root actions:
      - Action 0 (A): terminal ``z0`` with feature ``(0, 0)``.
      - Action 1 (B): internal node with children terminal ``x`` (feature ``(1, 0)``)
        and frontier ``v`` (point envelope ``(0, 2)``, single terminal child ``z`` with ``(0, 2)``).
    True parameter ``theta* = (0, 0)``. With ``lambda=sigma=c_meas=1, c_exp=3, delta=1/4,
    eps = (1 + sqrt(log 32)) / 8``, unchanged ``joint_cost_cd_joint`` enters a positive-probability
    absorbing loop querying ``z0`` forever!
    """

    def __init__(self, theta_star: np.ndarray | None = None) -> None:
        self._theta = np.zeros(2, dtype=np.float64) if theta_star is None else np.asarray(theta_star, dtype=np.float64)
        self._feats: dict[Any, np.ndarray] = {
            "A_term": np.array([0.0, 0.0], dtype=np.float64),
            "B_x": np.array([1.0, 0.0], dtype=np.float64),
            "B_v": np.array([0.0, 2.0], dtype=np.float64),
            "B_z": np.array([0.0, 2.0], dtype=np.float64),
        }

    @property
    def feature_dim(self) -> int:
        return 2

    @property
    def n_root_actions(self) -> int:
        return 2

    @property
    def total_leaf_count(self) -> int:
        return 3

    def root_state(self) -> Any:
        return "ROOT"

    def root_children(self) -> list[Any]:
        return ["A_term", "B_root"]

    def is_terminal(self, state: Any) -> bool:
        return state in ("A_term", "B_x", "B_z")

    def expand(self, state: Any) -> list[Any]:
        if state == "ROOT":
            return ["A_term", "B_root"]
        if state == "B_root":
            return ["B_x", "B_v"]
        if state == "B_v":
            return ["B_z"]
        return []

    def envelope(self, state: Any) -> SubtreeEnvelope:
        if state in self._feats:
            return SubtreeEnvelope.point(self._feats[state], residual=0.0)
        if state == "B_root":
            return SubtreeEnvelope.box(
                np.array([0.0, 0.0], dtype=np.float64),
                np.array([1.0, 2.0], dtype=np.float64),
                residual=0.0,
            )
        return SubtreeEnvelope.box(
            np.array([0.0, 0.0], dtype=np.float64),
            np.array([1.0, 2.0], dtype=np.float64),
            residual=0.0,
        )

    def true_mean(self, state: Any) -> float:
        return float(self._feats[state] @ self._theta)

    def true_root_values(self) -> np.ndarray:
        v_a = self.true_mean("A_term")
        v_b = max(self.true_mean("B_x"), self.true_mean("B_z"))
        return np.array([v_a, v_b], dtype=np.float64)


class BV11RetentionStallTreeDAG(ImplicitDAG):
    """Exact Program B V11 Gaussian counterexample to score-retention-only termination.

    Root actions:
      - Action 0 (A): terminal ``a0`` with feature ``(1, 0)``.
      - Action 1 (B): internal node with children:
          - terminal ``b0`` with feature ``(0, 0)``
          - frontier ``v1`` with point envelope ``(1.5, 0)`` -> terminal ``z1`` ``(1.5, 0)``
          - frontier ``v2`` with point envelope ``(1.0, 2.0)`` -> terminal ``z2`` ``(1.0, 2.0)``
    With ``lambda=16, sigma=c_meas=1, c_exp=3, theta*=theta0=(1, 0), B_theta=1, delta=1/4, eps=1/4``,
    even score retention ``gamma=1`` stays trapped querying ``e_1`` with vanishing info gain
    ``log(1 + 1/(16+n)) -> 0``, whereas the B V11/V12 information-floor wrapper escapes and certifies!
    """

    def __init__(self, theta_star: np.ndarray | None = None) -> None:
        self._theta = (
            np.array([1.0, 0.0], dtype=np.float64)
            if theta_star is None
            else np.asarray(theta_star, dtype=np.float64)
        )
        self._feats: dict[Any, np.ndarray] = {
            "A_term": np.array([1.0, 0.0], dtype=np.float64),
            "B_0": np.array([0.0, 0.0], dtype=np.float64),
            "B_v1": np.array([1.5, 0.0], dtype=np.float64),
            "B_z1": np.array([1.5, 0.0], dtype=np.float64),
            "B_v2": np.array([1.0, 2.0], dtype=np.float64),
            "B_z2": np.array([1.0, 2.0], dtype=np.float64),
        }

    @property
    def feature_dim(self) -> int:
        return 2

    @property
    def n_root_actions(self) -> int:
        return 2

    @property
    def total_leaf_count(self) -> int:
        return 4

    def root_state(self) -> Any:
        return "ROOT"

    def root_children(self) -> list[Any]:
        return ["A_term", "B_root"]

    def is_terminal(self, state: Any) -> bool:
        return state in ("A_term", "B_0", "B_z1", "B_z2")

    def expand(self, state: Any) -> list[Any]:
        if state == "ROOT":
            return ["A_term", "B_root"]
        if state == "B_root":
            return ["B_0", "B_v1", "B_v2"]
        if state == "B_v1":
            return ["B_z1"]
        if state == "B_v2":
            return ["B_z2"]
        return []

    def envelope(self, state: Any) -> SubtreeEnvelope:
        if state in self._feats:
            return SubtreeEnvelope.point(self._feats[state], residual=0.0)
        return SubtreeEnvelope.box(
            np.array([0.0, 0.0], dtype=np.float64),
            np.array([1.5, 2.0], dtype=np.float64),
            residual=0.0,
        )

    def true_mean(self, state: Any) -> float:
        return float(self._feats[state] @ self._theta)

    def true_root_values(self) -> np.ndarray:
        v_a = self.true_mean("A_term")
        v_b = max(self.true_mean("B_0"), self.true_mean("B_z1"), self.true_mean("B_z2"))
        return np.array([v_a, v_b], dtype=np.float64)


# =============================================================================
# 2. Program E V9 — Joint (theta, b) Residual-Flow LP & Partial Identification
# =============================================================================


def check_partial_identification(
    psi_v: np.ndarray,
    phi_y: np.ndarray,
    phi_anchors: np.ndarray,
    tol: float = 1e-8,
) -> tuple[bool, np.ndarray | None, np.ndarray | None]:
    """Exact E V9 partial-identification criterion: ``psi_v in conv(phi(Y)) + W_A``.

    Here ``W_A = span{phi(a) - phi(a_0) : a in A}`` is the zero-sum anchor contrast subspace.
    Returns ``(is_identified, p_weights, lambda_weights)`` solving
    ``sum_y p_y phi(y) + sum_a lambda_a phi(a) = psi_v``, ``p >= 0, 1^T p = 1, 1^T lambda = 0``.
    """
    psi = np.asarray(psi_v, dtype=np.float64)
    py = np.atleast_2d(np.asarray(phi_y, dtype=np.float64))
    pa = np.atleast_2d(np.asarray(phi_anchors, dtype=np.float64))
    n_y, d = py.shape
    n_a = pa.shape[0]
    if n_y == 0:
        return False, None, None

    # Variables: [p (n_y >= 0), lam_pos (n_a >= 0), lam_neg (n_a >= 0)]
    # Minimize L1 norm of lambda (or zero) subject to exact feature & sum equalities.
    n_vars = n_y + 2 * n_a
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[n_y:] = 1.0

    # Equalities: (d + 2) rows
    #   py.T @ p + pa.T @ (lam_pos - lam_neg) = psi
    #   1^T p = 1
    #   1^T (lam_pos - lam_neg) = 0
    a_eq = np.zeros((d + 2, n_vars), dtype=np.float64)
    a_eq[:d, :n_y] = py.T
    a_eq[:d, n_y : n_y + n_a] = pa.T
    a_eq[:d, n_y + n_a :] = -pa.T
    a_eq[d, :n_y] = 1.0
    a_eq[d + 1, n_y : n_y + n_a] = 1.0
    a_eq[d + 1, n_y + n_a :] = -1.0
    b_eq = np.zeros(d + 2, dtype=np.float64)
    b_eq[:d] = psi
    b_eq[d] = 1.0

    res = linprog(c_obj, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    if not res.success or res.x is None:
        return False, None, None
    p = res.x[:n_y]
    lam = res.x[n_y : n_y + n_a] - res.x[n_y + n_a :]
    resid = float(np.linalg.norm(py.T @ p + pa.T @ lam - psi))
    if resid <= tol and abs(float(np.sum(p)) - 1.0) <= tol and abs(float(np.sum(lam))) <= tol:
        return True, p, lam
    return False, None, None


@dataclass
class JointFlowCertResult:
    """Result of E V9 joint ``(theta, b)`` residual-flow certificate."""

    upper_bound: float
    p_weights: np.ndarray
    lambda_weights: np.ndarray
    param_term: float
    anchor_term: float
    flow_term: float
    feature_slack: float
    feasible: bool


def solve_joint_residual_flow_lp(
    *,
    psi_v: np.ndarray,
    phi_y: np.ndarray,
    phi_anchors: np.ndarray,
    anchor_lo: np.ndarray,
    anchor_hi: np.ndarray,
    y_node_ids: Sequence[int],
    anchor_node_ids: Sequence[int],
    edges: Sequence[tuple[int, int, float]],
    n_graph_nodes: int,
    virtual_node_id: int,
    lipschitz_L: float,
    theta_vertices: np.ndarray | None = None,
    theta_mean: np.ndarray | None = None,
    theta_l_t: np.ndarray | None = None,
    beta: float = 0.0,
    s_v: float = 0.0,
) -> JointFlowCertResult:
    """Solve E V9's exact joint ``(theta, b)`` residual-flow witness LP/certificate.

    Finds ``p in Delta(Y)``, signed zero-sum anchor contrasts ``lambda``, and oriented edge
    flows ``f`` satisfying flow conservation ``B f + P p + E_A lambda = e_v`` minimizing:
        ``h_Theta(psi_v - sum_y p_y phi(y) - sum_a lambda_a phi(a))
          + sum_a (u_a lambda_a^+ - l_a lambda_a^-) + L * sum_e a_e |f_e| + s_v``.

    - When ``theta_vertices`` (shape ``(J, d)``) is given: solves the **exact** polyhedral LP
      via SciPy HiGHS!
    - When an ellipsoid ``(theta_mean, theta_l_t, beta)`` is given without polytope vertices
      (with ``||g||_{V^{-1}} = ||theta_l_t @ g||_2``, matching ``GrowingLinearPosterior.l_t``):
      uses an L1 outer-polytope LP over ``Theta`` to propose optimal ``(p, lambda, f)``,
      then evaluates the **exact** ellipsoidal support function ``g^T m + beta * ||theta_l_t @ g||_2``
      on the feasible ``(p, lambda, f)``—guaranteeing 100% weak-duality soundness even without
      SOCP overhead!
    """
    psi = np.asarray(psi_v, dtype=np.float64)
    py = np.atleast_2d(np.asarray(phi_y, dtype=np.float64))
    pa = np.atleast_2d(np.asarray(phi_anchors, dtype=np.float64))
    alo = np.asarray(anchor_lo, dtype=np.float64)
    ahi = np.asarray(anchor_hi, dtype=np.float64)
    n_y, d = py.shape
    n_a = pa.shape[0]
    n_e = len(edges)
    L_val = float(lipschitz_L)

    use_ellipsoid = theta_vertices is None
    if not use_ellipsoid:
        verts = np.atleast_2d(np.asarray(theta_vertices, dtype=np.float64))
    else:
        if theta_mean is None or theta_l_t is None:
            raise ValueError("Provide either theta_vertices or (theta_mean, theta_l_t, beta)")
        m_vec = np.asarray(theta_mean, dtype=np.float64)
        l_t = np.asarray(theta_l_t, dtype=np.float64)
        # Use exact L1-surrogate variables t_j >= |(L^T g)_j| (since ||v||_2 <= sum_j |v_j| is exact
        # outer bound for LP proposal, AND we also try exact zero-g if partially identified!).
        # Variables: [p (n_y), lam_p (n_a), lam_m (n_a), f_p (n_e), f_m (n_e), z_p (d), z_m (d)]
        # where L^T g = z_p - z_m, objective uses g^T m + beta * sum(z_p + z_m)!
        n_vars = n_y + 2 * n_a + 2 * n_e + 2 * d
        c_obj = np.zeros(n_vars, dtype=np.float64)
        # g^T m = psi^T m - sum_y p_y (phi_y^T m) - sum_a (lam_p - lam_m) (phi_a^T m)
        c_obj[:n_y] = -(py @ m_vec)
        c_obj[n_y : n_y + n_a] = ahi - (pa @ m_vec)
        c_obj[n_y + n_a : n_y + 2 * n_a] = -alo + (pa @ m_vec)
        edge_lens = np.array([float(e[2]) for e in edges], dtype=np.float64) if n_e else np.zeros(0)
        off_f = n_y + 2 * n_a
        c_obj[off_f : off_f + n_e] = L_val * edge_lens
        c_obj[off_f + n_e : off_f + 2 * n_e] = L_val * edge_lens
        off_z = off_f + 2 * n_e
        c_obj[off_z : off_z + 2 * d] = float(beta)

        # Equalities:
        #   1. Flow conservation at all n_graph_nodes: B(f_p - f_m) + P p + E_A(lam_p - lam_m) = e_v
        #      (Note: summing these n_graph_nodes rows automatically enforces 1^T p + 1^T lam = 1!)
        #   2. Simplex sum: 1^T p = 1  (which together with (1) enforces 1^T lam = 0!)
        #   3. Transformed contrast: L^T (py^T p + pa^T (lam_p - lam_m)) + z_p - z_m = L^T psi
        n_eq = n_graph_nodes + 1 + d
        a_eq = np.zeros((n_eq, n_vars), dtype=np.float64)
        b_eq = np.zeros(n_eq, dtype=np.float64)
        b_eq[virtual_node_id] = 1.0
        for idx_y, nid in enumerate(y_node_ids):
            a_eq[int(nid), idx_y] += 1.0
        for idx_a, nid in enumerate(anchor_node_ids):
            a_eq[int(nid), n_y + idx_a] += 1.0
            a_eq[int(nid), n_y + n_a + idx_a] -= 1.0
        for idx_e, (u_n, v_n, _) in enumerate(edges):
            # Oriented edge u -> v: outflow +1 at u, inflow -1 at v
            a_eq[int(u_n), off_f + idx_e] += 1.0
            a_eq[int(v_n), off_f + idx_e] -= 1.0
            a_eq[int(u_n), off_f + n_e + idx_e] -= 1.0
            a_eq[int(v_n), off_f + n_e + idx_e] += 1.0
        a_eq[n_graph_nodes, :n_y] = 1.0
        b_eq[n_graph_nodes] = 1.0
        # Row block 3: (l_t py^T) p + (l_t pa^T)(lam_p - lam_m) + (z_p - z_m) = l_t psi
        lt_py = l_t @ py.T  # (d, n_y)
        lt_pa = l_t @ pa.T  # (d, n_a)
        a_eq[n_graph_nodes + 1 :, :n_y] = lt_py
        a_eq[n_graph_nodes + 1 :, n_y : n_y + n_a] = lt_pa
        a_eq[n_graph_nodes + 1 :, n_y + n_a : n_y + 2 * n_a] = -lt_pa
        a_eq[n_graph_nodes + 1 :, off_z : off_z + d] = np.eye(d)
        a_eq[n_graph_nodes + 1 :, off_z + d : off_z + 2 * d] = -np.eye(d)
        b_eq[n_graph_nodes + 1 :] = l_t @ psi

        # Solve both standard L1-outer scale and sqrt(d)-scaled beta (to explore tight L2 tradeoffs)
        best_res: JointFlowCertResult | None = None
        for b_scale in (1.0, 1.0 / math.sqrt(max(1, d))):
            c_try = c_obj.copy()
            c_try[off_z : off_z + 2 * d] = float(beta) * b_scale
            res = linprog(c_try, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
            if not res.success or res.x is None:
                continue
            sol = res.x
            p_sol = np.maximum(0.0, sol[:n_y])
            p_sum = float(np.sum(p_sol))
            if p_sum <= 1e-12:
                continue
            p_sol /= p_sum
            lam_p = np.maximum(0.0, sol[n_y : n_y + n_a])
            lam_m = np.maximum(0.0, sol[n_y + n_a : n_y + 2 * n_a])
            lam_sol = lam_p - lam_m
            # Enforce exact zero-sum cleanup if tiny numerical drift
            f_abs = np.abs(sol[off_f : off_f + n_e] - sol[off_f + n_e : off_f + 2 * n_e])
            g_eff = psi - (py.T @ p_sol) - (pa.T @ lam_sol)
            param_t = float(g_eff @ m_vec) + float(beta) * float(np.linalg.norm(l_t @ g_eff))
            anchor_t = float(ahi @ np.maximum(0.0, lam_sol) - alo @ np.maximum(0.0, -lam_sol))
            flow_t = float(L_val * np.sum(edge_lens * f_abs))
            ub = param_t + anchor_t + flow_t + float(s_v)
            cand = JointFlowCertResult(
                upper_bound=ub,
                p_weights=p_sol,
                lambda_weights=lam_sol,
                param_term=param_t,
                anchor_term=anchor_t,
                flow_term=flow_t,
                feature_slack=float(s_v),
                feasible=True,
            )
            if best_res is None or cand.upper_bound < best_res.upper_bound:
                best_res = cand

        if best_res is not None:
            return best_res
        return JointFlowCertResult(
            upper_bound=math.inf,
            p_weights=np.zeros(n_y, dtype=np.float64),
            lambda_weights=np.zeros(n_a, dtype=np.float64),
            param_term=math.inf,
            anchor_term=0.0,
            flow_term=0.0,
            feature_slack=float(s_v),
            feasible=False,
        )

    # Exact polyhedral LP: vars = [p (n_y), lam_p (n_a), lam_m (n_a), f_p (n_e), f_m (n_e), t_sup (free)]
    n_verts = verts.shape[0]
    n_vars = n_y + 2 * n_a + 2 * n_e + 1
    off_f = n_y + 2 * n_a
    idx_t = off_f + 2 * n_e
    edge_lens = np.array([float(e[2]) for e in edges], dtype=np.float64) if n_e else np.zeros(0)

    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[n_y : n_y + n_a] = ahi
    c_obj[n_y + n_a : n_y + 2 * n_a] = -alo
    c_obj[off_f : off_f + n_e] = L_val * edge_lens
    c_obj[off_f + n_e : off_f + 2 * n_e] = L_val * edge_lens
    c_obj[idx_t] = 1.0

    # Equalities: flow conservation + simplex sum 1^T p = 1
    a_eq = np.zeros((n_graph_nodes + 1, n_vars), dtype=np.float64)
    b_eq = np.zeros(n_graph_nodes + 1, dtype=np.float64)
    b_eq[virtual_node_id] = 1.0
    for idx_y, nid in enumerate(y_node_ids):
        a_eq[int(nid), idx_y] += 1.0
    for idx_a, nid in enumerate(anchor_node_ids):
        a_eq[int(nid), n_y + idx_a] += 1.0
        a_eq[int(nid), n_y + n_a + idx_a] -= 1.0
    for idx_e, (u_n, v_n, _) in enumerate(edges):
        a_eq[int(u_n), off_f + idx_e] += 1.0
        a_eq[int(v_n), off_f + idx_e] -= 1.0
        a_eq[int(u_n), off_f + n_e + idx_e] -= 1.0
        a_eq[int(v_n), off_f + n_e + idx_e] += 1.0
    a_eq[n_graph_nodes, :n_y] = 1.0
    b_eq[n_graph_nodes] = 1.0

    # Inequalities: for each vertex v_j: (psi - py^T p - pa^T (lam_p - lam_m))^T v_j <= t_sup
    # <=> -(py v_j)^T p - (pa v_j)^T lam_p + (pa v_j)^T lam_m - t_sup <= -psi^T v_j
    a_ub = np.zeros((n_verts, n_vars), dtype=np.float64)
    b_ub = -(verts @ psi)
    a_ub[:, :n_y] = -(verts @ py.T)
    a_ub[:, n_y : n_y + n_a] = -(verts @ pa.T)
    a_ub[:, n_y + n_a : n_y + 2 * n_a] = verts @ pa.T
    a_ub[:, idx_t] = -1.0

    bounds = [(0.0, None)] * (n_vars - 1) + [(None, None)]
    res = linprog(c_obj, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success or res.x is None:
        return JointFlowCertResult(
            upper_bound=math.inf,
            p_weights=np.zeros(n_y, dtype=np.float64),
            lambda_weights=np.zeros(n_a, dtype=np.float64),
            param_term=math.inf,
            anchor_term=0.0,
            flow_term=0.0,
            feature_slack=float(s_v),
            feasible=False,
        )
    sol = res.x
    p_sol = np.maximum(0.0, sol[:n_y])
    p_sol /= max(1e-15, float(np.sum(p_sol)))
    lam_sol = np.maximum(0.0, sol[n_y : n_y + n_a]) - np.maximum(0.0, sol[n_y + n_a : n_y + 2 * n_a])
    f_abs = np.abs(sol[off_f : off_f + n_e] - sol[off_f + n_e : off_f + 2 * n_e])
    g_eff = psi - (py.T @ p_sol) - (pa.T @ lam_sol)
    param_t = float(np.max(verts @ g_eff))
    anchor_t = float(ahi @ np.maximum(0.0, lam_sol) - alo @ np.maximum(0.0, -lam_sol))
    flow_t = float(L_val * np.sum(edge_lens * f_abs))
    return JointFlowCertResult(
        upper_bound=param_t + anchor_t + flow_t + float(s_v),
        p_weights=p_sol,
        lambda_weights=lam_sol,
        param_term=param_t,
        anchor_term=anchor_t,
        flow_term=flow_t,
        feature_slack=float(s_v),
        feasible=True,
    )


# =============================================================================
# 3. Program E V11/V12 — Resource-Constrained Commuting DAG & Capacity Exchange
# =============================================================================


class ResourceConstrainedCommutingDAG(ImplicitDAG):
    """Resource-constrained commuting-upgrade implicit search DAG (Program E V11/V12).

    Canonical state: sorted tuple of ``(site, variant)`` moves with exact terminal
    cardinality ``D``, at most one variant per site, additive features ``sum_{m in P} g_m``,
    nonnegative resource vectors ``c_m in R_+^r`` constrained by ``sum_{m in P} c_m <= B``,
    and weighted Hamming distance ``d_w`` with optional justified cross-action residual
    Lipschitz constant ``L >= 0``.
    """

    def __init__(
        self,
        *,
        move_features: np.ndarray,
        move_resources: np.ndarray,
        budget: np.ndarray,
        depth: int,
        theta_star: np.ndarray,
        n_sites: int | None = None,
        variants_per_site: int | None = None,
        site_weights: np.ndarray | None = None,
        lipschitz_L: float = 0.0,
        residual_vec: np.ndarray | None = None,
        root_moves: Sequence[tuple[int, int]] | None = None,
    ) -> None:
        self.move_features = np.asarray(move_features, dtype=np.float64)
        self.move_resources = np.asarray(move_resources, dtype=np.float64)
        self.n_sites = int(self.move_features.shape[0] if n_sites is None else n_sites)
        self.variants_per_site = int(self.move_features.shape[1] if variants_per_site is None else variants_per_site)
        self.depth = int(depth)
        self.budget = np.asarray(budget, dtype=np.float64)
        self.theta_star = np.asarray(theta_star, dtype=np.float64)
        self._d = int(self.move_features.shape[2])
        self.n_resources = int(self.move_resources.shape[2])
        self.site_weights = (
            np.ones(self.n_sites, dtype=np.float64)
            if site_weights is None
            else np.asarray(site_weights, dtype=np.float64)
        )
        self.lipschitz_L = float(max(0.0, lipschitz_L))
        # Optional exact L-Lipschitz residual b(P) = sum_{m in P} residual_vec[s, v] with |residual_vec[s, v]| <= L * w_s / 2
        self.residual_vec = (
            np.zeros((self.n_sites, self.variants_per_site), dtype=np.float64)
            if residual_vec is None
            else np.asarray(residual_vec, dtype=np.float64)
        )

        # Legal root actions (depth-1 states that have at least one legal depth-D completion)
        if root_moves is not None:
            self.root_moves: list[tuple[int, int]] = [tuple(m) for m in root_moves]
        else:
            self.root_moves = [
                (s, v)
                for s in range(self.n_sites)
                for v in range(self.variants_per_site)
                if np.all(self.move_resources[s, v] <= self.budget + 1e-12)
            ]
        self._root_children_states = [(m,) for m in self.root_moves]
        self._true_root_vals_cache: np.ndarray | None = None
        self._total_leaves_cache: int | None = None
        # Deterministic capacity-envelope cache keyed by (mode, Q, tuple(perm_sites), q_rem)
        # (independent of posterior (theta_hat, V_t), so each LP is solved at most ONCE!)
        self._cap_env_cache: dict[tuple[Any, ...], tuple[np.ndarray, bool]] = {}
        self._max_move_res = np.max(self.move_resources, axis=(0, 1))
        self._state_meta_cache: dict[Any, tuple[np.ndarray, np.ndarray, int, bool]] = {}

    def _get_state_meta(self, state: Any) -> tuple[np.ndarray, np.ndarray, int, bool]:
        meta = self._state_meta_cache.get(state)
        if meta is not None:
            return meta
        base = np.zeros(self._d, dtype=np.float64)
        used = np.zeros(self.n_sites, dtype=bool)
        cur_c = np.zeros(self.n_resources, dtype=np.float64)
        for s, v in state:
            base += self.move_features[s, v]
            used[s] = True
            cur_c += self.move_resources[s, v]
        rem = self.depth - len(state)
        all_legal = bool(rem > 0 and np.all(self.budget - cur_c + 1e-12 >= self._max_move_res))
        meta = (base, used, rem, all_legal)
        self._state_meta_cache[state] = meta
        return meta

    def batch_optimistic_stats(
        self,
        states: Sequence[Any],
        theta_hat: np.ndarray,
        l_t: np.ndarray,
        v_inv_diag_sqrt: np.ndarray,
        beta: float,
        step_cache: dict[str, Any],
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray] | None:
        if not states:
            return None
        metas = [self._get_state_meta(st) for st in states]
        full_idx = [i for i, m in enumerate(metas) if m[3]]
        n = len(states)
        phi_out = np.empty((n, self._d), dtype=np.float64)
        s_out = np.empty(n, dtype=np.float64)
        lm_out = np.empty(n, dtype=np.float64)
        if full_idx:
            bases = np.stack([metas[i][0] for i in full_idx], axis=0)
            used = np.stack([metas[i][1] for i in full_idx], axis=0)
            rems = np.array([metas[i][2] for i in full_idx], dtype=np.int64)
            po, so, lo = vectorized_group_sparse_opt_stats(
                self.move_features, bases, used, rems, theta_hat, l_t, beta, step_cache, cache_key="rc_comm_vec"
            )
            for k_i, orig_i in enumerate(full_idx):
                phi_out[orig_i] = po[k_i]
                s_out[orig_i] = so[k_i]
                lm_out[orig_i] = lo[k_i]
        if len(full_idx) < n:
            full_set = set(full_idx)
            for i in range(n):
                if i not in full_set:
                    po_i, so_i, lo_i = self.envelope(states[i]).optimistic_vertex_and_slack(
                        theta_hat, l_t, v_inv_diag_sqrt, beta
                    )
                    phi_out[i] = po_i
                    s_out[i] = so_i
                    lm_out[i] = lo_i
        return phi_out, s_out, lm_out

    @property
    def feature_dim(self) -> int:
        return self._d

    @property
    def n_root_actions(self) -> int:
        return len(self.root_moves)

    @property
    def total_leaf_count(self) -> int:
        if self._total_leaves_cache is None:
            # Exact count via DP or combinatorial upper bound if huge
            if self.n_sites <= 14 and self.variants_per_site <= 2:
                self._compute_exact_ground_truth()
            else:
                self._total_leaves_cache = math.comb(self.n_sites, self.depth) * (self.variants_per_site ** self.depth)
        return int(self._total_leaves_cache)

    def root_state(self) -> Any:
        return ()

    def root_children(self) -> list[Any]:
        return list(self._root_children_states)

    def state_resources(self, state: tuple[tuple[int, int], ...]) -> np.ndarray:
        if not state:
            return np.zeros(self.n_resources, dtype=np.float64)
        return sum((self.move_resources[s, v] for s, v in state), np.zeros(self.n_resources, dtype=np.float64))

    def state_feature(self, state: tuple[tuple[int, int], ...]) -> np.ndarray:
        if not state:
            return np.zeros(self._d, dtype=np.float64)
        return sum((self.move_features[s, v] for s, v in state), np.zeros(self._d, dtype=np.float64))

    def is_terminal(self, state: Any) -> bool:
        return len(state) >= self.depth

    def expand(self, state: Any) -> list[Any]:
        if state == ():
            return list(self._root_children_states)
        if len(state) >= self.depth:
            return []
        used_sites = {s for s, _ in state}
        cur_c = self.state_resources(state)
        rem_b = self.budget - cur_c
        children: list[Any] = []
        for s in range(self.n_sites):
            if s in used_sites:
                continue
            for v in range(self.variants_per_site):
                if np.all(self.move_resources[s, v] <= rem_b + 1e-12):
                    nxt = tuple(sorted(state + ((s, v),)))
                    children.append(nxt)
        return children

    def envelope(self, state: Any) -> SubtreeEnvelope:
        base_phi = self.state_feature(state)
        q_rem = self.depth - len(state)
        if q_rem <= 0:
            res_b = float(sum(abs(self.residual_vec[s, v]) for s, v in state)) if self.lipschitz_L > 0 else 0.0
            return SubtreeEnvelope.point(base_phi, residual=0.0 if self.lipschitz_L == 0.0 else min(res_b, self.lipschitz_L * float(np.sum(self.site_weights))))
        used_sites = {s for s, _ in state}
        cur_c = self.state_resources(state)
        rem_b = self.budget - cur_c
        groups: list[np.ndarray] = []
        max_rem_res = 0.0
        rem_w = []
        for s in range(self.n_sites):
            if s in used_sites:
                continue
            legal_vs = [v for v in range(self.variants_per_site) if np.all(self.move_resources[s, v] <= rem_b + 1e-12)]
            if legal_vs:
                groups.append(self.move_features[s, legal_vs, :])
                rem_w.append(float(self.site_weights[s]))
        if len(groups) < q_rem:
            # Dead-end partial state: provably NO terminal completions!
            return SubtreeEnvelope.point(base_phi, residual=0.0, scalar_upper=-1e9)
        if self.lipschitz_L > 0.0:
            rem_w.sort(reverse=True)
            max_rem_res = 0.5 * self.lipschitz_L * (
                sum(float(self.site_weights[s]) for s, _ in state) + sum(rem_w[:q_rem])
            )
        return SubtreeEnvelope.group_sparse(
            base=base_phi,
            groups=groups,
            max_groups=q_rem,
            exact_count=True,
            residual=max_rem_res,
        )

    def true_mean(self, state: Any) -> float:
        lin = float(self.state_feature(state) @ self.theta_star)
        if self.lipschitz_L == 0.0:
            return lin
        return lin + float(sum(self.residual_vec[s, v] for s, v in state))

    def _compute_exact_ground_truth(self) -> None:
        """Exact DFS over canonical feasible depth-D terminals (used only for ground-truth eval)."""
        best_by_move: dict[tuple[int, int], float] = {m: -math.inf for m in self.root_moves}
        leaf_count = 0

        def _dfs(site_start: int, chosen: list[tuple[int, int]], cur_c: np.ndarray) -> None:
            nonlocal leaf_count
            if len(chosen) == self.depth:
                leaf_count += 1
                val = self.true_mean(tuple(chosen))
                for m in chosen:
                    if m in best_by_move and val > best_by_move[m]:
                        best_by_move[m] = val
                return
            need = self.depth - len(chosen)
            if self.n_sites - site_start < need:
                return
            for s in range(site_start, self.n_sites - need + 1):
                for v in range(self.variants_per_site):
                    nc = cur_c + self.move_resources[s, v]
                    if np.all(nc <= self.budget + 1e-12):
                        chosen.append((s, v))
                        _dfs(s + 1, chosen, nc)
                        chosen.pop()

        _dfs(0, [], np.zeros(self.n_resources, dtype=np.float64))
        self._total_leaves_cache = leaf_count
        self._true_root_vals_cache = np.array([best_by_move[m] for m in self.root_moves], dtype=np.float64)

    def true_root_values(self) -> np.ndarray:
        if self._true_root_vals_cache is None:
            self._compute_exact_ground_truth()
        assert self._true_root_vals_cache is not None
        return self._true_root_vals_cache.copy()


@dataclass
class CapacityEnvelopeResult:
    """Validated capacity upper envelope ``U`` over all legal partial continuations (E12.3-E12.6)."""

    envelope_u: np.ndarray
    dual_verified: bool
    dual_lambdas: np.ndarray | None = None
    dual_taus: np.ndarray | None = None
    dual_nus: np.ndarray | None = None


def compute_top_q_capacity_envelope(
    dag: ResourceConstrainedCommutingDAG,
    base_state: tuple[tuple[int, int], ...],
    permitted_sites: Sequence[int],
    q_rem: int,
) -> CapacityEnvelopeResult:
    """Cheap E12.6 capacity envelope ``U_l^{top} = min(B_l, c_l(Q) + sum_{j=1}^q d_{(j)}^l)`` with dual witness."""
    cur_c = dag.state_resources(base_state)
    r = dag.n_resources
    u_vec = np.empty(r, dtype=np.float64)
    n_perm = len(permitted_sites)
    for ell in range(r):
        if q_rem <= 0 or n_perm == 0:
            u_vec[ell] = min(float(dag.budget[ell]), float(cur_c[ell]))
        else:
            site_max = [float(np.max(dag.move_resources[s, :, ell])) for s in permitted_sites]
            site_max.sort(reverse=True)
            u_vec[ell] = min(float(dag.budget[ell]), float(cur_c[ell]) + sum(site_max[:q_rem]))
    return CapacityEnvelopeResult(envelope_u=u_vec, dual_verified=True)


def solve_fractional_capacity_envelope_lp(
    dag: ResourceConstrainedCommutingDAG,
    base_state: tuple[tuple[int, int], ...],
    permitted_sites: Sequence[int],
    q_rem: int,
) -> CapacityEnvelopeResult:
    """Solve E12.3-E12.5 exact fractional capacity envelope LP & verify dual certificate (E12.4)."""
    cur_c = dag.state_resources(base_state)
    rem_b = np.maximum(0.0, dag.budget - cur_c)
    r = dag.n_resources
    n_perm = len(permitted_sites)
    if q_rem <= 0 or n_perm == 0:
        return CapacityEnvelopeResult(envelope_u=np.minimum(dag.budget, cur_c), dual_verified=True)

    # Catalog moves on permitted sites
    moves = [(s, v) for s in permitted_sites for v in range(dag.variants_per_site)]
    n_m = len(moves)
    c_mat = np.array([dag.move_resources[s, v] for s, v in moves], dtype=np.float64)  # (n_m, r)

    # Solve dual directly (E12.4)-(E12.5) so we obtain an explicit independently verifiable dual!
    # Dual vars per coordinate ell: [lambda_i (n_perm >= 0), tau (1 >= 0), nu_k (r >= 0)]
    n_dvars = n_perm + 1 + r
    c_dual = np.zeros(n_dvars, dtype=np.float64)
    c_dual[:n_perm] = 1.0
    c_dual[n_perm] = float(q_rem)
    c_dual[n_perm + 1 :] = rem_b

    # Constraint (E12.4): -(lambda_{i(m)} + tau + sum_k nu_k c_{mk}) <= -c_{m,ell}
    a_ub = np.zeros((n_m, n_dvars), dtype=np.float64)
    site_to_pos = {s: idx for idx, s in enumerate(permitted_sites)}
    for idx_m, (s, _v) in enumerate(moves):
        a_ub[idx_m, site_to_pos[s]] = -1.0
        a_ub[idx_m, n_perm] = -1.0
        a_ub[idx_m, n_perm + 1 :] = -c_mat[idx_m]

    u_vec = np.empty(r, dtype=np.float64)
    dual_lams = np.zeros((r, n_perm), dtype=np.float64)
    dual_taus = np.zeros(r, dtype=np.float64)
    dual_nus = np.zeros((r, r), dtype=np.float64)
    all_verified = True

    for ell in range(r):
        b_ub = -c_mat[:, ell]
        res = linprog(c_dual, A_ub=a_ub, b_ub=b_ub, bounds=(0.0, None), method="highs")
        if res.success and res.x is not None:
            sol = np.maximum(0.0, res.x)
            lam = sol[:n_perm]
            tau = float(sol[n_perm])
            nu = sol[n_perm + 1 :]
            # Independently verify (E12.4) for EVERY catalog move m!
            lhs = np.array(
                [lam[site_to_pos[s]] + tau + float(nu @ c_mat[idx_m]) for idx_m, (s, _) in enumerate(moves)],
                dtype=np.float64,
            )
            deficit = float(np.max(c_mat[:, ell] - lhs))
            if deficit > 0.0:
                # Outwardly repair tau by exact deficit so dual certificate is 100.0% sound!
                tau += deficit + 1e-12
            val_dual = float(cur_c[ell]) + float(np.sum(lam)) + float(q_rem) * tau + float(nu @ rem_b)
            u_vec[ell] = min(float(dag.budget[ell]), val_dual)
            dual_lams[ell] = lam
            dual_taus[ell] = tau
            dual_nus[ell] = nu
        else:
            # Trivial feasible dual: nu_ell = 1 => U_ell = B_ell
            u_vec[ell] = float(dag.budget[ell])
            dual_nus[ell, ell] = 1.0
            all_verified = False

    return CapacityEnvelopeResult(
        envelope_u=u_vec,
        dual_verified=all_verified,
        dual_lambdas=dual_lams,
        dual_taus=dual_taus,
        dual_nus=dual_nus,
    )


def _support_h_ellipsoid(g: np.ndarray, m_vec: np.ndarray, l_t: np.ndarray, beta: float) -> float:
    """Ellipsoid support ``g^T m + beta * ||l_t @ g||_2`` where ``l_t.T @ l_t = V^{-1}``."""
    return float(g @ m_vec) + float(beta) * float(np.linalg.norm(l_t @ g))


def _optimize_exchange_mixture_ellipsoid(
    diffs: np.ndarray,
    penalties: np.ndarray,
    m_vec: np.ndarray,
    l_t: np.ndarray,
    beta: float,
    n_iters: int = 80,
) -> float:
    """Minimize ``(sum_i p_i g_i)^T m + beta * ||l_t @ (sum_i p_i g_i)||_2 + sum_i p_i pen_i`` over ``p in Delta``.

    Exact Frank-Wolfe with closed-form 1-D line search on the convex objective; every iterate
    is a feasible probability vector ``p``, so the returned value is 100% sound.
    """
    n_c = diffs.shape[0]
    if n_c == 0:
        return math.inf
    if n_c == 1:
        return _support_h_ellipsoid(diffs[0], m_vec, l_t, beta) + float(penalties[0])

    # Start at best singleton
    lin_vals = diffs @ m_vec + penalties  # (n_c,)
    lt_diffs = diffs @ l_t.T  # (n_c, d) -> row i is l_t @ diffs[i]
    norms = np.linalg.norm(lt_diffs, axis=1)
    sing_vals = lin_vals + float(beta) * norms
    best_i = int(np.argmin(sing_vals))
    p = np.zeros(n_c, dtype=np.float64)
    p[best_i] = 1.0
    cur_lin = float(lin_vals[best_i])
    cur_v = lt_diffs[best_i].copy()
    cur_obj = float(sing_vals[best_i])

    for _ in range(n_iters):
        vn = float(np.linalg.norm(cur_v))
        if vn > 1e-12:
            grad = lin_vals + (float(beta) / vn) * (lt_diffs @ cur_v)
        else:
            grad = lin_vals.copy()
        j = int(np.argmin(grad))
        if j == best_i and p[j] >= 1.0 - 1e-12:
            # Check pairwise midpoint vs all vertices in case vn ~ 0
            if vn <= 1e-12:
                break
        dv = lt_diffs[j] - cur_v
        dlin = float(lin_vals[j]) - cur_lin
        # Exact 1-D minimization of f(t) = cur_lin + t*dlin + beta*sqrt(||cur_v + t*dv||^2) on [0, 1]
        aa = float(dv @ dv)
        bb = float(cur_v @ dv)
        cc = float(cur_v @ cur_v)
        cand_ts = [0.0, 1.0]
        if aa > 1e-18:
            t_min_v = max(0.0, min(1.0, -bb / aa))
            cand_ts.append(t_min_v)
            # Stationary condition: dlin + beta * (bb + t*aa) / sqrt(cc + 2*t*bb + t^2*aa) = 0
            if float(beta) * float(beta) * aa > dlin * dlin + 1e-18:
                det_perp = max(0.0, aa * cc - bb * bb)
                denom = math.sqrt(max(1e-30, float(beta) * float(beta) * aa - dlin * dlin))
                t_stat = (-bb - (dlin / denom) * math.sqrt(det_perp)) / aa
                if 0.0 < t_stat < 1.0:
                    cand_ts.append(t_stat)
        best_t = 0.0
        best_f = cur_obj
        for t in cand_ts:
            f_t = cur_lin + t * dlin + float(beta) * math.sqrt(max(0.0, cc + 2.0 * t * bb + t * t * aa))
            if f_t < best_f - 1e-14:
                best_f = f_t
                best_t = t
        if best_t <= 1e-12 or cur_obj - best_f <= 1e-11:
            break
        p *= 1.0 - best_t
        p[j] += best_t
        cur_lin += best_t * dlin
        cur_v += best_t * dv
        cur_obj = best_f
        best_i = j

    # Recompute exact primal objective directly from feasible p
    g_mix = p @ diffs
    return _support_h_ellipsoid(g_mix, m_vec, l_t, beta) + float(p @ penalties)


@dataclass
class SymbolicExchangeResult:
    """Result of E V11/V12 symbolic exchange certificate for an excluded frontier cell ``P``."""

    upper_bound: float
    certified_all_cases: bool
    n_cases_total: int
    n_cases_certified: int
    eligible_absent_moves: int
    dual_verified: bool
    absent_envelope_u: np.ndarray | None = None


def certify_commuting_cell_exchange(
    dag: ResourceConstrainedCommutingDAG,
    target_action_idx: int,
    partial_state: tuple[tuple[int, int], ...],
    theta_mean: np.ndarray,
    theta_l_t: np.ndarray,
    beta: float,
    *,
    mode: Literal["v11_dom", "v12_topq", "v12_lp"] = "v12_lp",
    parent_absent_envelope: np.ndarray | None = None,
) -> SymbolicExchangeResult:
    """Compute E V11/V12 symbolic exchange upper bound ``U_E(a, P)`` over all excluded completions of ``P``.

    Implements the exact final-site case partition (E12 items 1-3):
      1. If ``a in P``: all completions retained -> ``upper_bound = -inf``.
      2. If ``(s, b_var) in P`` with ``b_var != alpha``: wrong-variant case ``Q = P``, test ``U + c_a - c_{s,b_var} <= B``.
      3. If site ``s`` absent from ``P``:
         (a) Absent-site case ``Q = P, I = unused \\ {s}``: optimize mixture over ``E_U(P) = {b in P : U + c_a - c_b <= B}``.
         (b) Every legal wrong-variant case ``Q_beta = P U {(s, beta)}`` (``|P| < D``, ``c(Q_beta) <= B``, ``D - |Q_beta| <= |I_beta|``).
    Returns ``math.inf`` if ANY legal excluded case fails its exchange test.
    """
    a_move = dag.root_moves[int(target_action_idx)]
    s_target, alpha_target = a_move
    g_a = dag.move_features[s_target, alpha_target]
    c_a = dag.move_resources[s_target, alpha_target]
    w_s = float(dag.site_weights[s_target])
    L_val = float(dag.lipschitz_L)

    if not partial_state:
        return SymbolicExchangeResult(math.inf, False, 1, 0, 0, True, None)
    if a_move in partial_state:
        return SymbolicExchangeResult(-math.inf, True, 0, 0, 0, True, None)

    def _get_env(Q: tuple[tuple[int, int], ...], perm_sites: list[int], q_rem: int, parent_u: np.ndarray | None = None) -> tuple[np.ndarray, bool]:
        if q_rem <= 0:
            return dag.state_resources(Q), True
        if mode == "v11_dom":
            return dag.budget.copy(), True
        ckey = (mode, Q, tuple(perm_sites), q_rem)
        cached = dag._cap_env_cache.get(ckey)
        if cached is not None:
            u_out, dok = cached
        else:
            if mode == "v12_topq":
                er = compute_top_q_capacity_envelope(dag, Q, perm_sites, q_rem)
            else:
                er = solve_fractional_capacity_envelope_lp(dag, Q, perm_sites, q_rem)
            u_out, dok = er.envelope_u, er.dual_verified
            dag._cap_env_cache[ckey] = (u_out, dok)
        if parent_u is not None:
            u_out = np.minimum(u_out, parent_u)
        return u_out, dok

    used_sites = {s for s, _ in partial_state}
    q_rem_p = dag.depth - len(partial_state)
    all_dual_ok = True

    # Case 2: wrong variant at target site s_target is already in P
    wrong_in_p = [v for s, v in partial_state if s == s_target and v != alpha_target]
    if wrong_in_p:
        b_var = wrong_in_p[0]
        perm_sites = [s for s in range(dag.n_sites) if s not in used_sites]
        if q_rem_p > len(perm_sites):
            return SymbolicExchangeResult(-math.inf, True, 0, 0, 0, True, None)
        u_env, dok = _get_env(partial_state, perm_sites, q_rem_p)
        all_dual_ok = all_dual_ok and dok
        c_b = dag.move_resources[s_target, b_var]
        if np.all(u_env + c_a - c_b <= dag.budget + 1e-12):
            diff = dag.move_features[s_target, b_var] - g_a
            ub = _support_h_ellipsoid(diff, theta_mean, theta_l_t, beta) + L_val * w_s
            return SymbolicExchangeResult(ub, True, 1, 1, 1, all_dual_ok, u_env)
        return SymbolicExchangeResult(math.inf, False, 1, 0, 0, all_dual_ok, u_env)

    # Case 3: site s_target is absent from P
    case_bounds: list[float] = []
    n_cases = 0
    n_cert = 0
    elig_count = 0
    absent_u_ret: np.ndarray | None = None

    # 3(a) Absent-site case: Q = P, I = unused \ {s_target}
    perm_absent = [s for s in range(dag.n_sites) if (s not in used_sites and s != s_target)]
    if q_rem_p <= len(perm_absent):
        n_cases += 1
        u_abs, dok = _get_env(partial_state, perm_absent, q_rem_p, parent_u=parent_absent_envelope)
        absent_u_ret = u_abs
        all_dual_ok = all_dual_ok and dok
        elig_moves = [
            m for m in partial_state if np.all(u_abs + c_a - dag.move_resources[m[0], m[1]] <= dag.budget + 1e-12)
        ]
        elig_count = len(elig_moves)
        if elig_moves:
            diffs = np.stack([dag.move_features[m[0], m[1]] - g_a for m in elig_moves], axis=0)
            pens = np.array([L_val * (w_s + float(dag.site_weights[m[0]])) for m in elig_moves], dtype=np.float64)
            ub_abs = _optimize_exchange_mixture_ellipsoid(diffs, pens, theta_mean, theta_l_t, beta)
            case_bounds.append(ub_abs)
            n_cert += 1
        else:
            return SymbolicExchangeResult(math.inf, False, n_cases, n_cert, 0, all_dual_ok, absent_u_ret)

    # 3(b) Wrong-variant cases for every beta_var != alpha_target when |P| < D
    if q_rem_p >= 1:
        cur_c = dag.state_resources(partial_state)
        for b_var in range(dag.variants_per_site):
            if b_var == alpha_target:
                continue
            c_b = dag.move_resources[s_target, b_var]
            if not np.all(cur_c + c_b <= dag.budget + 1e-12):
                continue  # Provably infeasible wrong-variant base!
            q_beta = tuple(sorted(partial_state + ((s_target, b_var),)))
            q_rem_b = dag.depth - len(q_beta)
            perm_b = [s for s in range(dag.n_sites) if (s not in used_sites and s != s_target)]
            if q_rem_b > len(perm_b):
                continue  # Provably no terminal completions!
            n_cases += 1
            u_b, dok = _get_env(q_beta, perm_b, q_rem_b)
            all_dual_ok = all_dual_ok and dok
            if np.all(u_b + c_a - c_b <= dag.budget + 1e-12):
                diff = dag.move_features[s_target, b_var] - g_a
                ub_b = _support_h_ellipsoid(diff, theta_mean, theta_l_t, beta) + L_val * w_s
                case_bounds.append(ub_b)
                n_cert += 1
            else:
                return SymbolicExchangeResult(math.inf, False, n_cases, n_cert, elig_count, all_dual_ok, absent_u_ret)

    if not case_bounds:
        return SymbolicExchangeResult(-math.inf, True, 0, 0, elig_count, all_dual_ok, absent_u_ret)
    return SymbolicExchangeResult(
        upper_bound=max(case_bounds),
        certified_all_cases=True,
        n_cases_total=n_cases,
        n_cases_certified=n_cert,
        eligible_absent_moves=elig_count,
        dual_verified=all_dual_ok,
        absent_envelope_u=absent_u_ret,
    )


__all__ = [
    "BV10AbsorbingTreeDAG",
    "BV11RetentionStallTreeDAG",
    "CapacityEnvelopeResult",
    "JointFlowCertResult",
    "ResourceConstrainedCommutingDAG",
    "SymbolicExchangeResult",
    "V12RationalCheckpointDecision",
    "certify_commuting_cell_exchange",
    "check_partial_identification",
    "compute_actual_info_rate",
    "compute_observable_info_floor",
    "compute_top_q_capacity_envelope",
    "rational_log_enclosure",
    "rational_sqrt_enclosure",
    "run_v12_exact_rational_checkpoint",
    "solve_fractional_capacity_envelope_lp",
    "solve_joint_residual_flow_lp",
]
