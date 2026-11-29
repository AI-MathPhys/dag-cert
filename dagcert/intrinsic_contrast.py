"""Intrinsic Contrast-Space Completeness & Nuisance-Aware Complexity (Unified Program B + Program E).

Implements the exact algorithmic contract connecting Program B's adaptive contrast-space
information accounting (revealed decision-contrast union rank ``k_* << d``) with Program E's
decision-local projected-score confidence sequence (removing ambient-dimension ``d`` dependence
from both the log-determinant potential and the confidence radius ``beta_t`` under verifiable
nuisance-coupling conditions).

Key components:
  - ``RevealedContrastSubspace``: Incremental orthonormal basis ``U_t in R^{d x k_t}`` of
    ``C_t = span{phi_z - phi_y : z, y in T_t}``, projected precision ``I_{C,t} = (U_t^T V_t^{-1} U_t)^{-1}``,
    exact one-step contrast log-det gain ``Delta_{C_t}(x) = -log(1 - w_x^T I_{C,t} w_x / (1 + nu_x))``,
    exact residual nuisance leverage ``r_x = nu_x - w_x^T I_{C,t} w_x``, and observable
    contrast-space floor ``F_{C,t} = (vartheta / c_max) * log(1 + eps^2 / (4 beta_t^2 (1 + kappa_{nuis,t})))``.
  - ``IntrinsicContrastGrowingDAG``: Controlled fixed and gradually-revealed growing DAG family
    independently varying ambient dimension ``d in {8, 32, 128, 512}``, intrinsic decision-contrast
    dimension ``r in {2, 4, 8}``, nuisance dimension ``d_nuis = d - r``, and decision-nuisance
    coupling ``kappa in {0.0, 0.3, 0.8}``.
  - ``run_intrinsic_contrast_campaign``: Compares ambient vs. contrast-space safeguards under
    both a common full-``d`` confidence radius and Program E's localized projected-score radius.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import time
from typing import Any, Literal

import numpy as np


class RevealedContrastSubspace:
    """Exact incremental orthonormal basis ``U_t`` of revealed terminal contrasts ``C_t``."""

    def __init__(self, d: int, tol: float = 1e-10) -> None:
        self.d = int(d)
        self.tol = float(tol)
        self.anchor: np.ndarray | None = None
        self.u_basis: np.ndarray = np.zeros((self.d, 0), dtype=np.float64)

    @property
    def rank(self) -> int:
        return int(self.u_basis.shape[1])

    def add_terminal(self, phi: np.ndarray) -> bool:
        """Update ``C_t = span{phi_z - phi_y : z, y in T_t}`` when terminal ``phi`` is revealed."""
        v = np.asarray(phi, dtype=np.float64)
        if self.anchor is None:
            self.anchor = v.copy()
            return False
        diff = v - self.anchor
        if self.u_basis.shape[1] > 0:
            # Modified Gram-Schmidt (2 passes for numerical orthogonality)
            diff = diff - self.u_basis @ (self.u_basis.T @ diff)
            diff = diff - self.u_basis @ (self.u_basis.T @ diff)
        nrm = float(np.linalg.norm(diff))
        if nrm > self.tol:
            q = (diff / nrm)[:, None]
            self.u_basis = np.hstack([self.u_basis, q])
            return True
        return False

    def projected_info_and_gains(
        self,
        phis: np.ndarray,
        v_inv: np.ndarray,
        costs: np.ndarray,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
        """Compute exact contrast-space log-det rates, residual nuisance leverages, and logdet(I_{C,t}).

        Given ``phis`` of shape ``(T, d)`` and stored precision inverse ``v_inv`` of shape ``(d, d)``:
          - ``Sigma_C = U^T V^{-1} U``, ``I_C = Sigma_C^{-1}``
          - ``w_x = U^T V^{-1} phi_x``, ``nu_x = phi_x^T V^{-1} phi_x``
          - ``s_x = w_x^T I_C w_x <= nu_x``, ``r_x = max(0, nu_x - s_x)``
          - ``Delta_C(x) = -log(1 - s_x / (1 + nu_x)) = log(1 + s_x / (1 + r_x))``

        Returns ``(contrast_rates, ambient_rates, residual_leverages, logdet_I_C)``.
        """
        v_phis = phis @ v_inv  # (T, d)
        nu = np.maximum(0.0, np.sum(phis * v_phis, axis=1))  # (T,)
        amb_rates = np.log1p(nu) / np.maximum(1e-12, costs)

        k = self.rank
        if k == 0:
            return np.zeros_like(amb_rates), amb_rates, nu, 0.0

        u = self.u_basis  # (d, k)
        vu = v_inv @ u  # (d, k)
        sigma_c = u.T @ vu  # (k, k)
        sigma_c = 0.5 * (sigma_c + sigma_c.T)
        sign, logdet_sig = np.linalg.slogdet(sigma_c)
        logdet_i_c = -float(logdet_sig) if sign > 0 else 0.0

        w = phis @ vu  # (T, k) = phis @ V^{-1} U
        # Solve Sigma_C * X = W^T for X = I_C W^T
        try:
            ic_wt = np.linalg.solve(sigma_c + 1e-14 * np.eye(k), w.T)  # (k, T)
        except np.linalg.LinAlgError:
            ic_wt = np.linalg.lstsq(sigma_c, w.T, rcond=None)[0]
        s_x = np.maximum(0.0, np.sum(w * ic_wt.T, axis=1))  # (T,)
        # Clamp strictly s_x <= nu for numerical safety
        s_x = np.minimum(s_x, nu)
        r_x = np.maximum(0.0, nu - s_x)
        delta_c = np.log1p(s_x / (1.0 + r_x))
        c_rates = delta_c / np.maximum(1e-12, costs)
        return c_rates, amb_rates, r_x, logdet_i_c


def compute_contrast_space_info_floor(
    epsilon: float,
    beta: float,
    c_max: float,
    kappa_nuis: float,
    *,
    vartheta: float = 0.5,
) -> float:
    """Observable contrast-space completeness floor:
        ``F_{C,t} = (vartheta / c_max) * log(1 + eps^2 / (4 beta^2 (1 + kappa_nuis)))``.
    """
    eps = max(1e-12, float(epsilon))
    b = max(1e-12, float(beta))
    cm = max(1e-12, float(c_max))
    kn = max(0.0, float(kappa_nuis))
    return (float(vartheta) / cm) * math.log1p((eps * eps) / (4.0 * b * b * (1.0 + kn)))


@dataclass
class IntrinsicContrastInstance:
    """Controlled fixed / gradually-revealed search DAG holding the decision problem fixed as ``d`` grows.

    True decision values depend strictly on the ``r``-dimensional decision subspace ``D = span(U_true)``,
    while observations include ``d_nuis = d - r`` ambient nuisance coordinates with tunable
    decision-nuisance coupling ``kappa in [0, 1]`` and dense nuisance feature diversity across all
    ``d - r`` dimensions (so ambient ``log det(V_t / lam)`` scales genuinely with ``d`` while
    revealed contrast rank ``k_* <= r`` remains fixed!).
    """

    d: int
    r_dim: int
    d_nuis: int
    kappa: float
    coupling_mode: Literal["cancellable", "unavoidable"]
    discovery_mode: Literal["fixed", "growing"]
    k_actions: int
    supports: list[list[int]]
    complements: list[list[int]]
    u_true: np.ndarray       # (d, r)
    n_true: np.ndarray       # (d, d_nuis)
    u_feats: np.ndarray      # (M, r) decision features (true contrast features!)
    v_feats: np.ndarray      # (M, d_nuis) observation nuisance features
    phi_dec: np.ndarray      # (M, d) = U_true @ u_feats^T  (exact decision feature per terminal)
    phi_obs: np.ndarray      # (M, d) = U_true @ u_feats^T + N_true @ v_feats^T (queried arm feature!)
    theta_star: np.ndarray   # (d,) = [alpha*; nu*]
    alpha_star: np.ndarray   # (r,)
    nu_star: np.ndarray      # (d_nuis,)
    regrets: list[float]
    # For growing discovery mode: frontier cells holding unrevealed terminal subsets with valid upper envelopes
    initial_terminals: list[int]
    frontier_cells: list[tuple[int, list[int], float]]  # (root_action, child_terminal_ids, valid_upper_bound)
    nuisance_bound_B: float
    param_bound_S: float


def build_intrinsic_contrast_instance(
    *,
    d: int,
    r_dim: int,
    kappa: float,
    coupling_mode: Literal["cancellable", "unavoidable"] = "cancellable",
    discovery_mode: Literal["fixed", "growing"] = "fixed",
    n_nuisance_distractors: int = 0,
    seed: int = 0,
) -> IntrinsicContrastInstance:
    """Construct a paired instance whose decision subproblem in ``R^r`` depends ONLY on ``(r_dim, seed)``!

    Crucially, holding ``(r_dim, seed)`` fixed while sweeping ``d in {8, 32, 128, 512}`` preserves
    the EXACT SAME decision features ``u_feats``, decision parameter ``alpha_star``, and root regrets!
    Only the ``d - r`` orthogonal nuisance coordinates are appended!
    """
    d_nuis = int(d) - int(r_dim)
    if d_nuis < 0:
        raise ValueError(f"Ambient d={d} must be >= r_dim={r_dim}")

    # Dedicated RNG strictly for the r-dim decision subproblem (100% invariant to d!)
    rng_dec = np.random.default_rng(int(seed) * 10007 + int(r_dim) * 131 + 17)
    # Separate RNG for the d_nuis nuisance block
    rng_nuis = np.random.default_rng(int(seed) * 20011 + int(d) * 313 + int(r_dim) * 29 + 53)

    # K = 4 overlapping root actions over M = 24 terminals (rich enough for r in {2, 4, 8} & growing discovery!)
    # S(0) = {0..7}, S(1) = {6..13}, S(2) = {12..19}, S(3) = {18..23, 0, 1} -> wait: keep action 0 uniquely optimal
    # so S(3) does NOT contain action 0's optimal twin pair {0, 1}!
    supports = [
        [0, 1, 2, 3, 4, 5, 6, 7],
        [6, 7, 8, 9, 10, 11, 12, 13],
        [12, 13, 14, 15, 16, 17, 18, 19],
        [18, 19, 20, 21, 22, 23, 4, 5],
    ]
    m = 24
    complements = [[z for z in range(m) if z not in set(sup)] for sup in supports]

    alpha_star = rng_dec.normal(0.0, 1.0, size=r_dim)
    alpha_star[0] = abs(alpha_star[0]) + 0.6
    alpha_star = 0.90 * alpha_star / max(1e-12, float(np.linalg.norm(alpha_star)))
    a_dir = alpha_star / float(np.linalg.norm(alpha_star))

    # Build u_feats in R^r spanning all r dimensions cleanly with action 0 uniquely optimal (+0.26..0.38 margin)
    u_feats = rng_dec.normal(0.0, 1.0, size=(m, r_dim))
    # Guarantee full rank r in initial terminals too
    for j in range(min(r_dim, 6)):
        u_feats[2 + j] = 0.6 * np.eye(r_dim)[j] + 0.4 * u_feats[2 + j] / max(1e-9, float(np.linalg.norm(u_feats[2 + j])))
    u_feats /= np.maximum(1e-12, np.linalg.norm(u_feats, axis=1, keepdims=True))

    # Action 0's twin leaders {0, 1} have high decision value (~+0.82); rivals capped <= +0.52
    u_feats[0] = 0.92 * a_dir + 0.12 * rng_dec.normal(0.0, 1.0, size=r_dim)
    u_feats[0] /= float(np.linalg.norm(u_feats[0]))
    u_feats[1] = u_feats[0].copy() if coupling_mode == "cancellable" else (
        0.88 * a_dir + 0.15 * rng_dec.normal(0.0, 1.0, size=r_dim)
    )
    u_feats[1] /= float(np.linalg.norm(u_feats[1]))

    for i in range(2, m):
        proj = float(u_feats[i] @ a_dir)
        if proj > 0.54:
            u_feats[i] = u_feats[i] - (proj - 0.48) * a_dir
            u_feats[i] /= max(1e-12, float(np.linalg.norm(u_feats[i])))
    if coupling_mode == "cancellable":
        # Create twin pairs for key rival terminals so counter-coupled nuisance signs cancel cleanly!
        for a_i, b_i in ((8, 9), (14, 15), (20, 21)):
            u_feats[b_i] = u_feats[a_i].copy()

    # Nuisance parameter nu_star in R^{d_nuis} with ||nu_star|| <= B = 0.8
    nuisance_B = 0.80
    if d_nuis > 0:
        nu_star = rng_nuis.normal(0.0, 1.0, size=d_nuis)
        nu_star = 0.70 * nu_star / max(1e-12, float(np.linalg.norm(nu_star)))
    else:
        nu_star = np.zeros(0, dtype=np.float64)

    # Nuisance features v_feats in R^{M x d_nuis}:
    # When kappa == 0: zero coupling (v_feats = 0), OR wait: in ambient-dimension stress tests,
    # if v_feats = 0 identically then even ambient log det(V_t) has zero nuisance eigenvalues!
    # So we distinguish:
    #   - kappa == 0.0: pure orthogonal nuisance probes? Wait: the nuisance coordinates have ZERO
    #     signal on terminal payoffs (mu_dec = u^T alpha*), and when kappa == 0 the queried arms
    #     have v_i = 0 (zero coupling -> exact r-dim features embedded in R^d; tests whether
    #     ambient beta_t = sqrt(d log ...) still hurts vs localized beta_t(r)!).
    #   - kappa > 0.0: queried arms carry nuisance components of norm kappa across ALL d_nuis coords:
    #       * cancellable: twin pairs have EXACT opposite nuisance vectors (+v, -v) spanning diverse
    #         directions across d_nuis, so balancing twins cancels C_t q -> 0 while ambient V_t
    #         accumulates variance across many nuisance directions!
    #       * unavoidable: all arms carry +0.85 * kappa * v_common + 0.52 * kappa * v_rand_i (dense
    #         across all d_nuis coordinates, non-cancellable along v_common!).
    v_feats = np.zeros((m, d_nuis), dtype=np.float64)
    if d_nuis > 0 and kappa > 0.0:
        if coupling_mode == "cancellable":
            # Diverse unit directions per pair so ambient nuisance span grows with M & d_nuis,
            # while every twin pair (2i, 2i+1) has exact opposite signs (+v, -v)!
            for pair in range(m // 2):
                vp = rng_nuis.normal(0.0, 1.0, size=d_nuis)
                vp /= max(1e-12, float(np.linalg.norm(vp)))
                v_feats[2 * pair] = float(kappa) * vp
                v_feats[2 * pair + 1] = -float(kappa) * vp
        else:
            v_common = rng_nuis.normal(0.0, 1.0, size=d_nuis)
            v_common /= max(1e-12, float(np.linalg.norm(v_common)))
            for i in range(m):
                vr = rng_nuis.normal(0.0, 1.0, size=d_nuis)
                vr /= max(1e-12, float(np.linalg.norm(vr)))
                v_i = 0.85 * v_common + 0.52 * vr
                v_i /= max(1e-12, float(np.linalg.norm(v_i)))
                v_feats[i] = float(kappa) * v_i

    # Optional nuisance-heavy distractor terminals (tiny decision norm 0.04, unit orthogonal nuisance norm!)
    # Used in Part B to directly isolate Ambient Guard vs. Contrast-Space Guard under IDENTICAL common beta_t!
    n_dist = max(0, int(n_nuisance_distractors))
    if n_dist > 0 and d_nuis > 0:
        u_dist = np.zeros((n_dist, r_dim), dtype=np.float64)
        u_dist[:, 0] = -0.04  # clearly suboptimal decision value, tiny contrast leverage!
        v_dist = np.zeros((n_dist, d_nuis), dtype=np.float64)
        for j in range(n_dist):
            v_dist[j, j % d_nuis] = 1.0  # pure orthogonal ambient nuisance coordinate!
        u_feats = np.vstack([u_feats, u_dist])
        v_feats = np.vstack([v_feats, v_dist])
        # Assign distractors to suboptimal action 3 so action 0 stays uniquely optimal
        extra_ids = list(range(m, m + n_dist))
        supports[3] = supports[3] + extra_ids
        m = m + n_dist
        complements = [[z for z in range(m) if z not in set(sup)] for sup in supports]

    u_true = np.zeros((d, r_dim), dtype=np.float64)
    u_true[:r_dim, :] = np.eye(r_dim, dtype=np.float64)
    n_true = np.zeros((d, d_nuis), dtype=np.float64)
    if d_nuis > 0:
        n_true[r_dim:, :] = np.eye(d_nuis, dtype=np.float64)

    phi_dec = np.hstack([u_feats, np.zeros((m, d_nuis), dtype=np.float64)])
    phi_obs = np.hstack([u_feats, v_feats])
    theta_star = np.concatenate([alpha_star, nu_star])

    true_dec_vals = u_feats @ alpha_star
    act_vals = [float(np.max(true_dec_vals[sup])) for sup in supports]
    opt_v = max(act_vals)
    regrets = [max(0.0, opt_v - av) for av in act_vals]

    # Fixed vs Gradually Revealed discovery structure:
    # In 'growing' mode, start with 8 materialized terminals (2 per action: {0,1, 8,9, 14,15, 20,21})
    # plus 4 frontier cells holding the remaining 16 terminals (4 per cell, with exact valid scalar
    # upper envelopes = max true payoff in cell + 0.35 structural slack that shrinks to 0 upon expansion!).
    if discovery_mode == "fixed":
        init_terms = list(range(m))
        f_cells: list[tuple[int, list[int], float]] = []
    else:
        init_terms = [0, 1, 8, 9, 14, 15, 20, 21] + list(range(24, m))
        cell_specs = [
            (0, [2, 3, 4, 5]),
            (1, [6, 7, 10, 11]),
            (2, [12, 13, 16, 17]),
            (3, [18, 19, 22, 23]),
        ]
        f_cells = [
            (act_c, kids, float(np.max(true_dec_vals[kids])) + 0.32)
            for act_c, kids in cell_specs
        ]

    return IntrinsicContrastInstance(
        d=int(d),
        r_dim=int(r_dim),
        d_nuis=int(d_nuis),
        kappa=float(kappa),
        coupling_mode=coupling_mode,
        discovery_mode=discovery_mode,
        k_actions=len(supports),
        supports=supports,
        complements=complements,
        u_true=u_true,
        n_true=n_true,
        u_feats=u_feats,
        v_feats=v_feats,
        phi_dec=phi_dec,
        phi_obs=phi_obs,
        theta_star=theta_star,
        alpha_star=alpha_star,
        nu_star=nu_star,
        regrets=regrets,
        initial_terminals=init_terms,
        frontier_cells=f_cells,
        nuisance_bound_B=nuisance_B,
        param_bound_S=1.50,
    )


@dataclass
class IntrinsicContrastResult:
    """Per-campaign metrics for Objective 3 (intrinsic contrast-space vs. ambient safeguard)."""

    policy: str
    guard_mode: Literal["ambient", "contrast"]
    beta_mode: Literal["common_full_d", "local_projected"]
    d: int
    r_dim: int
    d_nuis: int
    kappa: float
    coupling_mode: str
    discovery_mode: str
    certified: bool
    recommended_root: int
    n_evaluations: int
    n_expansions: int
    realized_union_rank: int
    proj_info_logdet: float
    ambient_info_logdet: float
    safeguard_interventions: int
    safeguard_rate: float
    true_root_regret: float
    false_certificate: bool
    final_beta: float
    total_runtime_s: float


def run_intrinsic_contrast_campaign(
    inst: IntrinsicContrastInstance,
    *,
    guard_mode: Literal["ambient", "contrast"],
    beta_mode: Literal["common_full_d", "local_projected"],
    proposal_mode: Literal["cd_joint", "nuisance_distracted"] = "cd_joint",
    epsilon: float = 0.04,
    delta: float = 0.05,
    obs_std: float = 0.22,
    prior_lambda: float = 0.5,
    vartheta: float = 0.50,
    cap: int = 1200,
    seed: int = 0,
) -> IntrinsicContrastResult:
    """Run one paired campaign comparing ambient vs. contrast-space safeguard and common vs. local ``beta_t``.

    Under ``beta_mode='common_full_d'``:
      Uses the exact ambient full-``d`` Abbasi-Yadkori anytime-valid radius
        ``beta_t = sigma * sqrt(2 log(1/delta) + d * log(1 + t L^2 / (lam d))) + sqrt(lam) * S``
      (upper bound charging ambient ``d``, matching standard AY theory), isolating the pure
      acquisition & contrast-space safeguard gain!

    Under ``beta_mode='local_projected'``:
      Uses Program E V4's exact ``r``-dimensional projected-score confidence sequence
        ``beta_t^{loc} = sigma * sqrt(2 log(1/delta) + log det(W_t / lam)) + sqrt(lam) * S_dec``
      with exact observable nuisance coupling term ``B ||C_t W_t^{-1} gamma||_2`` (and hybrid
      ``delta/2 + delta/2`` Schur fallback when coupling is unavoidable!), removing ambient ``d``
      from BOTH the confidence radius and the information-floor accounting!
    """
    t0 = time.perf_counter()
    d = inst.d
    r = inst.r_dim
    d_nuis = inst.d_nuis
    lam = float(prior_lambda)
    sig = float(obs_std)
    inv_sig2 = 1.0 / (sig * sig)
    l_obs_max = max(1.0, float(np.max(np.linalg.norm(inst.phi_obs, axis=1))))

    # Shared intrinsic observation tape per terminal (paired across all 4 policies!)
    rng = np.random.default_rng(int(seed) * 1000003 + 4242)
    tape_pos = [0] * len(inst.u_feats)
    tapes: list[list[float]] = [[] for _ in range(len(inst.u_feats))]
    true_obs_means = inst.phi_obs @ inst.theta_star

    def _sample_obs(tid: int) -> float:
        k = tape_pos[tid]
        tape_pos[tid] += 1
        while len(tapes[tid]) <= k:
            tapes[tid].append(float(true_obs_means[tid]) + float(rng.normal(0.0, sig)))
        return tapes[tid][k]

    # Materialized terminals & unexpanded frontier cells
    mat_terms: list[int] = list(inst.initial_terminals)
    active_frontier: list[tuple[int, list[int], float]] = list(inst.frontier_cells)
    subspace = RevealedContrastSubspace(d)
    for tid in mat_terms:
        subspace.add_terminal(inst.phi_dec[tid])

    # Sufficient statistics:
    # Full-d stored precision V_t = lam * I_d + (1/sig^2) * sum phi_obs phi_obs^T
    # Maintain V_inv incrementally via Sherman-Morrison in O(d^2) (fast even at d = 512!)
    v_inv = (1.0 / lam) * np.eye(d, dtype=np.float64)
    b_full = np.zeros(d, dtype=np.float64)
    logdet_v_over_lam = 0.0

    # Decision-subspace projected-score statistics (Program E V4):
    # W_t = lam * I_r + (1/sig^2) * sum u_s u_s^T, C_t = (1/sig^2) * sum v_s u_s^T, b_D = (1/sig^2) * sum y_s u_s
    w_inv = (1.0 / lam) * np.eye(r, dtype=np.float64)
    b_dec = np.zeros(r, dtype=np.float64)
    c_mat = np.zeros((d_nuis, r), dtype=np.float64)
    logdet_w_over_lam = 0.0

    # For Schur-hybrid fallback under unavoidable coupling: exact low-rank effective logdet in R^d
    # Note: logdet_v_over_lam IS the exact log det(I_d + (1/(lam*sig^2)) Phi_t^T Phi_t)!
    n_evals = 0
    n_exps = 0
    sg_interventions = 0
    certified = False
    rec_a = 0
    final_beta = 0.0

    def _update(tid: int, y_val: float) -> None:
        nonlocal v_inv, b_full, logdet_v_over_lam, w_inv, b_dec, c_mat, logdet_w_over_lam
        phi = inst.phi_obs[tid]
        # Full-d Sherman-Morrison update for V_{t+1} = V_t + (1/sig^2) phi phi^T
        vphi = v_inv @ phi
        quad = max(0.0, float(phi @ vphi))
        denom = sig * sig + quad
        v_inv -= np.outer(vphi, vphi) / denom
        b_full += (y_val * inv_sig2) * phi
        logdet_v_over_lam += math.log1p(quad * inv_sig2)

        # r-dim projected-score update
        u = inst.u_feats[tid]
        wu = w_inv @ u
        quad_u = max(0.0, float(u @ wu))
        w_inv -= np.outer(wu, wu) / (sig * sig + quad_u)
        b_dec += (y_val * inv_sig2) * u
        if d_nuis > 0:
            c_mat += inv_sig2 * np.outer(inst.v_feats[tid], u)
        logdet_w_over_lam += math.log1p(quad_u * inv_sig2)

    def _beta_now(t_step: int) -> tuple[float, float]:
        """Return ``(beta_primary, beta_schur_fallback)``."""
        if beta_mode == "common_full_d":
            # Standard ambient-d AY upper bound: charges ambient dimension d explicitly!
            b_amb = math.sqrt(
                2.0 * math.log(1.0 / delta)
                + float(d) * math.log1p(float(t_step) * l_obs_max * l_obs_max / (lam * sig * sig * float(d)))
            ) + math.sqrt(lam) * inst.param_bound_S
            return b_amb, b_amb
        # Program E V4 localized projected-score radius (delta/2) + exact matrix-det Schur fallback (delta/2)
        d_half = 0.5 * delta
        b_loc = math.sqrt(2.0 * math.log(1.0 / d_half) + logdet_w_over_lam) + math.sqrt(lam) * 1.0
        b_schur = math.sqrt(2.0 * math.log(1.0 / d_half) + logdet_v_over_lam) + math.sqrt(lam) * inst.param_bound_S
        return b_loc, b_schur

    def _certify_all(t_step: int) -> tuple[bool, int, float, int, int, np.ndarray | None, float]:
        """Evaluate exact stopping & find active challenger for the empirical best action.

        Returns ``(ok, best_a, best_reg, ch_kind (0=term, 1=frontier), ch_id, ch_gamma_r, beta_eff)``.
        """
        b_prim, b_schur = _beta_now(t_step)
        mat_set = set(mat_terms)
        theta_hat = v_inv @ b_full
        alpha_hat_full = theta_hat[:r]
        cov_alpha_full = v_inv[:r, :r]
        alpha_hat_proj = w_inv @ b_dec

        # Choose leader action using empirical decision means on materialized terminals
        if beta_mode == "common_full_d":
            dec_m = inst.u_feats @ alpha_hat_full
        else:
            dec_m = inst.u_feats @ alpha_hat_proj

        best_a_ok = -1
        best_reg_all = math.inf
        # Evaluate empirical best action first
        act_order = sorted(
            range(inst.k_actions),
            key=lambda a: (-max((float(dec_m[t]) for t in inst.supports[a] if t in mat_set), default=-math.inf), a),
        )
        lead_a = act_order[0]
        lead_reg = math.inf
        lead_ch_kind = 0
        lead_ch_id = -1
        lead_gamma = None

        for a in act_order:
            in_t = [t for t in inst.supports[a] if t in mat_set]
            if not in_t:
                continue
            out_t = [t for t in inst.complements[a] if t in mat_set]
            # Leader witness y_a in S(a)
            y_lead = max(in_t, key=lambda t: (float(dec_m[t]), -t))

            worst_u = 0.0
            worst_kind = 0
            worst_id = -1
            worst_g = None

            # 1. Materialized excluded terminals
            if out_t:
                in_arr = np.asarray(in_t, dtype=np.int64)
                u_in = inst.u_feats[in_arr]  # (|in|, r)
                for z in out_t:
                    diffs = inst.u_feats[z][None, :] - u_in  # (|in|, r)
                    if beta_mode == "common_full_d":
                        dm = diffs @ alpha_hat_full
                        dv = np.sqrt(np.maximum(0.0, np.sum((diffs @ cov_alpha_full) * diffs, axis=1)))
                        ub_vec = dm + b_prim * dv
                    else:
                        # Program E V4 exact hybrid: min(Projected-Score CS, Schur-Complement CS)
                        q_mat = diffs @ w_inv  # (|in|, r)
                        dm_p = q_mat @ b_dec
                        sd_p = np.sqrt(np.maximum(0.0, np.sum(q_mat * diffs, axis=1)))
                        nuis_p = (
                            inst.nuisance_bound_B * np.linalg.norm(q_mat @ c_mat.T, axis=1)
                            if d_nuis > 0
                            else 0.0
                        )
                        ub_proj = dm_p + b_prim * sd_p + nuis_p

                        dm_s = diffs @ alpha_hat_full
                        sd_s = np.sqrt(np.maximum(0.0, np.sum((diffs @ cov_alpha_full) * diffs, axis=1)))
                        ub_schur = dm_s + b_schur * sd_s
                        ub_vec = np.minimum(ub_proj, ub_schur)

                    bi = int(np.argmin(ub_vec))
                    u_z = float(ub_vec[bi])
                    if u_z > worst_u:
                        worst_u = u_z
                        worst_kind = 0
                        worst_id = int(z)
                        worst_g = diffs[bi]

            # 2. Unexpanded frontier cells belonging to actions != a
            # Need lower bound on leader y_lead in S(a) to compare against frontier scalar upper bound!
            if active_frontier:
                u_y = inst.u_feats[y_lead]
                if beta_mode == "common_full_d":
                    lcb_y = float(u_y @ alpha_hat_full) - b_prim * math.sqrt(max(0.0, float(u_y @ cov_alpha_full @ u_y)))
                else:
                    qy = w_inv @ u_y
                    n_y = inst.nuisance_bound_B * float(np.linalg.norm(c_mat @ qy)) if d_nuis > 0 else 0.0
                    lcb_p = float(qy @ b_dec) - b_prim * math.sqrt(max(0.0, float(u_y @ qy))) - n_y
                    lcb_s = float(u_y @ alpha_hat_full) - b_schur * math.sqrt(max(0.0, float(u_y @ cov_alpha_full @ u_y)))
                    lcb_y = max(lcb_p, lcb_s)

                for f_idx, (f_act, _, f_ub) in enumerate(active_frontier):
                    if f_act == a:
                        continue
                    u_f = float(f_ub) - lcb_y
                    if u_f > worst_u:
                        worst_u = u_f
                        worst_kind = 1
                        worst_id = int(f_idx)
                        worst_g = None

            if a == lead_a:
                lead_reg = worst_u
                lead_ch_kind = worst_kind
                lead_ch_id = worst_id
                lead_gamma = worst_g

            if worst_u <= epsilon + 1e-12:
                best_a_ok = a
                best_reg_all = worst_u
                break

        if best_a_ok >= 0:
            return True, best_a_ok, best_reg_all, 0, -1, None, b_prim
        return False, lead_a, lead_reg, lead_ch_kind, lead_ch_id, lead_gamma, b_prim

    for step in range(cap):
        ok, act_now, reg_now, ch_kind, ch_id, ch_gamma, b_eff = _certify_all(n_evals)
        final_beta = b_eff
        if ok:
            certified = True
            rec_a = act_now
            break

        # In growing mode, if active challenger is an unexpanded frontier cell, expand it!
        if ch_kind == 1 and 0 <= ch_id < len(active_frontier):
            _, kids, _ = active_frontier.pop(ch_id)
            for kid in kids:
                if kid not in mat_terms:
                    mat_terms.append(kid)
                    subspace.add_terminal(inst.phi_dec[kid])
            n_exps += 1
            continue

        # Otherwise choose a materialized terminal to measure via CD-Joint + Safeguard!
        mat_arr = np.asarray(mat_terms, dtype=np.int64)
        phis_mat = inst.phi_obs[mat_arr]  # (T, d)
        costs_mat = np.ones(len(mat_arr), dtype=np.float64)

        # Base acquisition proposal: CD-Joint (or nuisance-balancing CD when local_projected + cancellable!)
        if ch_gamma is None:
            ch_gamma = np.zeros(r, dtype=np.float64)
            ch_gamma[0] = 1.0

        if proposal_mode == "nuisance_distracted":
            # Adversarial / misspecified proposal that greedily chases ambient uncertainty (argmax nu_x)
            # instead of decision contrasts — directly stress-testing ambient vs. contrast-space safeguards!
            vphis = phis_mat @ v_inv
            prop_pos = int(np.argmax(np.sum(phis_mat * vphis, axis=1)))
        elif beta_mode == "local_projected" and d_nuis > 0 and inst.kappa > 0.0:
            # Exact 1-step nuisance-balancing + variance-reduction score on projected-score bound
            q0 = w_inv @ ch_gamma
            var0 = max(1e-15, float(ch_gamma @ q0))
            cq0 = c_mat @ q0
            nuis0 = float(np.linalg.norm(cq0))
            u_m = inst.u_feats[mat_arr]
            v_m = inst.v_feats[mat_arr]
            wu_m = u_m @ w_inv  # (T, r)
            den_u = sig * sig + np.maximum(0.0, np.sum(u_m * wu_m, axis=1))
            proj_q = u_m @ q0  # (T,)
            dv = (proj_q * proj_q) / den_u
            # Updated ||C_{t+1} q_{t+1}||_2 after rank-1 update of C_t and W_t^{-1}
            # q_{t+1} = q0 - (proj_q / den_u) * wu_x, C_{t+1} = C_t + (1/sig^2) v_x u_x^T
            # C_{t+1} q_{t+1} = cq0 - (proj_q / den_u) * (C_t wu_x) + (1/sig^2) * v_x * (u_x^T q_{t+1})
            c_wu = wu_m @ c_mat.T  # (T, d_nuis)
            ux_q1 = proj_q * (sig * sig / den_u)  # (T,)
            cq1 = cq0[None, :] - (proj_q / den_u)[:, None] * c_wu + (ux_q1 * inv_sig2)[:, None] * v_m
            nuis1 = np.linalg.norm(cq1, axis=1)
            obj0 = b_eff * math.sqrt(var0) + inst.nuisance_bound_B * nuis0
            obj1 = b_eff * np.sqrt(np.maximum(0.0, var0 - dv)) + inst.nuisance_bound_B * nuis1
            prop_pos = int(np.argmax(obj0 - obj1))
        else:
            # Standard CD-Joint on active decision contrast g = U_true @ ch_gamma
            g_full = np.zeros(d, dtype=np.float64)
            g_full[:r] = ch_gamma
            vg = v_inv @ g_full
            vphis = phis_mat @ v_inv
            proj = phis_mat @ vg
            denom = sig * sig + np.maximum(0.0, np.sum(phis_mat * vphis, axis=1))
            prop_pos = int(np.argmax((proj * proj) / denom))

        # Apply the specified completeness safeguard (ambient B V11/V12 vs. contrast-space intrinsic rank!)
        # Note: stored precision uses scaled features phi / sig so V_t = lam I + sum (phi/sig)(phi/sig)^T
        c_rates, amb_rates, res_levs, _ = subspace.projected_info_and_gains(
            phis_mat / sig, v_inv, costs_mat
        )
        if guard_mode == "ambient":
            # Ambient information floor (B V11/V12)
            floor_val = compute_contrast_space_info_floor(epsilon, b_eff, 1.0, 0.0, vartheta=vartheta)
            if float(amb_rates[prop_pos]) < floor_val:
                best_fb = int(np.argmax(amb_rates))
                if float(amb_rates[best_fb]) >= floor_val:
                    prop_pos = best_fb
                    sg_interventions += 1
        else:
            # Exact Contrast-Space information floor (Program B intrinsic-rank contract!)
            kappa_nuis_t = float(np.max(res_levs)) if len(res_levs) > 0 else 0.0
            floor_val = compute_contrast_space_info_floor(epsilon, b_eff, 1.0, kappa_nuis_t, vartheta=vartheta)
            if float(c_rates[prop_pos]) < floor_val:
                best_fb = int(np.argmax(c_rates))
                if float(c_rates[best_fb]) >= floor_val:
                    prop_pos = best_fb
                    sg_interventions += 1

        chosen_tid = int(mat_arr[prop_pos])
        y_obs = _sample_obs(chosen_tid)
        _update(chosen_tid, y_obs)
        n_evals += 1

    # Final projected & ambient log-determinant information accumulation
    # Compute exact logdet(I_{C_*, T} / lam) on the realized union contrast subspace C_*!
    _, _, _, logdet_ic = subspace.projected_info_and_gains(
        inst.phi_obs[np.asarray(mat_terms, dtype=np.int64)] / sig, v_inv, np.ones(len(mat_terms))
    )
    proj_info = max(0.0, float(logdet_ic) - float(subspace.rank) * math.log(lam))
    tr = float(inst.regrets[rec_a])
    return IntrinsicContrastResult(
        policy=f"{guard_mode}__{beta_mode}",
        guard_mode=guard_mode,
        beta_mode=beta_mode,
        d=d,
        r_dim=r,
        d_nuis=d_nuis,
        kappa=inst.kappa,
        coupling_mode=inst.coupling_mode,
        discovery_mode=inst.discovery_mode,
        certified=bool(certified),
        recommended_root=int(rec_a),
        n_evaluations=int(n_evals) if certified else int(cap),
        n_expansions=int(n_exps),
        realized_union_rank=int(subspace.rank),
        proj_info_logdet=round(proj_info, 4),
        ambient_info_logdet=round(float(logdet_v_over_lam), 4),
        safeguard_interventions=int(sg_interventions),
        safeguard_rate=round(float(sg_interventions) / max(1, n_evals), 4),
        true_root_regret=round(tr, 6),
        false_certificate=bool(certified and tr > float(epsilon) + 1e-12),
        final_beta=round(float(final_beta), 4),
        total_runtime_s=round(time.perf_counter() - t0, 5),
    )


__all__ = [
    "IntrinsicContrastInstance",
    "IntrinsicContrastResult",
    "RevealedContrastSubspace",
    "build_intrinsic_contrast_instance",
    "compute_contrast_space_info_floor",
    "run_intrinsic_contrast_campaign",
]
