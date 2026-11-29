"""Program I (E2/E3) & Program II (B3): Lipschitz Residual Growing DAGs & Exact Finite-Catalog LP Oracle.

Additive module (never touches frozen ``dagcert/growing.py`` or ``dagcert/joint_cost_growing.py``):
  1. **Local Lipschitz Residual Geometry for Implicit Growing DAGs (Program I E2/E3):**
     Under ``mu(z) = phi(z)^T theta* + b(z)`` with independently justified local Lipschitz
     regularity ``|b(z) - b(y)| <= L * d(z, y)`` (and optional global amplitude ``|b(z)| <= xi_bar``):
       - Maintains anytime-valid per-terminal confidence intervals ``[l_mu(y), u_mu(y)]``
         for every measured terminal ``y in O_t`` using dynamic discovery-order error spending
         ``delta_k = (delta/2) / (k * (k + 1))`` (zero dependence on total |Z*|!).
       - Maintains a sound parameter confidence set ``E_t^safe = E_t^mis intersect B_2(S)``
         for ``theta*``.
       - Propagates observed intervals to ANY unvisited terminal ``z`` or frontier node ``v``
         (with center ``c_v`` and metric radius ``r_d(v)``):
           u_lip(v) = min_{y in O_t} ( u_mu(y) + sup_{theta in E_t^safe, phi in Phi(v)} (phi - phi_y)^T theta
                                       + L * (d(c_v, y) + r_d(v)) )
         yielding 100%-sound certification with complexity scaling with the covering number
         ``N(Z_bad(eps), eps / (2 L))`` rather than ``|Z*|``, and transitioning cleanly to
         the matching ``Omega(N)`` impossibility regime as ``L -> inf`` (unregulated spikes)!
     - Also implements the **query-span discovery rule** (Program II B2 repair): expands the
       active frontier whenever the active contrast has low V_t^{-1}-cosine alignment with
       all materialized terminals.
  2. **Exact Finite-Catalog Joint Discovery+Measurement LP Oracle (Program II B3):**
     Implements Program B V2/V3 exact occupation-flow LP (Theorem thm:v2-exact) with exact
     sufficient-state compression (V3) AND the V1 censored hybrid KL lower bound relaxation,
     enabling exact empirical optimality-gap audits for ``Joint-Cost CD-Joint`` vs. the
     information-theoretically optimal randomized policy!
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import time
from typing import Any, Callable, Sequence

import numpy as np
from scipy.optimize import linprog

from dagcert.growing import (
    GrowingLinearPosterior,
    GrowingPrefixDAG,
    ImplicitDAG,
    SubtreeEnvelope,
)


# =============================================================================
# 1. Local Lipschitz Residual Growing DAG Certifier & Runner (Program I E2/E3)
# =============================================================================


def _gaussian_mixture_ci_radius(n_obs: int, obs_std: float, delta_k: float, rho: float = 1.0) -> float:
    """Exact anytime-valid Gaussian mixture confidence radius for a scalar mean.

    With ``S_n = sum_{i=1}^n (Y_i - mu) / sigma`` and mixture variance ``rho^{-1}``:
        |S_n| <= sqrt((n + rho) * (log(1 + n / rho) + 2 log(2 / delta_k)))
    holds simultaneously for all ``n >= 1`` with probability >= 1 - delta_k!
    """
    if n_obs <= 0:
        return math.inf
    nf = float(n_obs)
    rad = math.sqrt((nf + rho) * (math.log(1.0 + nf / rho) + 2.0 * math.log(2.0 / max(1e-15, delta_k))))
    return float(obs_std) * rad / nf


@dataclass
class LipschitzGrowingResult:
    """Per-campaign record for Program I E2/E3 Lipschitz residual growing-DAG experiments."""

    policy: str
    lipschitz_L: float
    xi_bar: float
    n_candidate_leaves: int
    certified: bool
    recommended_root: int
    n_evaluations: int
    n_expansions: int
    n_unique_measured: int
    n_materialized_nodes: int
    n_materialized_terminals: int
    cert_regret_bound: float
    true_root_regret: float
    false_certificate: bool
    total_runtime_s: float
    stop_reason: str


class ImplicitSpatialGridDAG(ImplicitDAG):
    """Implicit binary/k-ary spatial search tree over [0, 1]^p with controlled residual regularity.

    Root has ``K`` actions; each action owns a compact spatial sub-region partitioned recursively
    up to depth ``D`` into ``branch^D`` terminals per action (``N = K * branch^D`` total leaves).
    True terminal reward is:
        mu(z) = phi(z)^T theta* + b(z)
    where ``phi(z)`` are known linear features (normalized spatial coordinates + bias),
    and ``b(z)`` is either:
      - a smooth ``L``-Lipschitz bump/ridge field (``|b(z) - b(y)| <= L ||x(z) - x(y)||_2``), OR
      - an adversarial unregulated hidden spike (``L = inf``, spike of height ``spike_amp``
        placed at one unknown leaf among ``N`` locations!).
    Each internal node's envelope gives its exact feature bounding box AND spatial center/radius
    (zero peeking at undiscovered children!).
    """

    def __init__(
        self,
        *,
        k_actions: int = 4,
        depth: int = 5,
        branch: int = 2,
        d_feat: int = 4,
        lipschitz_L: float = 0.05,
        xi_bar: float = 0.40,
        spike_mode: bool = False,
        spike_amp: float = 0.45,
        obs_std: float = 0.05,
        seed: int = 0,
    ) -> None:
        self.k_actions = int(k_actions)
        self.depth = int(depth)
        self.branch = int(branch)
        self._d = int(d_feat)
        self.lipschitz_L = float(lipschitz_L)
        self.xi_bar = float(xi_bar)
        self.spike_mode = bool(spike_mode)
        self.spike_amp = float(spike_amp)
        self.obs_std = float(obs_std)
        self.seed = int(seed)

        rng = np.random.default_rng(seed)
        # True linear parameter theta* with ||theta*||_2 <= 1.0
        raw_th = rng.normal(0.0, 1.0, size=self._d)
        raw_th[0] = abs(raw_th[0]) + 0.6  # clear action-0/1 separation signal
        self.theta_star = 0.85 * raw_th / max(1e-12, float(np.linalg.norm(raw_th)))

        # Assign each root action a distinct base feature offset + spatial domain [0, 1]
        self.action_bases = rng.uniform(-0.35, 0.35, size=(self.k_actions, self._d))
        # Make action 0 linearly favored by ~0.18 over action 1..K-1 before residuals
        self.action_bases[0] = 0.30 * self.theta_star / max(1e-12, float(np.linalg.norm(self.theta_star)))
        for a in range(1, self.k_actions):
            self.action_bases[a] = (0.08 - 0.03 * a) * self.theta_star / max(
                1e-12, float(np.linalg.norm(self.theta_star))
            ) + rng.normal(0.0, 0.08, size=self._d)

        # Residual bump centers (in [0, 1] per action)
        self.bump_centers = rng.uniform(0.15, 0.85, size=self.k_actions)
        self.bump_signs = rng.choice([-1.0, 1.0], size=self.k_actions)
        # Spike location (in a non-0 action if spike_mode=True, making hidden spike genuinely dangerous!)
        self.leaves_per_action = self.branch ** self.depth
        self.spike_action = int(rng.integers(1, self.k_actions))
        self.spike_leaf_idx = int(rng.integers(0, self.leaves_per_action))

        # Precompute exact true root regrets for audit (never accessed by algorithms!)
        self._true_action_vals = np.empty(self.k_actions, dtype=np.float64)
        for a in range(self.k_actions):
            best_v = -math.inf
            for idx in range(self.leaves_per_action):
                st = (a, self.depth, idx)
                v = self.true_mean(st)
                if v > best_v:
                    best_v = v
            self._true_action_vals[a] = best_v
        self._opt_val = float(np.max(self._true_action_vals))
        self._true_regrets = [max(0.0, self._opt_val - float(v)) for v in self._true_action_vals]

    @property
    def d(self) -> int:
        return self._d

    @property
    def feature_dim(self) -> int:
        return self._d

    @property
    def n_root_actions(self) -> int:
        return self.k_actions

    @property
    def total_leaf_count(self) -> int:
        return self.k_actions * self.leaves_per_action

    @property
    def n_total_leaves(self) -> int:
        return self.k_actions * self.leaves_per_action

    def root_state(self) -> Any:
        return ("ROOT",)

    def root_children(self) -> list[Any]:
        return [(a, 0, 0) for a in range(self.k_actions)]

    def true_root_values(self) -> np.ndarray:
        return self._true_action_vals.copy()

    def true_root_regrets(self) -> list[float]:
        return list(self._true_regrets)

    def _interval_of(self, state: Any) -> tuple[int, float, float]:
        a, dep, idx = state
        width = 1.0 / float(self.branch ** dep)
        lo = float(idx) * width
        return int(a), lo, lo + width

    def spatial_center_and_radius(self, state: Any) -> tuple[int, float, float]:
        """Exact spatial center x in [0, 1] and half-width r_d of node's subtree."""
        if state == ("ROOT",):
            return -1, 0.5, 0.5
        a, lo, hi = self._interval_of(state)
        return a, 0.5 * (lo + hi), 0.5 * (hi - lo)

    def _feature_of_x(self, a: int, x: float) -> np.ndarray:
        """Linear feature map phi(a, x) in R^d, linear/Lipschitz in x."""
        phi = self.action_bases[a].copy()
        # Smooth affine-in-x coordinates on dims 0..d-1
        phi[0] += 0.35 * (x - 0.5)
        if self._d >= 2:
            phi[1] += 0.25 * (0.5 - abs(x - 0.5))
        if self._d >= 3:
            phi[2] += 0.20 * (x - 0.5)
        if self._d >= 4:
            phi[3] += 0.15 * (1.0 - x)
        return phi

    def is_terminal(self, state: Any) -> bool:
        return state != ("ROOT",) and int(state[1]) >= self.depth

    def expand(self, state: Any) -> list[Any]:
        if state == ("ROOT",):
            return [(a, 0, 0) for a in range(self.k_actions)]
        a, dep, idx = state
        if dep >= self.depth:
            return []
        base = idx * self.branch
        return [(a, dep + 1, base + j) for j in range(self.branch)]

    def children(self, state: Any) -> list[Any]:
        return self.expand(state)

    def envelope(self, state: Any) -> SubtreeEnvelope:
        if state == ("ROOT",):
            return SubtreeEnvelope(
                kind="box",
                center=np.zeros(self._d, dtype=np.float64),
                box_half=np.ones(self._d, dtype=np.float64),
                residual=self.xi_bar,
            )
        a, lo, hi = self._interval_of(state)
        if self.is_terminal(state):
            xm = 0.5 * (lo + hi)
            return SubtreeEnvelope(
                kind="point",
                center=self._feature_of_x(a, xm),
                residual=0.0,
            )
        # Exact coordinate bounding box over x in [lo, hi] (checked at lo, hi, and 0.5 if in [lo, hi])
        pts = [self._feature_of_x(a, lo), self._feature_of_x(a, hi)]
        if lo < 0.5 < hi:
            pts.append(self._feature_of_x(a, 0.5))
        arr = np.stack(pts, axis=0)
        lo_f = np.min(arr, axis=0)
        hi_f = np.max(arr, axis=0)
        return SubtreeEnvelope(
            kind="box",
            center=0.5 * (lo_f + hi_f),
            box_half=0.5 * (hi_f - lo_f),
            residual=self.xi_bar,
        )

    def _residual_b(self, state: Any) -> float:
        a, dep, idx = state
        _, xm, _ = self.spatial_center_and_radius(state)
        if self.spike_mode:
            if a == self.spike_action and idx == self.spike_leaf_idx:
                return self.spike_amp
            return 0.0
        # Exact L-Lipschitz tent residual bounded in [-xi_bar, xi_bar]:
        #   b(a, x) = sign_a * min(xi_bar, L * max(0, 0.35 - |x - center_a|))
        # Slope is at most L everywhere in x!
        raw = self.lipschitz_L * max(0.0, 0.35 - abs(xm - float(self.bump_centers[a])))
        return float(self.bump_signs[a]) * min(self.xi_bar, raw)

    def true_mean(self, state: Any) -> float:
        a, lo, hi = self._interval_of(state)
        xm = 0.5 * (lo + hi)
        phi = self._feature_of_x(a, xm)
        return float(phi @ self.theta_star) + self._residual_b(state)


def run_lipschitz_growing_campaign(
    problem: ImplicitSpatialGridDAG,
    *,
    policy: str,
    epsilon: float = 0.03,
    delta: float = 0.05,
    max_steps: int = 1200,
    param_bound_s: float = 1.0,
    seed: int = 0,
    use_query_span_rule: bool = True,
) -> LipschitzGrowingResult:
    """Run growing-DAG certification comparing four residual-handling regimes:

      - ``uncalibrated_linear``: Assumes b(z) == 0 everywhere (breaks under residuals!).
      - ``global_xi``: Sound global worst-case residual ``|b(z)| <= xi_bar`` with
        misspecified radius ``beta_AY + (xi_bar / sigma) * sqrt(t)`` intersected with ``B_2(S)``.
      - ``local_lipschitz_cd``: Program I (E2) exact local Lipschitz residual propagation
        combining dynamic anytime-valid observed terminal CIs ``[l_mu(y), u_mu(y)]`` with
        ``|b(z) - b(y)| <= L * d(z, y)`` (and exact fallback to ``global_xi`` when ``L == inf``).
      - ``exhaustive_model_free``: Pure model-free expansion + per-leaf anytime-valid CIs
        (no linear model or Lipschitz sharing across leaves).
    """
    t0 = time.perf_counter()
    rng = np.random.default_rng(seed)
    prefix = GrowingPrefixDAG(problem)
    posterior = GrowingLinearPosterior(
        d=problem.d,
        obs_std=problem.obs_std,
        delta=delta / 2.0,
        prior_lambda=1.0,
        theta_norm_bound=param_bound_s,
        ellipsoid_mode="abbasi_yadkori",
    )

    # Per-terminal anytime-valid empirical statistics (dynamic spending delta_k = (delta/2)/(k(k+1)))
    obs_order: dict[int, int] = {}
    obs_count: dict[int, int] = {}
    obs_sum: dict[int, float] = {}
    obs_by_action: list[list[int]] = [[] for _ in range(problem.k_actions)]

    def _leaf_ci(tid: int) -> tuple[float, float]:
        n = obs_count.get(tid, 0)
        if n <= 0:
            return -math.inf, math.inf
        k_ord = obs_order[tid]
        del_k = (0.5 * delta) / float(k_ord * (k_ord + 1))
        rad = _gaussian_mixture_ci_radius(n, problem.obs_std, del_k, rho=1.0)
        mu_hat = obs_sum[tid] / float(n)
        return mu_hat - rad, mu_hat + rad

    def _safe_linear_bounds(diff_phi: np.ndarray, half_box: np.ndarray | None = None) -> tuple[float, float]:
        """Sound [lo, hi] for sup/inf_{theta in E_t^safe} phi^T theta where E_t^safe = E_t^mis cap B_2(S)."""
        # 1. Prior ball bound: |phi^T theta| <= S ||phi||_2
        norm_d = float(np.linalg.norm(diff_phi))
        ball_rad = param_bound_s * norm_d
        if half_box is not None:
            ball_rad += param_bound_s * float(np.linalg.norm(half_box))

        # 2. Ellipsoid bound
        th = posterior.theta_hat
        l_t = posterior.l_t
        if policy == "uncalibrated_linear":
            beta_eff = float(posterior.beta())
        else:
            # Sound misspecified self-normalized radius (Lattimore-Szepesvari-Weisz: beta_AY + xi_bar * sqrt(t))
            beta_eff = float(posterior.beta()) + problem.xi_bar * math.sqrt(float(posterior.n_obs))
        cen = float(diff_phi @ th)
        ell_rad = beta_eff * float(np.linalg.norm(l_t @ diff_phi))
        if half_box is not None:
            # Sound box slack: max_{u in [-h,h]} u^T (th + L v) <= sum h_j (|th_j| + beta_eff ||L_j||)
            col_norms = np.linalg.norm(l_t, axis=0)
            ell_rad += float(np.dot(half_box, np.abs(th) + beta_eff * col_norms))

        hi = min(ball_rad, cen + ell_rad)
        lo = max(-ball_rad, cen - ell_rad)
        return lo, hi

    def _node_bounds(nid: int) -> tuple[float, float, float, float, int]:
        """Return (lo_bound, hi_bound, stat_unc, struct_slack, anchor_tid) for node nid.

        Cleanly separates:
          - ``stat_unc``: statistical CI radius of the tightening anchor observation (shrinks
            by re-measuring ``anchor_tid``);
          - ``struct_slack``: structural/spatial propagation slack from ``anchor_tid`` to ``nid``
            (shrinks ONLY by expanding ``nid`` if frontier or directly measuring ``nid`` if terminal!).
        """
        st = prefix.id_to_state[nid]
        env = prefix.envelopes[nid]
        a_n, x_n, r_n = problem.spatial_center_and_radius(st)
        is_term = env.kind == "point"

        if policy == "exhaustive_model_free":
            if is_term and nid in obs_count:
                lo, hi = _leaf_ci(nid)
                return lo, hi, 0.5 * (hi - lo), 0.0, nid
            lo_lin, hi_lin = _safe_linear_bounds(env.center, env.box_half)
            hi = hi_lin + problem.xi_bar
            lo = lo_lin - problem.xi_bar
            if is_term:
                return lo, hi, 0.0, hi - lo, nid
            return lo, hi, 0.0, hi - lo, -1

        if policy == "uncalibrated_linear":
            lo, hi = _safe_linear_bounds(env.center, env.box_half)
            if is_term:
                return lo, hi, 0.5 * (hi - lo), 0.0, nid
            lo_c, hi_c = _safe_linear_bounds(env.center, None)
            stat_u = 0.5 * (hi_c - lo_c)
            struct_s = max(0.0, 0.5 * ((hi - lo) - (hi_c - lo_c)))
            return lo, hi, stat_u, struct_s, -1

        # Sound global xi baseline
        lo_g, hi_g = _safe_linear_bounds(env.center, env.box_half)
        hi = hi_g + problem.xi_bar
        lo = lo_g - problem.xi_bar
        hi_stat = 0.5 * (hi_g - lo_g)
        hi_struct = problem.xi_bar
        anchor = nid if is_term else -1

        if is_term and nid in obs_count:
            lo_c, hi_c = _leaf_ci(nid)
            if hi_c < hi:
                hi = hi_c
                hi_stat = 0.5 * (hi_c - lo_c)
                hi_struct = 0.0
                anchor = nid
            if lo_c > lo:
                lo = lo_c

        if policy == "local_lipschitz_cd" and math.isfinite(problem.lipschitz_L):
            # Program I (E2): exact local Lipschitz propagation from every observed terminal in same action!
            L = problem.lipschitz_L
            for y_id in obs_by_action[a_n]:
                y_st = prefix.id_to_state[y_id]
                _, x_y, _ = problem.spatial_center_and_radius(y_st)
                lo_y, hi_y = _leaf_ci(y_id)
                rad_y = 0.5 * (hi_y - lo_y)
                dist_xy = abs(x_n - x_y) + r_n
                phi_y = prefix.envelopes[y_id].center
                lo_diff, hi_diff = _safe_linear_bounds(env.center - phi_y, env.box_half)
                hi_prop = hi_y + hi_diff + L * dist_xy
                lo_prop = lo_y + lo_diff - L * dist_xy
                if hi_prop < hi:
                    hi = hi_prop
                    hi_stat = rad_y
                    hi_struct = max(0.0, 0.5 * (hi_diff - lo_diff)) + L * dist_xy
                    anchor = y_id
                if lo_prop > lo:
                    lo = lo_prop

        return lo, hi, hi_stat, hi_struct, anchor

    # Initial expansion: expand one left-most path per root action so every action has a witness
    n_exp = 0
    n_eval = 0
    for a_nid in list(prefix.frontier):
        curr = a_nid
        while curr in prefix.frontier:
            ch = prefix.expand_node(curr)
            n_exp += 1
            if not ch:
                break
            curr = ch[0]

    certified = False
    rec_root = 0
    cert_reg = math.inf
    stop_reason = "budget"

    for _step in range(int(max_steps)):
        # Evaluate all materialized sinks (terminals + frontier)
        sinks = list(prefix.terminals) + list(prefix.frontier)
        lo_map: dict[int, float] = {}
        hi_map: dict[int, float] = {}
        stat_map: dict[int, float] = {}
        struct_map: dict[int, float] = {}
        anchor_map: dict[int, int] = {}
        for nid in sinks:
            lo_v, hi_v, su_v, st_v, an_v = _node_bounds(nid)
            lo_map[nid] = lo_v
            hi_map[nid] = hi_v
            stat_map[nid] = su_v
            struct_map[nid] = st_v
            anchor_map[nid] = an_v

        # Exact shared-support rectangular regret check per root action
        best_a = 0
        best_reg = math.inf
        best_in_witness: dict[int, int] = {}
        best_out_challenger: dict[int, int] = {}

        for a in range(problem.k_actions):
            bit = 1 << a
            in_terms = [tid for tid in prefix.terminals if prefix.action_mask[tid] & bit]
            out_sinks = [nid for nid in sinks if not (prefix.action_mask[nid] & bit)]
            if not in_terms:
                reg_a = math.inf
                best_in_witness[a] = -1
                best_out_challenger[a] = out_sinks[0] if out_sinks else -1
            elif not out_sinks:
                reg_a = 0.0
                best_in_witness[a] = in_terms[0]
                best_out_challenger[a] = -1
            else:
                w_in = max(in_terms, key=lambda tid: lo_map[tid])
                z_out = max(out_sinks, key=lambda nid: hi_map[nid])
                reg_a = max(0.0, hi_map[z_out] - lo_map[w_in])
                best_in_witness[a] = w_in
                best_out_challenger[a] = z_out
            if reg_a < best_reg:
                best_reg = reg_a
                best_a = a

        cert_reg = float(best_reg)
        rec_root = int(best_a)
        if cert_reg <= float(epsilon):
            certified = True
            stop_reason = "certified"
            break

        # Choose candidate root: action with lowest current upper regret (or highest optimistic sink)
        b_t = best_a
        w_in = best_in_witness[b_t]
        z_out = best_out_challenger[b_t]

        # Decide whether to expand a frontier node or measure a terminal!
        did_expand = False
        # First check if an unexpanded frontier node inside b_t has higher optimistic ceiling than w_in
        in_front = [nid for nid in prefix.frontier if prefix.action_mask[nid] & (1 << b_t)]
        if in_front:
            best_in_f = max(in_front, key=lambda nid: hi_map[nid])
            if w_in < 0 or hi_map[best_in_f] > hi_map[w_in] + 0.5 * epsilon:
                prefix.expand_node(best_in_f)
                n_exp += 1
                did_expand = True

        if (not did_expand) and z_out in prefix.frontier:
            want_expand = False
            if policy == "exhaustive_model_free":
                want_expand = True
            elif struct_map[z_out] > max(stat_map[z_out], stat_map.get(w_in, 0.0), 0.25 * epsilon):
                # Structural/spatial propagation slack exceeds statistical noise => MUST expand!
                want_expand = True
            elif use_query_span_rule and w_in >= 0:
                g_act = prefix.envelopes[z_out].center - prefix.envelopes[w_in].center
                vg = posterior.v_inv @ g_act
                gn = math.sqrt(max(0.0, float(g_act @ vg)))
                if gn > 1e-12 and prefix.terminals:
                    phis = np.stack([prefix.envelopes[tid].center for tid in prefix.terminals], axis=0)
                    vphis = phis @ posterior.v_inv
                    p_norms = np.sqrt(np.maximum(1e-18, np.sum(phis * vphis, axis=1)))
                    cos_max = float(np.max(np.abs(phis @ vg) / (gn * p_norms)))
                    if cos_max < 0.25:
                        want_expand = True

            if want_expand:
                prefix.expand_node(z_out)
                n_exp += 1
                did_expand = True

        if did_expand:
            continue

        # Measure a materialized terminal!
        if policy == "uncalibrated_linear" and w_in >= 0 and z_out >= 0:
            g_act = prefix.envelopes[z_out].center - prefix.envelopes[w_in].center
            phis = np.stack([prefix.envelopes[tid].center for tid in prefix.terminals], axis=0)
            vg = posterior.v_inv @ g_act
            proj = phis @ vg
            denom = (problem.obs_std ** 2) + np.maximum(
                1e-18, np.sum(phis * (phis @ posterior.v_inv), axis=1)
            )
            tid = prefix.terminals[int(np.argmax((proj * proj) / denom))]
        else:
            # Measure whichever of (w_in, z_out if terminal, or z_out's tightening anchor) has
            # largest active uncertainty / unmeasured propagation slack!
            cand_terms: list[tuple[float, int]] = []
            if w_in >= 0 and w_in not in prefix.frontier:
                cand_terms.append((stat_map[w_in] + struct_map[w_in], w_in))
            if z_out >= 0 and z_out not in prefix.frontier:
                # If z_out is an unmeasured terminal with propagation slack, measuring z_out directly
                # eliminates its entire structural slack!
                if struct_map[z_out] > stat_map[z_out] or z_out not in obs_count:
                    cand_terms.append((stat_map[z_out] + struct_map[z_out] + 1e-6, z_out))
                else:
                    an_z = anchor_map[z_out]
                    cand_terms.append((stat_map[z_out], an_z if an_z >= 0 else z_out))
            elif z_out >= 0 and z_out in prefix.frontier:
                an_z = anchor_map[z_out]
                if an_z >= 0 and an_z not in prefix.frontier:
                    cand_terms.append((stat_map[z_out], an_z))
                else:
                    a_z, x_z, _ = problem.spatial_center_and_radius(prefix.id_to_state[z_out])
                    same_a = [t for t in prefix.terminals if prefix.action_mask[t] & (1 << a_z)]
                    if same_a:
                        nearest = min(
                            same_a,
                            key=lambda t: abs(
                                problem.spatial_center_and_radius(prefix.id_to_state[t])[1] - x_z
                            ),
                        )
                        cand_terms.append((stat_map[z_out] + 1e-3, nearest))
            if not cand_terms:
                tid = prefix.terminals[0]
            else:
                _, tid = max(cand_terms, key=lambda pair: (pair[0], -pair[1]))

        y_val = float(problem.true_mean(prefix.id_to_state[tid]) + rng.normal(0.0, problem.obs_std))
        n_eval += 1
        posterior.update(prefix.envelopes[tid].center, y_val, xi=0.0)
        if tid not in obs_order:
            obs_order[tid] = len(obs_order) + 1
            a_t, _, _ = problem.spatial_center_and_radius(prefix.id_to_state[tid])
            obs_by_action[a_t].append(tid)
        obs_count[tid] = obs_count.get(tid, 0) + 1
        obs_sum[tid] = obs_sum.get(tid, 0.0) + y_val

    regrets = problem.true_root_regrets()
    true_reg = float(regrets[rec_root])
    fc = bool(certified and true_reg > float(epsilon) + 1e-12)
    return LipschitzGrowingResult(
        policy=policy,
        lipschitz_L=float(problem.lipschitz_L),
        xi_bar=float(problem.xi_bar),
        n_candidate_leaves=problem.n_total_leaves,
        certified=certified,
        recommended_root=rec_root,
        n_evaluations=n_eval,
        n_expansions=n_exp,
        n_unique_measured=len(obs_count),
        n_materialized_nodes=len(prefix.id_to_state),
        n_materialized_terminals=len(prefix.terminals),
        cert_regret_bound=round(cert_reg, 6) if math.isfinite(cert_reg) else math.inf,
        true_root_regret=round(true_reg, 6),
        false_certificate=fc,
        total_runtime_s=round(time.perf_counter() - t0, 5),
        stop_reason=stop_reason,
    )


# =============================================================================
# 2. Exact Finite-Catalog Joint Discovery+Measurement LP Oracle (Program II B3)
# =============================================================================


@dataclass
class FiniteCatalogProblem:
    """Finite-catalog hidden-DAG joint discovery & measurement instance (Program B V2/V3).

    Specifies:
      - ``n_envs``: number of environments ``omega in {0, ..., E-1}``
      - ``actions``: list of possible output actions
      - ``correct_actions``: list of sets ``A_omega`` (allowing overlapping correct answers!)
      - ``legal_queries_fn(state) -> list[q]``: available structural or measurement queries
      - ``query_outcomes_fn(state, q) -> list[(reply, probs_over_envs)]``: conditional law
        ``K_omega(reply | state, q)`` (deterministic expansions have 0/1 probs)
      - ``next_state_fn(state, q, reply) -> next_state``: exact sufficient-state transition
      - ``query_cost_fn(q) -> float``: nonnegative cost of query ``q``
      - ``initial_state``: hashable root state
    """

    n_envs: int
    actions: tuple[int, ...]
    correct_actions: tuple[frozenset[int], ...]
    initial_state: Any
    legal_queries_fn: Callable[[Any], list[Any]]
    query_outcomes_fn: Callable[[Any, Any], list[tuple[Any, np.ndarray]]]
    next_state_fn: Callable[[Any, Any, Any], Any]
    query_cost_fn: Callable[[Any], float]


@dataclass
class ExactCatalogLPResult:
    """Result of Theorem thm:v2-exact occupation-flow LP."""

    optimal_cost: float
    env_costs: np.ndarray
    env_errors: np.ndarray
    n_states: int
    n_vars: int
    status: str
    policy_stop_probs: dict[Any, dict[int, float]]
    policy_query_probs: dict[Any, dict[Any, float]]


def solve_exact_finite_catalog_discovery_lp(
    problem: FiniteCatalogProblem,
    *,
    delta: float,
    horizon: int,
    objective: str = "minimax",
    env_weights: np.ndarray | None = None,
) -> ExactCatalogLPResult:
    """Solve Program B Theorem thm:v2-exact (with V3 sufficient-state compression) via HiGHS LP.

    Computes the EXACT optimal uniformly ``delta``-correct randomized policy over all
    interleaved discovery + measurement strategies up to depth ``horizon``!
    """
    n_e = problem.n_envs
    rho = np.full(n_e, 1.0 / float(n_e), dtype=np.float64)

    # BFS over reachable (depth, state) pairs with exact reference likelihoods ell_omega(s)
    # Using (depth, state) guarantees an acyclic DAG where every state's likelihood vector
    # is invariant across all histories reaching it (exact V3 sufficient-state compression!).
    root_key = (0, problem.initial_state)
    state_keys: list[tuple[int, Any]] = [root_key]
    key_to_idx: dict[tuple[int, Any], int] = {root_key: 0}
    # Likelihood ratio b_h(omega) / rho_omega = ell_omega(h) / ell_rho(h)
    ell_map: dict[tuple[int, Any], np.ndarray] = {root_key: np.ones(n_e, dtype=np.float64)}
    # Transitions: list of (parent_idx, q, child_idx, T_rho(y | s, q))
    transitions: list[tuple[int, Any, list[tuple[int, float]]]] = []
    legal_by_state: list[list[Any]] = []

    cursor = 0
    while cursor < len(state_keys):
        dep, st = state_keys[cursor]
        ell_s = ell_map[(dep, st)]
        ell_rho_s = float(np.dot(rho, ell_s))
        b_s = (rho * ell_s) / ell_rho_s  # reference posterior

        if dep >= int(horizon):
            legal_by_state.append([])
            cursor += 1
            continue

        qs = problem.legal_queries_fn(st)
        legal_by_state.append(qs)
        for q in qs:
            ch_list: list[tuple[int, float]] = []
            for reply, k_vec in problem.query_outcomes_fn(st, q):
                t_rho = float(np.dot(b_s, k_vec))
                if t_rho <= 1e-15:
                    continue
                nxt = problem.next_state_fn(st, q, reply)
                nxt_key = (dep + 1, nxt)
                if nxt_key not in key_to_idx:
                    key_to_idx[nxt_key] = len(state_keys)
                    state_keys.append(nxt_key)
                    ell_map[nxt_key] = ell_s * k_vec
                ch_list.append((key_to_idx[nxt_key], t_rho))
            transitions.append((cursor, q, ch_list))
        cursor += 1

    n_states = len(state_keys)
    # Build LP variables:
    #   - stop variables x_{s, a}^{stop} for each state s and action a
    #   - query variables x_{s, q}^{qry} for each (s, q) in transitions
    #   - optional minimax epigraph variable t (last index)
    stop_var_idx: dict[tuple[int, int], int] = {}
    qry_var_idx: dict[tuple[int, int], int] = {}  # (trans_idx) -> var_idx
    var_count = 0
    for s_idx in range(n_states):
        for a in problem.actions:
            stop_var_idx[(s_idx, a)] = var_count
            var_count += 1
    for t_idx in range(len(transitions)):
        qry_var_idx[(t_idx, 0)] = var_count
        var_count += 1

    is_minimax = objective == "minimax"
    t_var = var_count if is_minimax else -1
    if is_minimax:
        var_count += 1

    # Compute reweighting ratio w_s(omega) = ell_omega(s) / ell_rho(s) = b_s(omega) / rho_omega
    w_mat = np.empty((n_states, n_e), dtype=np.float64)
    for s_idx, sk in enumerate(state_keys):
        ell_s = ell_map[sk]
        w_mat[s_idx] = ell_s / float(np.dot(rho, ell_s))

    # Flow conservation equalities (Eq. eq:v2-flow):
    #   At root (s=0): sum_a x_{0,a}^{stop} + sum_q x_{0,q}^{qry} = 1
    #   At non-root s: sum_a x_{s,a}^{stop} + sum_q x_{s,q}^{qry} - sum_{(p,q)->s} T_rho * x_{p,q}^{qry} = 0
    from scipy.sparse import lil_matrix

    a_eq = lil_matrix((n_states, var_count), dtype=np.float64)
    b_eq = np.zeros(n_states, dtype=np.float64)
    b_eq[0] = 1.0
    for s_idx in range(n_states):
        for a in problem.actions:
            a_eq[s_idx, stop_var_idx[(s_idx, a)]] = 1.0
    for t_idx, (p_idx, _q, ch_list) in enumerate(transitions):
        v_idx = qry_var_idx[(t_idx, 0)]
        a_eq[p_idx, v_idx] += 1.0
        for c_idx, t_rho in ch_list:
            a_eq[c_idx, v_idx] -= t_rho

    # Error inequalities E_omega(x) <= delta (n_e rows) + optional minimax cost rows C_omega(x) - t <= 0
    n_ub = n_e + (n_e if is_minimax else 0)
    a_ub = lil_matrix((n_ub, var_count), dtype=np.float64)
    b_ub = np.zeros(n_ub, dtype=np.float64)
    for om in range(n_e):
        b_ub[om] = float(delta)
        for s_idx in range(n_states):
            w_so = float(w_mat[s_idx, om])
            if w_so <= 0.0:
                continue
            for a in problem.actions:
                if a not in problem.correct_actions[om]:
                    a_ub[om, stop_var_idx[(s_idx, a)]] = w_so

    # Cost matrix per environment
    c_env_rows = np.zeros((n_e, var_count), dtype=np.float64)
    for t_idx, (p_idx, q, _ch) in enumerate(transitions):
        v_idx = qry_var_idx[(t_idx, 0)]
        cq = float(problem.query_cost_fn(q))
        c_env_rows[:, v_idx] = w_mat[p_idx] * cq

    if is_minimax:
        for om in range(n_e):
            nz = np.flatnonzero(c_env_rows[om] > 0.0)
            for v_idx in nz:
                a_ub[n_e + om, int(v_idx)] = float(c_env_rows[om, v_idx])
            a_ub[n_e + om, t_var] = -1.0
        c_obj = np.zeros(var_count, dtype=np.float64)
        c_obj[t_var] = 1.0
    else:
        eta = (
            np.full(n_e, 1.0 / float(n_e), dtype=np.float64)
            if env_weights is None
            else np.asarray(env_weights, dtype=np.float64)
        )
        eta = eta / float(np.sum(eta))
        c_obj = eta @ c_env_rows

    res = linprog(
        c=c_obj,
        A_ub=a_ub.tocsc(),
        b_ub=b_ub,
        A_eq=a_eq.tocsc(),
        b_eq=b_eq,
        bounds=(0.0, None),
        method="highs",
    )
    if not res.success or res.x is None:
        return ExactCatalogLPResult(
            optimal_cost=math.inf,
            env_costs=np.full(n_e, math.inf),
            env_errors=np.ones(n_e),
            n_states=n_states,
            n_vars=var_count,
            status=f"failed:{res.message}",
            policy_stop_probs={},
            policy_query_probs={},
        )

    x_sol = np.maximum(0.0, np.asarray(res.x, dtype=np.float64))
    env_costs = c_env_rows @ x_sol
    env_errors = np.asarray((a_ub.tocsc()[:n_e, :] @ x_sol)).ravel()

    # Reconstruct exact behavioral policy kernels at reachable states
    stop_probs: dict[Any, dict[int, float]] = {}
    qry_probs: dict[Any, dict[Any, float]] = {}
    trans_by_parent: dict[int, list[tuple[int, Any]]] = {}
    for t_idx, (p_idx, q, _) in enumerate(transitions):
        trans_by_parent.setdefault(p_idx, []).append((t_idx, q))

    for s_idx, sk in enumerate(state_keys):
        r_s = sum(float(x_sol[stop_var_idx[(s_idx, a)]]) for a in problem.actions) + sum(
            float(x_sol[qry_var_idx[(t_idx, 0)]]) for t_idx, _ in trans_by_parent.get(s_idx, [])
        )
        if r_s > 1e-12:
            stop_probs[sk] = {
                a: float(x_sol[stop_var_idx[(s_idx, a)]]) / r_s for a in problem.actions
            }
            qry_probs[sk] = {
                q: float(x_sol[qry_var_idx[(t_idx, 0)]]) / r_s
                for t_idx, q in trans_by_parent.get(s_idx, [])
            }

    return ExactCatalogLPResult(
        optimal_cost=float(res.fun),
        env_costs=env_costs,
        env_errors=env_errors,
        n_states=n_states,
        n_vars=var_count,
        status="optimal",
        policy_stop_probs=stop_probs,
        policy_query_probs=qry_probs,
    )


def build_address_box_catalog(
    *,
    n_boxes: int = 4,
    probe_error: float = 0.15,
    c_exp: float = 1.0,
    c_meas: float = 1.0,
    max_probe_reps: int = 2,
) -> tuple[FiniteCatalogProblem, list[tuple[int, tuple[int, ...]]]]:
    """Build Program B's noisy address-box hidden-DAG catalog for exact LP vs. heuristic comparison.

    An environment ``omega = (j, b)`` consists of:
      - hidden address ``j in {0, ..., M-1}`` (with ``M = 2^d_bits``)
      - box bits ``b in {0, 1}^M`` (restricted to at most 1 active box or full ``{0,1}^M`` for M<=4)
    Queries:
      - ``("meas", bit_idx)``: noisy binary measurement of bit ``j_ell`` with flip probability
        ``probe_error`` (can be repeated up to ``max_probe_reps`` times per bit!)
      - ``("exp", box_i)``: deterministic structural expansion revealing ``b_i in {0, 1}`` (once!)
    Action 1 is optimal iff ``b_j == 1``; action 0 is optimal iff ``b_j == 0`` (baseline 1/2).
    """
    d_bits = int(round(math.log2(n_boxes)))
    assert (1 << d_bits) == n_boxes, "n_boxes must be a power of 2"

    # For M <= 4 use rich sparse+dense catalog: all b with sum(b) <= 1 (M+1 vectors) -> M*(M+1) envs
    # Wait: include all b in {0,1}^M when M=2 (8 envs) and sum(b)<=1 when M>=4 (20 envs for M=4)
    envs: list[tuple[int, tuple[int, ...]]] = []
    if n_boxes <= 2:
        b_list = [tuple((mask >> i) & 1 for i in range(n_boxes)) for mask in range(1 << n_boxes)]
    else:
        b_list = [tuple(0 for _ in range(n_boxes))]
        for i in range(n_boxes):
            b_list.append(tuple(1 if k == i else 0 for k in range(n_boxes)))
    for j in range(n_boxes):
        for b in b_list:
            envs.append((j, b))

    correct = tuple(frozenset([int(b[j])]) for (j, b) in envs)
    # Sufficient state: (exp_replies_tuple of -1/0/1 len M, meas_counts tuple of (n_0, n_1) len d_bits)
    init_state = (tuple(-1 for _ in range(n_boxes)), tuple((0, 0) for _ in range(d_bits)))

    def legal_queries(state: Any) -> list[Any]:
        exp_rep, meas_cnt = state
        qs: list[Any] = []
        for ell in range(d_bits):
            if meas_cnt[ell][0] + meas_cnt[ell][1] < max_probe_reps:
                qs.append(("meas", ell))
        for i in range(n_boxes):
            if exp_rep[i] == -1:
                qs.append(("exp", i))
        return qs

    def query_outcomes(state: Any, q: Any) -> list[tuple[Any, np.ndarray]]:
        kind, idx = q
        if kind == "exp":
            p0 = np.array([1.0 if b[idx] == 0 else 0.0 for (_j, b) in envs], dtype=np.float64)
            p1 = 1.0 - p0
            return [(0, p0), (1, p1)]
        # Noisy bit measurement of bit idx of j
        p1 = np.array(
            [
                (1.0 - probe_error) if ((j >> idx) & 1) == 1 else probe_error
                for (j, _b) in envs
            ],
            dtype=np.float64,
        )
        p0 = 1.0 - p1
        return [(0, p0), (1, p1)]

    def next_state(state: Any, q: Any, reply: Any) -> Any:
        exp_rep, meas_cnt = state
        kind, idx = q
        if kind == "exp":
            er = list(exp_rep)
            er[idx] = int(reply)
            return (tuple(er), meas_cnt)
        mc = list(meas_cnt)
        c0, c1 = mc[idx]
        mc[idx] = (c0 + (1 if reply == 0 else 0), c1 + (1 if reply == 1 else 0))
        return (exp_rep, tuple(mc))

    def query_cost(q: Any) -> float:
        return float(c_exp) if q[0] == "exp" else float(c_meas)

    prob = FiniteCatalogProblem(
        n_envs=len(envs),
        actions=(0, 1),
        correct_actions=correct,
        initial_state=init_state,
        legal_queries_fn=legal_queries,
        query_outcomes_fn=query_outcomes,
        next_state_fn=next_state,
        query_cost_fn=query_cost,
    )
    return prob, envs


__all__ = [
    "ExactCatalogLPResult",
    "FiniteCatalogProblem",
    "ImplicitSpatialGridDAG",
    "LipschitzGrowingResult",
    "build_address_box_catalog",
    "run_lipschitz_growing_campaign",
    "solve_exact_finite_catalog_discovery_lp",
]
