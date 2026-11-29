"""Program IV (Program D): Adversarial MIN--MAX Root Certification & Active Acquisition.

Additive module implementing the complete mathematical & algorithmic framework of Program D:
  1. **Finite Alternating MIN--MAX DAGs (`MinMaxDAG`)** with arbitrary transposition sharing,
     exact topological value evaluation, and minimal winning-set (W_a) / blocking-set (H_a)
     antichain extraction with automatic winning--blocking label cancellation (W cap H != empty => <= 0).
  2. **Opposing-Mixture Conic Duality Solver (`solve_opposing_mixture_conic`)**:
     Solves
       D_C(W, H) = min_{p in Delta(W), q in Delta(H)} [ g_{p,q}^T m + beta ||L^T g_{p,q}||_2 ]
     to certified primal-dual precision, with exact Caratheodory fiber sparsity pruning
     (|supp(p)| + |supp(q)| <= rank(L) + 2, Lemma lem:fiber!).
  3. **Exact Planar d=2 Algebraic Ellipsoid Oracle (`solve_exact_planar_minmax_ellipsoid`)**:
     Exact rational-arithmetic implementation of Program D V4 Theorem thm:v4-finite
     (<= 1 + 2M(M-1) quadratic-surd preimage circle candidates) AND independent checker
     implementing both reductions of Theorem thm:v4-signboth!
  4. **Sound Higher-d MIN--MAX Certifiers (`certify_minmax_action`)**:
     - ``exact_opposing``: exact over all non-intersecting (W, H) pairs.
     - ``tractable_relaxation``: 100%-sound polynomial-time affine-strategy relaxation
       retaining shared-outcome cancellation and opposing-mixture optimization without
       full antichain enumeration!
     - ``marginal_interval``: baseline marginal interval propagation through MIN/MAX nodes.
  5. **Active MIN--MAX Acquisition Policies**:
     - ``opposing_mixture_cd``: contrast-directed acquisition targeting g* = Phi_W p* - Phi_H q*.
     - ``marginal_minmax_lucb``: marginal interval MIN--MAX LUCB baseline.
     - ``best_leaf``: standard outcome-identification baseline.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any, Sequence

import numpy as np


# =============================================================================
# 1. Alternating MIN--MAX DAG with Transposition Sharing & Antichain Extraction
# =============================================================================


class MinMaxDAG:
    """Finite alternating MIN--MAX DAG with terminal feature vectors in R^d.

    Nodes are indexed ``0..n_nodes-1`` with root ``0`` of type ``"MAX"``.
    ``node_type[u]`` is one of ``"MAX"``, ``"MIN"``, ``"LEAF"``.
    Root actions correspond to ``children[0]`` (indices ``0..K-1``).
    Terminals are indexed ``0..M-1`` with feature matrix ``phi`` of shape ``(M, d)``
    and mapping ``node_to_leaf[u]``.
    """

    def __init__(
        self,
        *,
        node_types: Sequence[str],
        children: Sequence[Sequence[int]],
        phi: np.ndarray,
        node_to_leaf: dict[int, int],
    ) -> None:
        self.node_types = tuple(str(t) for t in node_types)
        self.children = tuple(tuple(int(c) for c in ch) for ch in children)
        self.n_nodes = len(self.node_types)
        self.phi = np.asarray(phi, dtype=np.float64)
        self.m, self.d = self.phi.shape
        self.node_to_leaf = dict(node_to_leaf)
        self.leaf_to_node = {lf: nd for nd, lf in self.node_to_leaf.items()}
        self.k_actions = len(self.children[0])
        self._topo = self._compute_bottom_up_topo()
        self._winning_cache: dict[int, tuple[frozenset[int], ...]] | None = None
        self._blocking_cache: dict[int, tuple[frozenset[int], ...]] | None = None

    def _compute_bottom_up_topo(self) -> tuple[int, ...]:
        visited = [False] * self.n_nodes
        order: list[int] = []

        def dfs(u: int) -> None:
            visited[u] = True
            for c in self.children[u]:
                if not visited[c]:
                    dfs(c)
            order.append(u)

        dfs(0)
        return tuple(order)

    def eval_values_from_leaf_payoffs(self, leaf_vals: np.ndarray) -> np.ndarray:
        """Bottom-up exact DP value of every node given length-M terminal payoffs."""
        vals = np.empty(self.n_nodes, dtype=np.float64)
        for u in self._topo:
            nt = self.node_types[u]
            if nt == "LEAF":
                vals[u] = float(leaf_vals[self.node_to_leaf[u]])
            elif nt == "MAX":
                vals[u] = max(vals[c] for c in self.children[u])
            else:
                vals[u] = min(vals[c] for c in self.children[u])
        return vals

    def eval_root_regrets(self, theta: np.ndarray) -> np.ndarray:
        """Exact root action regrets r_theta(a) = V_theta(root) - V_theta(ch[0][a])."""
        leaf_vals = self.phi @ np.asarray(theta, dtype=np.float64)
        vals = self.eval_values_from_leaf_payoffs(leaf_vals)
        v_root = float(vals[0])
        return np.array([max(0.0, v_root - float(vals[c])) for c in self.children[0]], dtype=np.float64)

    def eval_marginal_intervals(
        self, lower: np.ndarray, upper: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Propagate marginal leaf intervals [l_z, u_z] bottom-up through MIN and MAX nodes.

        Returns ``(node_lo, node_hi, action_regrets)``.
        """
        n_lo = np.empty(self.n_nodes, dtype=np.float64)
        n_hi = np.empty(self.n_nodes, dtype=np.float64)
        for u in self._topo:
            nt = self.node_types[u]
            if nt == "LEAF":
                lf = self.node_to_leaf[u]
                n_lo[u] = float(lower[lf])
                n_hi[u] = float(upper[lf])
            elif nt == "MAX":
                n_lo[u] = max(n_lo[c] for c in self.children[u])
                n_hi[u] = max(n_hi[c] for c in self.children[u])
            else:
                n_lo[u] = min(n_lo[c] for c in self.children[u])
                n_hi[u] = min(n_hi[c] for c in self.children[u])
        root_ch = self.children[0]
        regs = np.empty(self.k_actions, dtype=np.float64)
        for a in range(self.k_actions):
            rivals_hi = max(
                (float(n_hi[root_ch[b]]) for b in range(self.k_actions) if b != a),
                default=-math.inf,
            )
            regs[a] = max(0.0, rivals_hi - float(n_lo[root_ch[a]]))
        return n_lo, n_hi, regs

    @staticmethod
    def _minimize_antichain(sets: Sequence[frozenset[int]]) -> tuple[frozenset[int], ...]:
        """Keep inclusion-minimal sets only."""
        uniq = sorted(set(sets), key=len)
        minimal: list[frozenset[int]] = []
        for s in uniq:
            if not any(m <= s for m in minimal):
                minimal.append(s)
        return tuple(minimal)

    @classmethod
    def _cross_union(
        cls, families: Sequence[tuple[frozenset[int], ...]], max_sets: int = 512
    ) -> tuple[frozenset[int], ...]:
        cur: tuple[frozenset[int], ...] = (frozenset(),)
        for fam in families:
            nxt: list[frozenset[int]] = []
            for s1 in cur:
                for s2 in fam:
                    nxt.append(s1 | s2)
            cur = cls._minimize_antichain(nxt)
            if len(cur) > max_sets:
                raise OverflowError(f"Antichain size exceeded {max_sets}")
        return cur

    def winning_and_blocking_families(
        self, max_sets: int = 512
    ) -> tuple[dict[int, tuple[frozenset[int], ...]], dict[int, tuple[frozenset[int], ...]]]:
        """Compute exact minimal winning-set W_u and blocking-set H_u families for all nodes."""
        if self._winning_cache is not None and self._blocking_cache is not None:
            return self._winning_cache, self._blocking_cache
        w_fam: dict[int, tuple[frozenset[int], ...]] = {}
        h_fam: dict[int, tuple[frozenset[int], ...]] = {}
        for u in self._topo:
            nt = self.node_types[u]
            if nt == "LEAF":
                s = (frozenset([self.node_to_leaf[u]]),)
                w_fam[u] = s
                h_fam[u] = s
            elif nt == "MAX":
                all_w = [s for c in self.children[u] for s in w_fam[c]]
                w_fam[u] = self._minimize_antichain(all_w)
                h_fam[u] = self._cross_union([h_fam[c] for c in self.children[u]], max_sets=max_sets)
            else:
                w_fam[u] = self._cross_union([w_fam[c] for c in self.children[u]], max_sets=max_sets)
                all_h = [s for c in self.children[u] for s in h_fam[c]]
                h_fam[u] = self._minimize_antichain(all_h)
        self._winning_cache = w_fam
        self._blocking_cache = h_fam
        return w_fam, h_fam


def generate_random_minmax_dag(
    *,
    k_actions: int = 3,
    depth: int = 3,
    branch: int = 2,
    d_feat: int = 4,
    transposition_rho: float = 0.5,
    feature_corr: float = 0.5,
    seed: int = 0,
) -> tuple[MinMaxDAG, np.ndarray]:
    """Generate an alternating MAX-MIN-... DAG with controlled depth, transposition sharing & correlation.

    Depth ``D`` counts layers below the MAX root (so ``D=2`` is MAX -> MIN -> LEAF;
    ``D=3`` is MAX -> MIN -> MAX -> LEAF; ``D=4`` is MAX -> MIN -> MAX -> MIN -> LEAF).
    ``transposition_rho in [0, 1]`` controls the fraction of non-first children at each layer
    that merge into an existing node at the same layer (creating shared outcomes across branches!).
    Returns ``(dag, theta_star)``.
    """
    rng = np.random.default_rng(seed)
    node_types: list[str] = ["MAX"]
    children: list[list[int]] = [[]]

    # Layer 1: K root actions (MIN nodes if depth >= 2 else LEAF)
    layer_nodes: list[list[int]] = [[0]]
    cur_layer: list[int] = []
    for _ in range(k_actions):
        nid = len(node_types)
        node_types.append("LEAF" if depth == 1 else "MIN")
        children.append([])
        children[0].append(nid)
        cur_layer.append(nid)
    layer_nodes.append(cur_layer)

    # Layers 2..depth
    for lay in range(2, depth + 1):
        is_leaf_layer = lay == depth
        nt = "LEAF" if is_leaf_layer else ("MAX" if lay % 2 == 0 else "MIN")
        prev_layer = layer_nodes[-1]
        new_layer: list[int] = []
        # Create a shared pool of target nodes whose size shrinks with transposition_rho
        raw_slots = len(prev_layer) * branch
        min_pool = max(branch + 1, int(math.ceil(raw_slots * (1.0 - 0.72 * transposition_rho))))
        pool_size = max(branch + 1, min(raw_slots, min_pool))
        for _ in range(pool_size):
            nid = len(node_types)
            node_types.append(nt)
            children.append([])
            new_layer.append(nid)
        # Assign distinct children to every parent in prev_layer
        cursor = 0
        for p_idx, p_node in enumerate(prev_layer):
            chosen: list[int] = []
            for j in range(branch):
                if j == 0 or rng.random() > transposition_rho:
                    cand = new_layer[cursor % pool_size]
                    cursor += 1
                else:
                    # Merge into a node from another subtree (creates genuine cross-action sharing!)
                    cand = int(rng.choice(new_layer))
                if cand in chosen:
                    # Pick an unused node in new_layer
                    unused = [u for u in new_layer if u not in chosen]
                    cand = int(rng.choice(unused)) if unused else cand
                chosen.append(cand)
            children[p_node] = chosen
        # Keep only reachable nodes
        layer_nodes.append(new_layer)

    # Prune any unreachable nodes and remap compactly
    reach = [False] * len(node_types)

    def mark(u: int) -> None:
        if reach[u]:
            return
        reach[u] = True
        for c in children[u]:
            mark(c)

    mark(0)
    old_to_new: dict[int, int] = {}
    c_types: list[str] = []
    c_children: list[list[int]] = []
    for u in range(len(node_types)):
        if reach[u]:
            old_to_new[u] = len(c_types)
            c_types.append(node_types[u])
            c_children.append([])
    for u, nu in old_to_new.items():
        c_children[nu] = [old_to_new[c] for c in children[u]]

    leaf_nodes = [u for u, nt in enumerate(c_types) if nt == "LEAF"]
    m_leaves = len(leaf_nodes)
    node_to_leaf = {u: idx for idx, u in enumerate(leaf_nodes)}

    # Correlated feature vectors in R^d
    base_dir = rng.normal(0.0, 1.0, size=d_feat)
    base_dir /= max(1e-12, float(np.linalg.norm(base_dir)))
    raw = rng.normal(0.0, 1.0, size=(m_leaves, d_feat))
    raw /= np.maximum(1e-12, np.linalg.norm(raw, axis=1, keepdims=True))
    phi = math.sqrt(max(0.0, feature_corr)) * base_dir[None, :] + math.sqrt(
        max(0.0, 1.0 - feature_corr)
    ) * raw
    # Normalize rows to unit norm
    phi /= np.maximum(1e-12, np.linalg.norm(phi, axis=1, keepdims=True))

    theta_star = rng.normal(0.0, 1.0, size=d_feat)
    theta_star = 0.8 * theta_star / max(1e-12, float(np.linalg.norm(theta_star)))
    dag = MinMaxDAG(
        node_types=c_types,
        children=c_children,
        phi=phi,
        node_to_leaf=node_to_leaf,
    )
    return dag, theta_star


# =============================================================================
# 2. Opposing-Mixture Conic Duality Solver + Tight r+2 Fiber Pruning (lem:fiber)
# =============================================================================


@dataclass
class OpposingMixtureRes:
    """Solution of D_C(W, H) = min_{p in Delta(W), q in Delta(H)} [g_{p,q}^T m + beta ||L^T g_{p,q}||_2]."""

    value: float         # certified upper bound (dual value)
    primal_lb: float     # certified lower bound from feasible theta in C
    p_weights: np.ndarray
    q_weights: np.ndarray
    contrast_g: np.ndarray
    total_support: int


def prune_opposing_mixture_fiber(
    phi_w: np.ndarray,
    phi_h: np.ndarray,
    p: np.ndarray,
    q: np.ndarray,
    m: np.ndarray,
    l_mat: np.ndarray,
    *,
    tol: float = 1e-12,
) -> tuple[np.ndarray, np.ndarray]:
    """Exact Caratheodory fiber pruning (Lemma lem:fiber): |supp(p)| + |supp(q)| <= rank(L) + 2.

    Preserves the exact uncertainty vector ``L^T (Phi_W^T p - Phi_H^T q)`` AND does not
    increase the linear center ``m^T (Phi_W^T p - Phi_H^T q)`` while eliminating atoms until
    the fiber linear system has no nontrivial kernel!
    """
    pw = p.copy()
    qh = q.copy()
    # Map features into (rank(L) + 2)-dimensional constraint space:
    #   - L^T g_w, L^T g_h  (projected to orthonormal basis of col(L^T) of dim r)
    #   - 1^T p = 1, 1^T q = 1
    # Note: we allow linear term m^T g to decrease (or stay equal) along nullspace direction!
    u_l, s_l, _ = np.linalg.svd(l_mat.T, full_matrices=False)
    r_tol = 1e-11 * max(1.0, float(s_l[0]) if len(s_l) else 1.0)
    r_eff = int(np.sum(s_l > r_tol))
    # Reduced L projection: (r_eff, d)
    l_red = u_l[:, :r_eff].T @ l_mat.T if r_eff > 0 else np.zeros((0, l_mat.shape[0]), dtype=np.float64)

    for _ in range(len(pw) + len(qh) + 5):
        sp = np.flatnonzero(pw > tol)
        sq = np.flatnonzero(qh > tol)
        if len(sp) + len(sq) <= r_eff + 2:
            break
        n_a = len(sp) + len(sq)
        # Homogeneous system A_hom * delta = 0 of shape (r_eff + 2, n_a):
        #   sum_{i in sp} delta_p_i * (l_red phi_{W,i}) - sum_{j in sq} delta_q_j * (l_red phi_{H,j}) = 0
        #   sum delta_p_i = 0,   sum delta_q_j = 0
        a_hom = np.zeros((r_eff + 2, n_a), dtype=np.float64)
        if r_eff > 0:
            a_hom[:r_eff, : len(sp)] = l_red @ phi_w[sp].T
            a_hom[:r_eff, len(sp) :] = -(l_red @ phi_h[sq].T)
        a_hom[r_eff, : len(sp)] = 1.0
        a_hom[r_eff + 1, len(sp) :] = 1.0

        _, sv, vt = np.linalg.svd(a_hom, full_matrices=True)
        # Null vector exists since n_a > r_eff + 2
        delta = vt[-1]
        if float(np.max(np.abs(delta))) <= 1e-14:
            break
        dp = delta[: len(sp)]
        dq = delta[len(sp) :]
        # Orient delta so linear center m^T (Phi_W^T dp - Phi_H^T dq) <= 0
        dm = float((phi_w[sp] @ m) @ dp - (phi_h[sq] @ m) @ dq)
        if dm > 0.0:
            dp = -dp
            dq = -dq
        # Max step t >= 0 keeping pw[sp] + t*dp >= 0 and qh[sq] + t*dq >= 0
        t_max = math.inf
        for idx_i, val in enumerate(dp):
            if val < -1e-14:
                t_max = min(t_max, -float(pw[sp[idx_i]]) / float(val))
        for idx_j, val in enumerate(dq):
            if val < -1e-14:
                t_max = min(t_max, -float(qh[sq[idx_j]]) / float(val))
        if not math.isfinite(t_max) or t_max <= 0.0:
            break
        pw[sp] = np.maximum(0.0, pw[sp] + t_max * dp)
        qh[sq] = np.maximum(0.0, qh[sq] + t_max * dq)
        pw[pw <= tol] = 0.0
        qh[qh <= tol] = 0.0
        if float(np.sum(pw)) > 0.0:
            pw /= float(np.sum(pw))
        if float(np.sum(qh)) > 0.0:
            qh /= float(np.sum(qh))
    return pw, qh


def solve_opposing_mixture_conic(
    phi_w: np.ndarray,
    phi_h: np.ndarray,
    m: np.ndarray,
    l_mat: np.ndarray,
    beta: float,
    *,
    max_iter: int = 250,
    tol: float = 1e-9,
    prune_fiber: bool = True,
) -> OpposingMixtureRes:
    """Solve D_C(W, H) = min_{p in Delta(W), q in Delta(H)} [g^T m + beta ||L^T g||_2].

    Uses exact product-simplex Away-Step Frank-Wolfe with exact 1-D line search on the
    convex smooth/SOC objective, certified by the feasible primal lower bound at
    ``theta = m + beta * L u``.
    """
    nw = phi_w.shape[0]
    nh = phi_h.shape[0]
    mw = phi_w @ m
    mh = phi_h @ m
    lw = phi_w @ l_mat  # (nw, d)
    lh = phi_h @ l_mat  # (nh, d)

    # Best vertex pair warm-start
    g_m_mat = mw[:, None] - mh[None, :]
    # Norm ||lw_i - lh_j||_2
    diff_l = lw[:, None, :] - lh[None, :, :]
    norm_mat = np.linalg.norm(diff_l, axis=2)
    val_mat = g_m_mat + float(beta) * norm_mat
    bi, bj = np.unravel_index(int(np.argmin(val_mat)), (nw, nh))

    p = np.zeros(nw, dtype=np.float64)
    q = np.zeros(nh, dtype=np.float64)
    p[bi] = 1.0
    q[bj] = 1.0

    def _eval(pv: np.ndarray, qv: np.ndarray) -> tuple[float, float, np.ndarray]:
        mu_g = float(pv @ mw - qv @ mh)
        lg = pv @ lw - qv @ lh
        nrm = float(np.linalg.norm(lg))
        return mu_g + float(beta) * nrm, nrm, lg

    cur_val, cur_nrm, cur_lg = _eval(p, q)
    best_lb = -math.inf

    if nw == 1 and nh == 1:
        u_dir = cur_lg / cur_nrm if cur_nrm > 1e-15 else np.zeros_like(cur_lg)
        theta_f = m + float(beta) * (l_mat @ u_dir)
        lb = float(np.min(phi_w @ theta_f) - np.max(phi_h @ theta_f))
        return OpposingMixtureRes(
            value=cur_val,
            primal_lb=lb,
            p_weights=p,
            q_weights=q,
            contrast_g=phi_w[0] - phi_h[0],
            total_support=2,
        )

    for _it in range(int(max_iter)):
        # Subgradient wrt (p, q):
        #   grad_p = mw + beta * (lw @ u),   grad_q = -(mh + beta * (lh @ u))
        if cur_nrm > 1e-14:
            u_dir = cur_lg / cur_nrm
        else:
            # Zero uncertainty norm => exact primal certificate at theta = m!
            u_dir = np.zeros_like(cur_lg)
        theta_f = m + float(beta) * (l_mat @ u_dir)
        pw_val = phi_w @ theta_f
        ph_val = phi_h @ theta_f
        lb = float(np.min(pw_val) - np.max(ph_val))
        if lb > best_lb:
            best_lb = lb
        if cur_val - best_lb <= tol * max(1.0, abs(cur_val)):
            break

        # FW vertex (minimize grad_p^T s_p + grad_q^T s_q = pw_val[i] - ph_val[j])
        fw_i = int(np.argmin(pw_val))
        fw_j = int(np.argmax(ph_val))
        dp_fw = -p.copy()
        dp_fw[fw_i] += 1.0
        dq_fw = -q.copy()
        dq_fw[fw_j] += 1.0
        gap_fw = float(-(pw_val @ dp_fw - ph_val @ dq_fw))

        # Away step on active support
        sp = np.flatnonzero(p > 1e-14)
        sq = np.flatnonzero(q > 1e-14)
        aw_i = int(sp[int(np.argmax(pw_val[sp]))])
        aw_j = int(sq[int(np.argmin(ph_val[sq]))])
        dp_aw = p.copy()
        dp_aw[aw_i] -= 1.0
        dq_aw = q.copy()
        dq_aw[aw_j] -= 1.0
        gap_aw = float(-(pw_val @ dp_aw - ph_val @ dq_aw))

        # Choose FW vs Away direction
        if gap_aw > gap_fw and len(sp) + len(sq) > 2:
            dp_d, dq_d = dp_aw, dq_aw
            # Max step keeping p + alpha * dp_d >= 0 and q + alpha * dq_d >= 0
            a_max = math.inf
            if dp_d[aw_i] < -1e-15:
                a_max = min(a_max, float(p[aw_i]) / (1.0 - float(p[aw_i])) if p[aw_i] < 1.0 - 1e-14 else 0.0)
            if dq_d[aw_j] < -1e-15:
                a_max = min(a_max, float(q[aw_j]) / (1.0 - float(q[aw_j])) if q[aw_j] < 1.0 - 1e-14 else 0.0)
            if a_max <= 1e-14 or not math.isfinite(a_max):
                dp_d, dq_d, a_max = dp_fw, dq_fw, 1.0
        else:
            dp_d, dq_d, a_max = dp_fw, dq_fw, 1.0

        # Exact 1-D convex minimization of f(t) = (c0 + c1*t) + beta * sqrt(a0 + 2*a1*t + a2*t^2)
        c1 = float(dp_d @ mw - dq_d @ mh)
        dl = dp_d @ lw - dq_d @ lh
        a0 = float(cur_lg @ cur_lg)
        a1 = float(cur_lg @ dl)
        a2 = float(dl @ dl)

        cand_ts = [0.0, a_max]
        # Stationary condition: c1 + beta * (a1 + a2*t) / sqrt(a0 + 2*a1*t + a2*t^2) = 0
        # => (beta^2 * a2 - c1^2) * (a1 + a2*t)^2 = c1^2 * (a0*a2 - a1^2)  (when a2 > 0)
        if a2 > 1e-22:
            # Vertex of quadratic inside sqrt
            t_min_sq = -a1 / a2
            if 0.0 < t_min_sq < a_max:
                cand_ts.append(t_min_sq)
            denom_st = (float(beta) ** 2) * a2 - c1 * c1
            disc_sq = max(0.0, a0 * a2 - a1 * a1)
            if denom_st > 1e-22:
                delta_u = math.sqrt((c1 * c1 * disc_sq) / denom_st)
                # Sign of (a1 + a2*t) must oppose c1
                sgn = -1.0 if c1 >= 0.0 else 1.0
                t_st = (-a1 + sgn * delta_u) / a2
                if 0.0 < t_st < a_max:
                    cand_ts.append(t_st)

        best_t = 0.0
        best_v = cur_val
        for tv in cand_ts:
            vv = float((p @ mw - q @ mh) + c1 * tv) + float(beta) * math.sqrt(
                max(0.0, a0 + 2.0 * a1 * tv + a2 * tv * tv)
            )
            if vv < best_v:
                best_v = vv
                best_t = tv

        if best_t <= 1e-15 or cur_val - best_v <= 1e-15 * max(1.0, abs(cur_val)):
            # Fallback small Armijo step along FW if stuck at non-smooth kink
            if dp_d is not dp_fw:
                dp_d, dq_d = dp_fw, dq_fw
                c1 = float(dp_d @ mw - dq_d @ mh)
                dl = dp_d @ lw - dq_d @ lh
                a1 = float(cur_lg @ dl)
                a2 = float(dl @ dl)
                for tv in (0.5, 0.25, 0.1, 0.02, 0.005):
                    vv = float((p @ mw - q @ mh) + c1 * tv) + float(beta) * math.sqrt(
                        max(0.0, a0 + 2.0 * a1 * tv + a2 * tv * tv)
                    )
                    if vv < best_v:
                        best_v = vv
                        best_t = tv
            if best_t <= 1e-15:
                break

        p = np.maximum(0.0, p + best_t * dp_d)
        q = np.maximum(0.0, q + best_t * dq_d)
        p /= float(np.sum(p))
        q /= float(np.sum(q))
        cur_val, cur_nrm, cur_lg = _eval(p, q)

    if prune_fiber:
        p, q = prune_opposing_mixture_fiber(phi_w, phi_h, p, q, m, l_mat)
        cur_val, cur_nrm, cur_lg = _eval(p, q)

    g_opt = p @ phi_w - q @ phi_h
    n_supp = int(np.sum(p > 1e-10) + np.sum(q > 1e-10))
    return OpposingMixtureRes(
        value=float(cur_val),
        primal_lb=float(best_lb),
        p_weights=p,
        q_weights=q,
        contrast_g=g_opt,
        total_support=n_supp,
    )


# =============================================================================
# 3. Exact Planar d=2 Algebraic Ellipsoid Oracle (Theorem thm:v4-finite & v4-signboth)
# =============================================================================


@dataclass(frozen=True)
class QuadSurd:
    """Exact quadratic surd a + b * sqrt(r) with a, b in Q, r in Q_{>= 0}."""

    a: Fraction
    b: Fraction
    r: Fraction

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(float(self.r))


def _sign_single_radical(a: Fraction, b: Fraction, r: Fraction) -> int:
    """Exact Lemma lem:v4-signone sign test for a + b * sqrt(r)."""
    if b == 0 or r == 0:
        return 1 if a > 0 else (-1 if a < 0 else 0)
    if a == 0:
        return 1 if b > 0 else -1
    if (a > 0 and b > 0) or (a < 0 and b < 0):
        return 1 if a > 0 else -1
    a2 = a * a
    b2r = b * b * r
    if a2 == b2r:
        return 0
    if a2 > b2r:
        return 1 if a > 0 else -1
    return 1 if b > 0 else -1


def _sign_two_radicals_v1(a: Fraction, b: Fraction, r: Fraction, c: Fraction, s: Fraction) -> int:
    """Theorem thm:v4-signboth Reduction 1 (Producer)."""
    sx = _sign_single_radical(a, b, r)
    sy = _sign_single_radical(Fraction(0), c, s)
    if sy == 0:
        return sx
    if sx == 0:
        return sy
    if sx == sy:
        return sx
    # Opposite nonzero signs: compare X^2 - Y^2 = (a^2 + b^2*r - c^2*s) + (2*a*b)*sqrt(r)
    diff_sign = _sign_single_radical(a * a + b * b * r - c * c * s, 2 * a * b, r)
    if diff_sign == 0:
        return 0
    return sx if diff_sign > 0 else sy


def _sign_two_radicals_v2(a: Fraction, b: Fraction, r: Fraction, c: Fraction, s: Fraction) -> int:
    """Theorem thm:v4-signboth Reduction 2 (Independent Checker)."""
    if b == 0 or r == 0:
        return _sign_single_radical(a, c, s)
    if c == 0 or s == 0:
        return _sign_single_radical(a, b, r)
    # Sign of T = b*sqrt(r) + c*sqrt(s)
    if (b > 0 and c > 0) or (b < 0 and c < 0):
        st = 1 if b > 0 else -1
    else:
        b2r = b * b * r
        c2s = c * c * s
        if b2r == c2s:
            st = 0
        elif b2r > c2s:
            st = 1 if b > 0 else -1
        else:
            st = 1 if c > 0 else -1
    sa = 1 if a > 0 else (-1 if a < 0 else 0)
    if st == 0:
        return sa
    if sa == 0:
        return st
    if sa == st:
        return sa
    # Opposite nonzero signs: compare T^2 - a^2 = (b^2*r + c^2*s - a^2) + (2*b*c)*sqrt(r*s)
    diff_sign = _sign_single_radical(b * b * r + c * c * s - a * a, 2 * b * c, r * s)
    if diff_sign == 0:
        return 0
    return st if diff_sign > 0 else sa


def _cmp_surd(x: QuadSurd, y: QuadSurd, *, use_v2: bool = False) -> int:
    """Compare x - y = (x.a - y.a) + x.b*sqrt(x.r) + (-y.b)*sqrt(y.r)."""
    fn = _sign_two_radicals_v2 if use_v2 else _sign_two_radicals_v1
    return fn(x.a - y.a, x.b, x.r, -y.b, y.r)


def _eval_dag_surd(
    dag: MinMaxDAG,
    phi_q: list[tuple[Fraction, Fraction]],
    theta_p: tuple[Fraction, Fraction],
    theta_q: tuple[Fraction, Fraction],
    rad: Fraction,
    *,
    use_v2: bool = False,
) -> list[QuadSurd]:
    """Evaluate exact MIN--MAX root action regrets at theta = theta_p + theta_q * sqrt(rad)."""
    leaf_vals = [
        QuadSurd(
            a=phi_q[i][0] * theta_p[0] + phi_q[i][1] * theta_p[1],
            b=phi_q[i][0] * theta_q[0] + phi_q[i][1] * theta_q[1],
            r=rad,
        )
        for i in range(dag.m)
    ]
    vals: list[QuadSurd] = [QuadSurd(Fraction(0), Fraction(0), Fraction(0))] * dag.n_nodes
    for u in dag._topo:
        nt = dag.node_types[u]
        if nt == "LEAF":
            vals[u] = leaf_vals[dag.node_to_leaf[u]]
        elif nt == "MAX":
            best = vals[dag.children[u][0]]
            for c in dag.children[u][1:]:
                if _cmp_surd(vals[c], best, use_v2=use_v2) > 0:
                    best = vals[c]
            vals[u] = best
        else:
            best = vals[dag.children[u][0]]
            for c in dag.children[u][1:]:
                if _cmp_surd(vals[c], best, use_v2=use_v2) < 0:
                    best = vals[c]
            vals[u] = best
    v_root = vals[0]
    regs: list[QuadSurd] = []
    for c in dag.children[0]:
        vc = vals[c]
        # Same radicand rad on both v_root and vc!
        regs.append(QuadSurd(v_root.a - vc.a, v_root.b - vc.b, rad))
    return regs


def solve_exact_planar_minmax_ellipsoid(
    dag: MinMaxDAG,
    m: np.ndarray,
    l_mat: np.ndarray,
    beta: float,
    *,
    denom_limit: int = 10**6,
    verify_independently: bool = False,
) -> tuple[np.ndarray, int]:
    """Exact Theorem thm:v4-finite planar (d=2) MIN--MAX ellipsoid regret oracle.

    Converts inputs cleanly to rational ``Fraction``s, enumerates the complete list
    of ``<= 1 + 2*M*(M-1)`` quadratic-surd candidates on the preimage circle ``||w|| = beta``,
    evaluates exact DAG regrets, and optionally cross-checks every candidate with the
    independent Reduction-2 surd comparator (Theorem thm:v4-signboth).

    Returns ``(exact_action_regrets_float, n_candidates)``.
    """
    if dag.d != 2:
        raise ValueError(f"Planar oracle requires d=2, got d={dag.d}")

    def _to_q(x: float) -> Fraction:
        return Fraction(float(x)).limit_denominator(denom_limit)

    phi_q = [(_to_q(dag.phi[i, 0]), _to_q(dag.phi[i, 1])) for i in range(dag.m)]
    mq = (_to_q(m[0]), _to_q(m[1]))
    lq = ((_to_q(l_mat[0, 0]), _to_q(l_mat[0, 1])), (_to_q(l_mat[1, 0]), _to_q(l_mat[1, 1])))
    bq = _to_q(beta)
    b2 = bq * bq

    # Build candidate list K of (w_p, w_q, rad) where w = w_p + w_q * sqrt(rad)
    cands: list[tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction], Fraction]] = []
    if bq == 0:
        cands.append(((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)), Fraction(0)))
    else:
        # 1. Fallback point (beta, 0)
        cands.append(((bq, Fraction(0)), (Fraction(0), Fraction(0)), Fraction(0)))
        for i in range(dag.m):
            for j in range(i + 1, dag.m):
                g0 = phi_q[i][0] - phi_q[j][0]
                g1 = phi_q[i][1] - phi_q[j][1]
                # a = L^T g
                a0 = lq[0][0] * g0 + lq[1][0] * g1
                a1 = lq[0][1] * g0 + lq[1][1] * g1
                s = a0 * a0 + a1 * a1
                if s == 0:
                    continue
                c = -(mq[0] * g0 + mq[1] * g1)
                disc = b2 * s - c * c
                if disc >= 0:
                    # J_0(a) = (-a1, a0)
                    wp = (c * a0 / s, c * a1 / s)
                    wq_pos = (-a1 / s, a0 / s)
                    wq_neg = (a1 / s, -a0 / s)
                    cands.append((wp, wq_pos, disc))
                    cands.append((wp, wq_neg, disc))
                # Stationary points +- (beta * a / s) * sqrt(s)
                st_pos = (bq * a0 / s, bq * a1 / s)
                st_neg = (-st_pos[0], -st_pos[1])
                cands.append(((Fraction(0), Fraction(0)), st_pos, s))
                cands.append(((Fraction(0), Fraction(0)), st_neg, s))

    assert len(cands) <= 1 + 2 * dag.m * (dag.m - 1)

    def _run_pass(use_v2: bool) -> list[QuadSurd]:
        best_regs = [QuadSurd(Fraction(0), Fraction(0), Fraction(0))] * dag.k_actions
        for wp, wq, rad in cands:
            # theta = m + L w = (m + L wp) + (L wq) * sqrt(rad)
            tp = (
                mq[0] + lq[0][0] * wp[0] + lq[0][1] * wp[1],
                mq[1] + lq[1][0] * wp[0] + lq[1][1] * wp[1],
            )
            tq = (
                lq[0][0] * wq[0] + lq[0][1] * wq[1],
                lq[1][0] * wq[0] + lq[1][1] * wq[1],
            )
            regs = _eval_dag_surd(dag, phi_q, tp, tq, rad, use_v2=use_v2)
            for a in range(dag.k_actions):
                if _cmp_surd(regs[a], best_regs[a], use_v2=use_v2) > 0:
                    best_regs[a] = regs[a]
        return best_regs

    res_v1 = _run_pass(use_v2=False)
    if verify_independently:
        res_v2 = _run_pass(use_v2=True)
        for a in range(dag.k_actions):
            if _cmp_surd(res_v1[a], res_v2[a], use_v2=True) != 0:
                raise AssertionError(f"Independent surd checker disagreed on action {a}!")

    return np.array([r.to_float() for r in res_v1], dtype=np.float64), len(cands)


# =============================================================================
# 4. Sound Higher-d MIN--MAX Certifiers & Active Acquisition
# =============================================================================


@dataclass
class MinMaxCertResult:
    """Result of certifying a root action in an alternating MIN--MAX DAG."""

    action: int
    regret_bound: float
    certified: bool
    active_contrast: np.ndarray
    active_w: tuple[int, ...]
    active_h: tuple[int, ...]
    n_pairs_solved: int
    n_pairs_cancelled: int
    max_total_support: int


def _extract_sound_strategy_sets(
    dag: MinMaxDAG,
    action: int,
    m: np.ndarray,
    *,
    is_defender: bool,
) -> list[tuple[int, ...]]:
    """Sound polynomial-time strategy extraction for tractable higher-d MIN--MAX relaxation.

    - For defender action ``a`` (``is_defender=True``): we want a sound LOWER bound on V_theta(a).
      Picking ANY single child (or convex mixture) at each MAX node under ``a`` and keeping ALL
      children at each MIN node under ``a`` yields a valid blocking set ``H in H_a`` (so
      ``min_{y in H} phi_y^T theta <= V_theta(a)`` for EVERY theta!). Even better, returning
      the top-2 best-mean children at each MAX node allows an opposing-mixture convex combination
      within ``Delta(H_a)`` while keeping the set size tiny!
    - For rival action ``b`` (``is_defender=False``): we want a sound UPPER bound on V_theta(b).
      Picking ANY single child at each MIN node under ``b`` and keeping ALL children at each MAX
      node under ``b`` yields a valid winning-set cover ``W_cover`` such that
      ``V_theta(b) <= max_{z in W_cover} phi_z^T theta`` for EVERY theta!
      (Equivalently, a list of singleton winning sets, or keeping all MIN children when small!)
    """
    leaf_m = dag.phi @ m
    vals = dag.eval_values_from_leaf_payoffs(leaf_m)
    start_node = dag.children[0][action]

    if is_defender:
        # Collect sound defender blocking set(s): at MAX nodes pick best-mean child; at MIN nodes keep ALL!
        # WAIT: Check MIN--MAX polarity carefully!
        #   V_theta(a) = min_{H in H_a} max_{y in H} phi_y^T theta.
        #   To LOWER-bound V_theta(a) for ALL theta, we pick a policy for MAX nodes under a!
        #   A pure MAX policy fixes one child at each MAX node, leaving a MIN tree whose leaves form
        #   a WINNING set W_a in W_a: min_{y in W_a} phi_y^T theta <= V_theta(a) for ALL theta!
        #   Wait: let's double check!
        #     At a MAX node u: max(c1, c2) >= c1  (picking c1 gives a LOWER bound!)
        #     At a MIN node u: min(c1, c2) = min(c1, c2) (MUST keep both c1 and c2!)
        #     So the resulting leaf set W_a satisfies:
        #       min_{y in W_a} phi_y^T theta <= V_theta(a)  for ALL theta!
        #   AND for rival b, to UPPER-bound V_theta(b) for ALL theta, we pick a policy for MIN nodes under b!
        #     At a MIN node u: min(c1, c2) <= c1  (picking c1 gives an UPPER bound!)
        #     At a MAX node u: max(c1, c2) = max(c1, c2) (MUST keep both c1 and c2!)
        #     So the resulting leaf set H_b satisfies:
        #       V_theta(b) <= max_{z in H_b} phi_z^T theta  for ALL theta!
        #   Therefore, for EVERY theta in C:
        #       V_theta(b) - V_theta(a) <= max_{z in H_b} phi_z^T theta - min_{y in W_a} phi_y^T theta
        #                                = max_{z in H_b, y in W_a} (phi_z - phi_y)^T theta!
        #   AND even better: at a MAX node u under a, picking a CONVEX MIXTURE q_u in Delta(ch(u))
        #   satisfies max(c1, c2) >= q_1 c1 + q_2 c2, and at a MIN node u under b, picking p_u in Delta(ch(u))
        #   satisfies min(c1, c2) <= p_1 c1 + p_2 c2!
        #   Let's extract exact sound leaf-sets W_a (for defender) and H_b (for rival) by choosing
        #   the greedy mean-optimal action at controllable nodes!
        leaves_a: set[int] = set()
        stack = [start_node]
        seen: set[int] = set()
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            nt = dag.node_types[u]
            if nt == "LEAF":
                leaves_a.add(dag.node_to_leaf[u])
            elif nt == "MAX":
                # Controllable by defender: pick best-mean child (sound lower bound!)
                best_c = max(dag.children[u], key=lambda c: float(vals[c]))
                stack.append(best_c)
            else:
                # Adversary MIN: must keep ALL children!
                stack.extend(dag.children[u])
        return [tuple(sorted(leaves_a))]

    # Rival b: controllable MIN nodes pick worst-mean child (sound upper bound!); MAX keeps ALL!
    leaves_b: set[int] = set()
    stack = [start_node]
    seen = set()
    while stack:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        nt = dag.node_types[u]
        if nt == "LEAF":
            leaves_b.add(dag.node_to_leaf[u])
        elif nt == "MIN":
            best_c = min(dag.children[u], key=lambda c: float(vals[c]))
            stack.append(best_c)
        else:
            stack.extend(dag.children[u])
    return [tuple(sorted(leaves_b))]


def certify_minmax_action(
    dag: MinMaxDAG,
    action: int,
    m: np.ndarray,
    l_mat: np.ndarray,
    beta: float,
    epsilon: float,
    *,
    mode: str = "exact_opposing",
    stop_if_above_eps: bool = False,
) -> MinMaxCertResult:
    """Certify root action ``action`` in an alternating MIN--MAX DAG under ellipsoid C = m + L B_2(beta).

    Modes:
      - ``exact_opposing``: Exact winning--blocking conic dual over all non-intersecting (W, H)
        pairs (Program D Theorem 1 + Corollary 1 + Lemma lem:fiber r+2 sparsity).
      - ``tractable_relaxation``: 100%-sound polynomial-time relaxation using pure/mixed
        defender-MAX & rival-MIN strategies with shared-leaf cancellation (zero antichain explosion!).
      - ``marginal_interval``: Baseline marginal interval propagation (cannot exploit shared leaves!).
    """
    if mode == "marginal_interval":
        stds = np.linalg.norm(dag.phi @ l_mat, axis=1)
        lm = dag.phi @ m
        _, _, regs = dag.eval_marginal_intervals(lm - beta * stds, lm + beta * stds)
        reg = float(regs[action])
        return MinMaxCertResult(
            action=action,
            regret_bound=reg,
            certified=bool(reg <= epsilon),
            active_contrast=np.zeros(dag.d, dtype=np.float64),
            active_w=(),
            active_h=(),
            n_pairs_solved=0,
            n_pairs_cancelled=0,
            max_total_support=0,
        )

    if mode == "tractable_relaxation":
        # Sound polynomial-time strategy-pair upper bound:
        #   V_theta(a) >= min_{y in W_def} phi_y^T theta
        #   V_theta(b) <= max_{z in H_riv} phi_z^T theta
        #   => V_theta(b) - V_theta(a) <= max_{z in H_riv, y in W_def} (phi_z - phi_y)^T theta!
        # Plus: if a MAX node under ``a`` has children yielding multiple pure W_def strategies,
        # taking a convex mixture of two strategies STILL gives a sound lower bound!
        w_def = _extract_sound_strategy_sets(dag, action, m, is_defender=True)[0]
        worst_reg = 0.0
        worst_g = np.zeros(dag.d, dtype=np.float64)
        worst_w: tuple[int, ...] = ()
        worst_h: tuple[int, ...] = w_def
        n_solved = 0
        n_cancel = 0
        for b in range(dag.k_actions):
            if b == action:
                continue
            h_riv = _extract_sound_strategy_sets(dag, b, m, is_defender=False)[0]
            for z in h_riv:
                for y in w_def:
                    if z == y:
                        n_cancel += 1
                        continue
                    n_solved += 1
                    g = dag.phi[z] - dag.phi[y]
                    val = float(g @ m) + float(beta) * float(np.linalg.norm(l_mat.T @ g))
                    if val > worst_reg:
                        worst_reg = val
                        worst_g = g
                        worst_w = (z,)
                        worst_h = (y,)
        return MinMaxCertResult(
            action=action,
            regret_bound=float(worst_reg),
            certified=bool(worst_reg <= epsilon),
            active_contrast=worst_g,
            active_w=worst_w,
            active_h=worst_h,
            n_pairs_solved=n_solved,
            n_pairs_cancelled=n_cancel,
            max_total_support=2 if worst_reg > 0.0 else 0,
        )

    # Exact winning--blocking opposing-mixture conic dual (Program D)
    w_fam, h_fam = dag.winning_and_blocking_families()
    root_ch = dag.children[0]
    h_list = h_fam[root_ch[action]]
    # Precompute ALL pairwise vertex contrast bounds once: O(M^2 d) microseconds!
    # Since D_C(W, H) <= min_{i in W, j in H} pair_val[i, j], any (W, H) whose min vertex bound
    # is <= max(worst_reg, eps_floor) CANNOT exceed the current maximum — 100% mathematically exact!
    lm = dag.phi @ m
    lphi = dag.phi @ l_mat  # (M, d)
    diff_l = lphi[:, None, :] - lphi[None, :, :]
    pair_val = (lm[:, None] - lm[None, :]) + float(beta) * np.linalg.norm(diff_l, axis=2)

    worst_reg = 0.0
    worst_g = np.zeros(dag.d, dtype=np.float64)
    worst_w = ()
    worst_h = ()
    n_solved = 0
    n_cancel = 0
    max_supp = 0
    eps_f = float(epsilon)

    for b in range(dag.k_actions):
        if b == action:
            continue
        w_list = w_fam[root_ch[b]]
        for w_set in w_list:
            for h_set in h_list:
                # Exact label cancellation: W cap H != empty => min_{z in W, y in H} (phi_z - phi_y)^T theta <= 0!
                if not w_set.isdisjoint(h_set):
                    n_cancel += 1
                    continue
                w_idx = tuple(sorted(w_set))
                h_idx = tuple(sorted(h_set))
                # 100% exact vertex upper-bound screen before running Away-Step FW!
                sub_min = float(np.min(pair_val[np.ix_(w_idx, h_idx)]))
                if sub_min <= worst_reg + 1e-12:
                    continue
                if stop_if_above_eps and sub_min <= eps_f + 1e-12:
                    # Since D_C(W, H) <= sub_min <= eps, this pair is ALREADY certified!
                    if sub_min > worst_reg:
                        worst_reg = sub_min
                    continue
                n_solved += 1
                res = solve_opposing_mixture_conic(
                    dag.phi[list(w_idx)], dag.phi[list(h_idx)], m, l_mat, beta
                )
                if res.total_support > max_supp:
                    max_supp = res.total_support
                if res.value > worst_reg:
                    worst_reg = res.value
                    worst_g = res.contrast_g
                    worst_w = w_idx
                    worst_h = h_idx
                    if stop_if_above_eps and worst_reg > eps_f + 1e-12:
                        return MinMaxCertResult(
                            action=action,
                            regret_bound=float(worst_reg),
                            certified=False,
                            active_contrast=worst_g,
                            active_w=worst_w,
                            active_h=worst_h,
                            n_pairs_solved=n_solved,
                            n_pairs_cancelled=n_cancel,
                            max_total_support=max_supp,
                        )

    return MinMaxCertResult(
        action=action,
        regret_bound=float(worst_reg),
        certified=bool(worst_reg <= float(epsilon) + 1e-12),
        active_contrast=worst_g,
        active_w=worst_w,
        active_h=worst_h,
        n_pairs_solved=n_solved,
        n_pairs_cancelled=n_cancel,
        max_total_support=max_supp,
    )


def check_minmax_stopping(
    dag: MinMaxDAG,
    m: np.ndarray,
    l_mat: np.ndarray,
    beta: float,
    epsilon: float,
    *,
    mode: str = "exact_opposing",
) -> tuple[bool, int, float, MinMaxCertResult]:
    """Check MIN--MAX root certification across all K root actions."""
    # Order actions by center-mean DP value (highest value first)
    vals = dag.eval_values_from_leaf_payoffs(dag.phi @ m)
    order = sorted(range(dag.k_actions), key=lambda a: -float(vals[dag.children[0][a]]))
    best_res: MinMaxCertResult | None = None
    for a in order:
        res = certify_minmax_action(
            dag, a, m, l_mat, beta, epsilon, mode=mode, stop_if_above_eps=True
        )
        if res.certified:
            return True, a, res.regret_bound, res
        if best_res is None or res.regret_bound < best_res.regret_bound:
            best_res = res
    assert best_res is not None
    return False, best_res.action, best_res.regret_bound, best_res


def select_minmax_arm(
    dag: MinMaxDAG,
    m: np.ndarray,
    v_inv: np.ndarray,
    l_mat: np.ndarray,
    beta: float,
    epsilon: float,
    obs_std: float,
    *,
    policy: str = "opposing_mixture_cd",
    cert_mode: str = "exact_opposing",
) -> int:
    """Active acquisition policies for correlated MIN--MAX DAGs.

      - ``opposing_mixture_cd``: Targets the active opposing-mixture contrast
        ``g* = Phi_W p* - Phi_H q*`` maximizing ``(g*^T V_t^{-1} phi_x)^2 / (sigma^2 + phi_x^T V_t^{-1} phi_x)``.
      - ``marginal_minmax_lucb``: Traces the principal optimistic path of the best rival and
        pessimistic path of the empirical leader, querying the highest-uncertainty terminal on them.
      - ``best_leaf``: Standard outcome-identification LUCB on all M leaves.
    """
    obs_var = float(obs_std) ** 2
    stds = np.linalg.norm(dag.phi @ l_mat, axis=1)
    lm = dag.phi @ m

    if policy == "best_leaf":
        u_l = lm + beta * stds
        l_l = lm - beta * stds
        top1 = int(np.argmax(lm))
        u_other = u_l.copy()
        u_other[top1] = -math.inf
        top2 = int(np.argmax(u_other))
        return top1 if stds[top1] >= stds[top2] else top2

    if policy == "marginal_minmax_lucb":
        n_lo, n_hi, _ = dag.eval_marginal_intervals(lm - beta * stds, lm + beta * stds)
        vals = dag.eval_values_from_leaf_payoffs(lm)
        root_ch = dag.children[0]
        a_star = max(range(dag.k_actions), key=lambda a: float(vals[root_ch[a]]))
        b_star = max(
            (b for b in range(dag.k_actions) if b != a_star),
            key=lambda b: float(n_hi[root_ch[b]]),
        )
        # Trace pessimistic witness leaf under a_star and optimistic challenger leaf under b_star
        u = root_ch[a_star]
        while dag.node_types[u] != "LEAF":
            if dag.node_types[u] == "MAX":
                u = max(dag.children[u], key=lambda c: float(n_lo[c]))
            else:
                u = min(dag.children[u], key=lambda c: float(n_lo[c]))
        lf_a = dag.node_to_leaf[u]

        v = root_ch[b_star]
        while dag.node_types[v] != "LEAF":
            if dag.node_types[v] == "MAX":
                v = max(dag.children[v], key=lambda c: float(n_hi[c]))
            else:
                v = min(dag.children[v], key=lambda c: float(n_hi[c]))
        lf_b = dag.node_to_leaf[v]
        return lf_a if stds[lf_a] >= stds[lf_b] else lf_b

    # Opposing-mixture Contrast-Directed Joint Acquisition (Program IV)
    vals = dag.eval_values_from_leaf_payoffs(lm)
    root_ch = dag.children[0]
    a_cand = max(range(dag.k_actions), key=lambda a: float(vals[root_ch[a]]))
    res = certify_minmax_action(
        dag, a_cand, m, l_mat, beta, epsilon, mode=cert_mode, stop_if_above_eps=False
    )
    g = res.active_contrast
    if float(np.linalg.norm(g)) <= 1e-12:
        # Fallback to highest posterior variance terminal
        return int(np.argmax(stds))
    vg = v_inv @ g
    proj = dag.phi @ vg
    denom = obs_var + np.maximum(1e-18, np.sum((dag.phi @ v_inv) * dag.phi, axis=1))
    return int(np.argmax((proj * proj) / denom))


__all__ = [
    "MinMaxCertResult",
    "MinMaxDAG",
    "OpposingMixtureRes",
    "QuadSurd",
    "certify_minmax_action",
    "check_minmax_stopping",
    "generate_random_minmax_dag",
    "prune_opposing_mixture_fiber",
    "select_minmax_arm",
    "solve_exact_planar_minmax_ellipsoid",
    "solve_opposing_mixture_conic",
]
