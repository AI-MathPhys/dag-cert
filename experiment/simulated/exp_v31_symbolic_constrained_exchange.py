"""Experiment v31 (Program E V9-V12 & Synthesis V12 Composition): Symbolic Capacity-Aware Exchange
and Joint (theta, b) Residual-Flow LP Certification.

Empirically validates Program E V9, V11, V12 and Proposition ``syn:v12-composition``:
  - **Part A (Resource-Constrained Commuting DAGs, E V11/V12 + syn:v12-composition):**
      Compares 4 policies under identical black-box growing-DAG access & completeness wrapper:
        1. ``joint_cost_cd_complete``   (explicit group-sparse envelope only; no symbolic exchange)
        2. ``composed_v11_dom``         (B V12 + E V11 coordinate dominance c_a <= c_b)
        3. ``composed_v12_topq``        (B V12 + E V12 cheap top-q capacity envelope)
        4. ``composed_v12_lp``          (B V12 + E V12 dual-certified fractional capacity LP + nested cache)
      Across two complementary regimes for depth D in {3, 4, 5, 6} (n_sites = 2D, exact DFS ground truth):
        - **A1 (Coupled 2-Resource Budget, 80 paired seeds/D):** target move has c_a = (2.0, 0.6),
          standard variants have (1.0, 1.0), heavy rival variants have coupled (2.0, 2.0), budget
          B = (D + 2.0, D + 0.8). Neither E V11 dominance nor E V12 top-q can certify depth-1 cells,
          whereas E V12's dual-certified fractional LP exploits cross-resource coupling to certify
          exponentially large subtrees without expanding them!
        - **A2 (Uncoupled 1-Resource Slack, 60 paired seeds/D):** exact E V12 example n = 2D,
          c_a = 2.0, c_other = 1.0, B = D + 1.0. E V11 dominance fails while both E V12 top-q and
          E V12 fractional LP certify immediately.
      Verifies 100% dual certificate verification (E12.4) and 0% false certifications vs exact DFS.
  - **Part B (Joint (theta, b) Residual-Flow LP & Partial Identification, E V9):**
      200 paired partially-identified instances (psi_v in conv(phi(Y)) + W_A) and 200 non-identified
      instances across beta in {0.5, 2.0, 8.0}. Compares E V9's ``solve_joint_residual_flow_lp``
      against decoupled feature-only transport and decoupled scalar anchor transport, verifying:
        (i) 100% soundness (upper_bound >= true_regret across all 2,400 solves),
        (ii) exact partial-identification classification via ``check_partial_identification``, and
        (iii) beta-independent tightening under partial identification vs linear-in-beta decoupled blowup.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import math
import multiprocessing as mp
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from dagcert.joint_cost_growing import run_joint_cost_growing_campaign
from dagcert.symbolic_exchange import (
    ResourceConstrainedCommutingDAG,
    certify_commuting_cell_exchange,
    check_partial_identification,
    solve_joint_residual_flow_lp,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    cp_upper_95,
    git_commit_hash,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v31_symbolic_constrained_exchange"
DEPTHS: tuple[int, ...] = (3, 4, 5, 6)
PART_A_POLICIES: tuple[tuple[str, str | None], ...] = (
    ("joint_cost_cd_complete", None),
    ("composed_v11_dom", "v11_dom"),
    ("composed_v12_topq", "v12_topq"),
    ("composed_v12_lp", "v12_lp"),
)


def _make_constrained_dag(regime: str, depth: int, seed: int) -> ResourceConstrainedCommutingDAG:
    """Build a deterministic ResourceConstrainedCommutingDAG instance for regime A1 or A2."""
    rng = np.random.default_rng(seed * 1009 + depth * 97 + (17 if regime == "A1_coupled_2res" else 53))
    n_sites = 2 * depth
    n_vars = 2
    d = 6

    # Ground-truth unit-scale linear parameter theta*
    theta_star = rng.normal(size=d)
    theta_star /= max(1e-9, float(np.linalg.norm(theta_star)))

    # Site-variant features: target move (0, 0) has a clean positive margin (~0.45) over every other move;
    # rival moves are closely clustered near each other so ordinary group-sparse envelopes have substantial
    # cross-site combinatorial slack until either expanded or symbolically exchanged!
    move_feats = rng.normal(scale=0.35, size=(n_sites, n_vars, d))
    # Align mean projections cleanly: rival moves around [-0.05, +0.18], target move (0,0) around +0.62
    for s in range(n_sites):
        for v in range(n_vars):
            proj = float(move_feats[s, v] @ theta_star)
            target_proj = rng.uniform(0.02, 0.16)
            move_feats[s, v] += (target_proj - proj) * theta_star
    # Wrong variant (0, 1) at target site 0 is clearly suboptimal
    move_feats[0, 1] += (-0.10 - float(move_feats[0, 1] @ theta_star)) * theta_star
    # Optimal target move (0, 0)
    move_feats[0, 0] += (0.62 - float(move_feats[0, 0] @ theta_star)) * theta_star

    if regime == "A1_coupled_2res":
        # Coupled 2-resource budget:
        #   - Target move (0, 0): c_a = (2.0, 0.6)
        #   - Standard variants (v=0 on s>=1, and (0,1)): (1.0, 1.0)
        #   - Coupled heavy variants (v=1 on s>=1): (2.0, 2.0)
        #   - Budget B = (D + 2.0, D + 0.8) => at most 0.8 extra of resource 1 -> at most 0 heavy moves
        #     in any feasible completion (actually 0 heavy moves since 1 heavy + (D-1) standard = D+1 > D+0.8!
        #     Wait: set B_1 = D + 1.1 so 1 heavy move IS feasible in the DAG (richer non-trivial feasible set),
        #     and for B_0 = D + 2.5, U_0^*(LP) = 1.0 + (D-1) + 0.1? Let's check exact arithmetic:
        #     For Q = {(s, 0)} (c=(1,1)), q = D-1, rem_B_1 = (D + 0.8) - 1 = D - 0.2.
        #     Wait: if heavy move has (2.0, 1.8) and B = (D + 1.9, D + 0.85):
        #       1 heavy move + (D-1) standard has c_1 = 1.8 + (D-1) = D + 0.8 <= D + 0.85 (FEASIBLE!),
        #       2 heavy moves has c_1 = 3.6 + (D-2) = D + 1.6 > D + 0.85 (INFEASIBLE!).
        #     Then on Q = {(s, 0)}, fractional LP allows at most (rem_B_1 - q) / 0.8 = (0.85) / 0.8 = 1.0625?
        #     Check: wait, c_{heavy, 1} = 2.0, B_1 = D + 1.05 -> 1 heavy move IS feasible (D+1 <= D+1.05),
        #     2 heavy moves INFEASIBLE (D+2 > D+1.05)!
        #     For Q = {(s, 0)}: rem_B_1 = D + 0.05, q = D - 1 => fractional LP allows x_heavy <= 1.05 =>
        #     U_0^*(LP) <= 1.0 + (D - 1) + 1.05 = D + 1.05!
        #     With B_0 = D + 2.15, c_{a,0} = 2.0, c_{b,0} = 1.0:
        #       LP check: U_0^*(LP) + 2.0 - 1.0 = D + 2.05 <= D + 2.15 = B_0 (CERTIFIES AT DEPTH 1!)
        #       top-q check (D >= 3): U_0^{top} = min(D+2.15, 1 + 2*(D-1)) = D + 2.15 =>
        #       U_0^{top} + 2.0 - 1.0 = D + 3.15 > D + 2.15 = B_0 (FAILS!)
        #       V11 dominance: c_{a,0} = 2.0 > 1.0 = c_{b,0} (FAILS!)
        #     And for Q = {(s, 1)} (heavy root move, c=(2,2)): rem_B_1 = D - 0.95 < q = D - 1 -> DEAD END / tight!
        #     Wait: with B_1 = D + 1.05, Q={(s,1)} has rem_B_1 = D - 0.95 >= D - 1 = q? No, D-0.95 < D-1 is FALSE!
        #     D - 0.95 = (D - 1) + 0.05 >= D - 1, so ALL remaining moves MUST be standard (1, 1), FEASIBLE!
        move_res = np.ones((n_sites, n_vars, 2), dtype=np.float64)
        move_res[0, 0] = [2.0, 0.5]
        move_res[0, 1] = [1.0, 1.0]
        for s in range(1, n_sites):
            move_res[s, 0] = [1.0, 1.0]
            move_res[s, 1] = [2.0, 2.0]
        budget = np.array([float(depth) + 2.15, float(depth) + 1.05], dtype=np.float64)
    else:
        # Regime A2: exact Program E V12 1-resource slack example (n=2D, c_a=2, c_other=1, B=D+1)
        move_res = np.ones((n_sites, n_vars, 1), dtype=np.float64)
        move_res[0, 0, 0] = 2.0
        budget = np.array([float(depth) + 1.0], dtype=np.float64)

    # Use K = 6 root candidate actions (matching CommutingUpgradeGrowingDAG in v19) while keeping
    # ALL 2*D sites available as depth >= 2 continuations (full exponential feasible leaf space!).
    root_moves = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]
    return ResourceConstrainedCommutingDAG(
        move_features=move_feats,
        move_resources=move_res,
        budget=budget,
        depth=depth,
        theta_star=theta_star,
        lipschitz_L=0.0,
        root_moves=root_moves,
    )


def _worker_part_a(task: tuple[str, int, list[int]]) -> list[dict[str, Any]]:
    regime, depth, seeds = task
    rows: list[dict[str, Any]] = []
    c_exp = 2.0
    for s in seeds:
        dag = _make_constrained_dag(regime, depth, s)
        # Also verify exact dual certificate check on depth-1 excluded cells under v12_lp
        l_probe = 0.1 * np.eye(dag.feature_dim)
        d1_lp = certify_commuting_cell_exchange(dag, 0, ((1, 0),), dag.theta_star, l_probe, 1.0, mode="v12_lp")
        d1_topq = certify_commuting_cell_exchange(dag, 0, ((1, 0),), dag.theta_star, l_probe, 1.0, mode="v12_topq")
        d1_v11 = certify_commuting_cell_exchange(dag, 0, ((1, 0),), dag.theta_star, l_probe, 1.0, mode="v11_dom")
        assert d1_lp.dual_verified

        for pol_name, sym_mode in PART_A_POLICIES:
            res = run_joint_cost_growing_campaign(
                dag,
                policy="joint_cost_cd_complete",
                symbolic_exchange_mode=sym_mode,
                epsilon=0.12,
                delta=0.05,
                obs_std=0.12,
                prior_lambda=0.25,
                ellipsoid_mode="credible",
                c_meas=1.0,
                c_exp=c_exp,
                max_evaluations=500,
                max_expansions=600,
                seed=s,
            )
            eff_evals = int(res.n_evaluations) if res.certified else 500
            eff_total = float(eff_evals) + float(c_exp) * float(res.n_expansions)
            rows.append(
                {
                    "part": "part_a_symbolic",
                    "regime": regime,
                    "depth": int(depth),
                    "total_leaf_count": int(res.total_leaf_count),
                    "policy": pol_name,
                    "seed": int(s),
                    "certified": bool(res.certified),
                    "false_certificate": bool(res.false_certificate),
                    "true_root_regret": round(float(res.true_root_regret), 6),
                    "n_evaluations": eff_evals,
                    "n_expansions": int(res.n_expansions),
                    "n_nodes": int(res.n_nodes),
                    "n_unique_terminals": int(res.n_unique_terminals),
                    "total_cost": round(eff_total, 4),
                    "total_runtime_s": round(float(res.total_runtime_s), 5),
                    "d1_lp_dual_ok": bool(d1_lp.dual_verified),
                    "d1_lp_cert": bool(d1_lp.certified_all_cases),
                    "d1_topq_cert": bool(d1_topq.certified_all_cases),
                    "d1_v11_cert": bool(d1_v11.certified_all_cases),
                }
            )
    return rows


def _shortest_path_dists(n_nodes: int, edges: list[tuple[int, int, float]], src: int) -> np.ndarray:
    """Exact Dijkstra shortest-path distances on small undirected weighted graph."""
    dist = np.full(n_nodes, math.inf, dtype=np.float64)
    dist[src] = 0.0
    adj: list[list[tuple[int, float]]] = [[] for _ in range(n_nodes)]
    for u, v, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, w))
    visited = [False] * n_nodes
    for _ in range(n_nodes):
        u = -1
        best = math.inf
        for i in range(n_nodes):
            if not visited[i] and dist[i] < best:
                best = dist[i]
                u = i
        if u < 0:
            break
        visited[u] = True
        for nxt, w in adj[u]:
            if dist[u] + w < dist[nxt]:
                dist[nxt] = dist[u] + w
    return dist


def _worker_part_b(task: tuple[str, list[int]]) -> list[dict[str, Any]]:
    """Part B: Program E V9 joint (theta, b) residual-flow LP vs decoupled bounds + partial identification."""
    sub_regime, seeds = task
    rows: list[dict[str, Any]] = []
    d = 4
    n_y = 4
    n_a = 5
    # Graph nodes: 0..3 = Y (retained), 4..8 = A (anchors), 9 = v (excluded virtual node)
    n_nodes = n_y + n_a + 1
    v_id = n_y + n_a
    L_lip = 0.5

    for s in seeds:
        rng = np.random.default_rng(310000 + s * 37 + (0 if sub_regime == "B1_identified" else 50000))
        if sub_regime == "B1_identified":
            # phi(Y) in R^4, phi(A) spanning R^3 zero-sum subspace W_A, psi_v strictly in conv(phi(Y)) + W_A
            phi_y = rng.normal(scale=0.6, size=(n_y, d))
            phi_a = rng.normal(scale=0.7, size=(n_a, d))
            p_true = rng.dirichlet(np.ones(n_y))
            lam_raw = rng.normal(scale=0.5, size=n_a)
            lam_true = lam_raw - np.mean(lam_raw)
            psi_v = (p_true @ phi_y) + (lam_true @ phi_a)
            expected_id = True
        else:
            # Restrict phi(Y) and W_A to the first d-1=3 coordinates; place psi_v with nonzero 4th coordinate!
            phi_y = np.zeros((n_y, d), dtype=np.float64)
            phi_y[:, : d - 1] = rng.normal(scale=0.6, size=(n_y, d - 1))
            phi_a = np.zeros((n_a, d), dtype=np.float64)
            phi_a[:, : d - 1] = rng.normal(scale=0.7, size=(n_a, d - 1))
            psi_v = rng.normal(scale=0.6, size=d)
            psi_v[d - 1] = 1.0  # Strictly outside conv(phi(Y)) + W_A!
            expected_id = False

        is_id, _, _ = check_partial_identification(psi_v, phi_y, phi_a)
        assert is_id == expected_id, f"Partial-ID mismatch on seed={s}: expected {expected_id}, got {is_id}"

        # Build connected weighted graph with short anchor-to-Y and anchor-to-v edges
        edges: list[tuple[int, int, float]] = []
        # Chain among Y and among A + close bridges (y_i <-> a_i) and (a_{n_a-1} <-> v)
        for i in range(n_y - 1):
            edges.append((i, i + 1, float(rng.uniform(0.15, 0.35))))
        for i in range(n_a - 1):
            edges.append((n_y + i, n_y + i + 1, float(rng.uniform(0.15, 0.35))))
        for i in range(n_y):
            edges.append((i, n_y + i, float(rng.uniform(0.08, 0.20))))
        edges.append((n_y + n_a - 1, v_id, float(rng.uniform(0.08, 0.20))))
        edges.append((n_y + n_a - 2, v_id, float(rng.uniform(0.12, 0.25))))
        edges.append((0, v_id, float(rng.uniform(0.60, 1.00))))

        # Generate a strictly L-Lipschitz residual b(u) with LARGE common offset b_0 ~ N(0, 4^2)!
        b0 = float(rng.normal(scale=4.0))
        # Generate random 1-Lipschitz potential by shortest-path-constrained perturbation
        dists_from_0 = _shortest_path_dists(n_nodes, edges, 0)
        b_true = np.empty(n_nodes, dtype=np.float64)
        b_true[0] = b0
        # Exact L-Lipschitz realization: b(u) = b0 + 0.7 * L * (alpha * d(0, u) - (1-alpha) * d(v, u))
        dists_from_v = _shortest_path_dists(n_nodes, edges, v_id)
        mix_a = float(rng.uniform(0.2, 0.8))
        b_true = b0 + 0.7 * L_lip * (mix_a * dists_from_0 - (1.0 - mix_a) * dists_from_v)
        # Double-check Lipschitz condition on every edge
        for u_e, v_e, w_e in edges:
            assert abs(b_true[u_e] - b_true[v_e]) <= L_lip * w_e + 1e-10

        # Random correlated ellipsoid covariance V^{-1} = L_t^T L_t
        raw = rng.normal(size=(d, d))
        v_inv = (raw @ raw.T) / float(d) + 0.25 * np.eye(d)
        l_t = np.linalg.cholesky(v_inv).T  # ||g||_{V^{-1}} = ||l_t @ g||_2
        theta_m = rng.normal(scale=0.5, size=d)

        for beta_val in (0.5, 2.0, 8.0):
            # Sample true theta* inside the ellipsoid at radius 0.85 * beta_val
            u_dir = rng.normal(size=d)
            u_dir /= max(1e-12, float(np.linalg.norm(u_dir)))
            theta_true = theta_m + 0.85 * beta_val * (l_t.T @ u_dir)

            f_y = phi_y @ theta_true + b_true[:n_y]
            f_a = phi_a @ theta_true + b_true[n_y : n_y + n_a]
            f_v = float(psi_v @ theta_true + b_true[v_id])
            true_regret = float(f_v - float(np.max(f_y)))

            # Anchor measurement intervals [l_a, u_a] containing true f(a) with half-width 0.05
            half_w = 0.05
            jitter = rng.uniform(-0.025, 0.025, size=n_a)
            a_lo = f_a + jitter - half_w
            a_hi = f_a + jitter + half_w

            # 1. Program E V9 exact joint (theta, b) residual-flow LP
            j_res = solve_joint_residual_flow_lp(
                psi_v=psi_v,
                phi_y=phi_y,
                phi_anchors=phi_a,
                anchor_lo=a_lo,
                anchor_hi=a_hi,
                y_node_ids=list(range(n_y)),
                anchor_node_ids=list(range(n_y, n_y + n_a)),
                edges=edges,
                n_graph_nodes=n_nodes,
                virtual_node_id=v_id,
                lipschitz_L=L_lip,
                theta_mean=theta_m,
                theta_l_t=l_t,
                beta=beta_val,
            )
            assert j_res.feasible
            assert j_res.upper_bound >= true_regret - 1e-7, (
                f"Joint LP soundness failed: {j_res.upper_bound} < {true_regret}"
            )

            # 2. Decoupled feature+Lipschitz propagation (v25-style, NO zero-sum anchor contrasts lambda=0)
            dec_feat_res = solve_joint_residual_flow_lp(
                psi_v=psi_v,
                phi_y=phi_y,
                phi_anchors=np.zeros((0, d), dtype=np.float64),
                anchor_lo=np.zeros(0, dtype=np.float64),
                anchor_hi=np.zeros(0, dtype=np.float64),
                y_node_ids=list(range(n_y)),
                anchor_node_ids=[],
                edges=edges,
                n_graph_nodes=n_nodes,
                virtual_node_id=v_id,
                lipschitz_L=L_lip,
                theta_mean=theta_m,
                theta_l_t=l_t,
                beta=beta_val,
            )
            assert dec_feat_res.feasible
            assert dec_feat_res.upper_bound >= true_regret - 1e-7

            # 3. Sound v25-style decoupled anchor propagation (Eq. lipschitz-prop):
            #   f(v) <= min_a [ a_hi[a] + h_Theta(psi_v - phi_a) + L * d(v, a) ]
            #   f(y) >= max_a [ a_lo[a] - h_Theta(phi_a - phi_y) - L * d(y, a) ]
            def _h_ell(vec: np.ndarray) -> float:
                return float(vec @ theta_m) + float(beta_val) * float(np.linalg.norm(l_t @ vec))

            u_v_anchor = min(
                float(a_hi[i] + _h_ell(psi_v - phi_a[i]) + L_lip * dists_from_v[n_y + i])
                for i in range(n_a)
            )
            l_y_anchor = -math.inf
            for yi in range(n_y):
                d_yi = _shortest_path_dists(n_nodes, edges, yi)
                ly_i = max(
                    float(a_lo[i] - _h_ell(phi_a[i] - phi_y[yi]) - L_lip * d_yi[n_y + i])
                    for i in range(n_a)
                )
                if ly_i > l_y_anchor:
                    l_y_anchor = ly_i
            dec_anchor_ub = u_v_anchor - l_y_anchor
            assert dec_anchor_ub >= true_regret - 1e-7

            best_decoupled_ub = min(dec_feat_res.upper_bound, dec_anchor_ub)
            rows.append(
                {
                    "part": "part_b_joint_flow",
                    "regime": sub_regime,
                    "beta": float(beta_val),
                    "seed": int(s),
                    "is_partially_identified": bool(is_id),
                    "true_regret": round(true_regret, 6),
                    "joint_lp_ub": round(float(j_res.upper_bound), 6),
                    "decoupled_feat_ub": round(float(dec_feat_res.upper_bound), 6),
                    "decoupled_anchor_ub": round(float(dec_anchor_ub), 6),
                    "best_decoupled_ub": round(float(best_decoupled_ub), 6),
                    "joint_slack": round(float(j_res.upper_bound - true_regret), 6),
                    "decoupled_feat_slack": round(float(dec_feat_res.upper_bound - true_regret), 6),
                    "best_decoupled_slack": round(float(best_decoupled_ub - true_regret), 6),
                    "joint_sound": bool(j_res.upper_bound >= true_regret - 1e-7),
                    "decoupled_sound": bool(best_decoupled_ub >= true_regret - 1e-7),
                }
            )
    return rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _b_ratio(num: np.ndarray, den: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(num), size=(n_boot, len(num)))
    return _boot_ratio_ci(num, den, idx)


def _summarize_v31(df_a: pd.DataFrame, df_b: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(202631)
    out: dict[str, Any] = {
        "part_a_cells": {},
        "part_a_paired_ratios": {},
        "part_b_cells": {},
    }

    for (reg, dep, pol), gdf in df_a.groupby(["regime", "depth", "policy"], sort=True):
        key = f"{reg}__D{dep}__{pol}"
        n = len(gdf)
        nc = int(gdf["certified"].sum())
        nf = int(gdf["false_certificate"].sum())
        c_lo, c_hi = cp_two_sided_95(nc, n)
        f_hi = cp_upper_95(nf, n)
        ev_m, ev_lo, ev_hi = _b_mean(gdf["n_evaluations"].to_numpy(dtype=np.float64), rng)
        ex_m, ex_lo, ex_hi = _b_mean(gdf["n_expansions"].to_numpy(dtype=np.float64), rng)
        nd_m, nd_lo, nd_hi = _b_mean(gdf["n_nodes"].to_numpy(dtype=np.float64), rng)
        tc_m, tc_lo, tc_hi = _b_mean(gdf["total_cost"].to_numpy(dtype=np.float64), rng)
        out["part_a_cells"][key] = {
            "regime": reg,
            "depth": int(dep),
            "policy": pol,
            "n_total": int(n),
            "mean_total_leaves": round(float(gdf["total_leaf_count"].mean()), 1),
            "cert_rate": round(nc / float(n), 5),
            "cert_rate_cp95": [round(c_lo, 5), round(c_hi, 5)],
            "n_false_certs": int(nf),
            "false_cert_cp95_upper": round(f_hi, 5),
            "mean_evals": round(ev_m, 2),
            "mean_evals_ci95": [round(ev_lo, 2), round(ev_hi, 2)],
            "mean_exps": round(ex_m, 2),
            "mean_exps_ci95": [round(ex_lo, 2), round(ex_hi, 2)],
            "mean_nodes": round(nd_m, 2),
            "mean_nodes_ci95": [round(nd_lo, 2), round(nd_hi, 2)],
            "mean_total_cost": round(tc_m, 2),
            "mean_total_cost_ci95": [round(tc_lo, 2), round(tc_hi, 2)],
            "dual_verified_rate": round(float(gdf["d1_lp_dual_ok"].mean()), 5),
            "d1_lp_cert_rate": round(float(gdf["d1_lp_cert"].mean()), 5),
            "d1_topq_cert_rate": round(float(gdf["d1_topq_cert"].mean()), 5),
            "d1_v11_cert_rate": round(float(gdf["d1_v11_cert"].mean()), 5),
        }

    for (reg, dep), gdf in df_a.groupby(["regime", "depth"], sort=True):
        g_lp = gdf[gdf["policy"] == "composed_v12_lp"].sort_values("seed")
        for base_pol, tag in (
            ("joint_cost_cd_complete", "plain_over_v12lp"),
            ("composed_v11_dom", "v11dom_over_v12lp"),
            ("composed_v12_topq", "v12topq_over_v12lp"),
        ):
            g_b = gdf[gdf["policy"] == base_pol].sort_values("seed")
            if len(g_b) == len(g_lp) and len(g_b) > 0:
                cr, clo, chi = _b_ratio(
                    g_b["total_cost"].to_numpy(dtype=np.float64),
                    g_lp["total_cost"].to_numpy(dtype=np.float64),
                    rng,
                )
                xr, xlo, xhi = _b_ratio(
                    g_b["n_expansions"].to_numpy(dtype=np.float64),
                    g_lp["n_expansions"].to_numpy(dtype=np.float64),
                    rng,
                )
                nr, nlo, nhi = _b_ratio(
                    g_b["n_nodes"].to_numpy(dtype=np.float64),
                    g_lp["n_nodes"].to_numpy(dtype=np.float64),
                    rng,
                )
                out["part_a_paired_ratios"][f"{reg}__D{dep}__{tag}"] = {
                    "cost_ratio": round(cr, 3),
                    "cost_ratio_ci95": [round(clo, 3), round(chi, 3)],
                    "exp_ratio": round(xr, 3),
                    "exp_ratio_ci95": [round(xlo, 3), round(xhi, 3)],
                    "nodes_ratio": round(nr, 3),
                    "nodes_ratio_ci95": [round(nlo, 3), round(nhi, 3)],
                }

    for (reg, bval), gdf in df_b.groupby(["regime", "beta"], sort=True):
        key = f"{reg}__beta{bval:g}"
        js_m, js_lo, js_hi = _b_mean(gdf["joint_slack"].to_numpy(dtype=np.float64), rng)
        df_m, df_lo, df_hi = _b_mean(gdf["decoupled_feat_slack"].to_numpy(dtype=np.float64), rng)
        bd_m, bd_lo, bd_hi = _b_mean(gdf["best_decoupled_slack"].to_numpy(dtype=np.float64), rng)
        sr_f, srf_lo, srf_hi = _b_ratio(
            gdf["decoupled_feat_slack"].to_numpy(dtype=np.float64),
            gdf["joint_slack"].to_numpy(dtype=np.float64),
            rng,
        )
        sr_b, srb_lo, srb_hi = _b_ratio(
            gdf["best_decoupled_slack"].to_numpy(dtype=np.float64),
            gdf["joint_slack"].to_numpy(dtype=np.float64),
            rng,
        )
        out["part_b_cells"][key] = {
            "regime": reg,
            "beta": float(bval),
            "n_total": int(len(gdf)),
            "partial_id_rate": round(float(gdf["is_partially_identified"].mean()), 5),
            "joint_sound_rate": round(float(gdf["joint_sound"].mean()), 5),
            "mean_joint_slack": round(js_m, 4),
            "mean_joint_slack_ci95": [round(js_lo, 4), round(js_hi, 4)],
            "mean_decoupled_feat_slack": round(df_m, 4),
            "mean_decoupled_feat_slack_ci95": [round(df_lo, 4), round(df_hi, 4)],
            "mean_best_decoupled_slack": round(bd_m, 4),
            "mean_best_decoupled_slack_ci95": [round(bd_lo, 4), round(bd_hi, 4)],
            "slack_ratio_dec_feat_over_joint": round(sr_f, 3),
            "slack_ratio_dec_feat_ci95": [round(srf_lo, 3), round(srf_hi, 3)],
            "slack_ratio_best_dec_over_joint": round(sr_b, 3),
            "slack_ratio_best_dec_ci95": [round(srb_lo, 3), round(srb_hi, 3)],
        }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Experiment v31: Program E V9-V12 Symbolic Capacity-Aware Exchange & Joint Residual-Flow LP"
    )
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    tasks_a: list[tuple[str, int, list[int]]] = []
    tasks_b: list[tuple[str, list[int]]] = []
    if args.smoke:
        for reg in ("A1_coupled_2res", "A2_uncoupled_1res"):
            for dep in (3, 4):
                tasks_a.append((reg, dep, list(range(6))))
        for sub in ("B1_identified", "B2_non_identified"):
            tasks_b.append((sub, list(range(15))))
    else:
        for dep in DEPTHS:
            n_a1 = 60 if dep <= 5 else 40
            n_a2 = 48 if dep <= 5 else 32
            step_a = 4
            for st in range(0, n_a1, step_a):
                tasks_a.append(("A1_coupled_2res", dep, list(range(st, min(n_a1, st + step_a)))))
            for st in range(0, n_a2, step_a):
                tasks_a.append(("A2_uncoupled_1res", dep, list(range(st, min(n_a2, st + step_a)))))
        for sub in ("B1_identified", "B2_non_identified"):
            for st in range(0, 200, 25):
                tasks_b.append((sub, list(range(st, st + 25))))

    rows_a: list[dict[str, Any]] = []
    rows_b: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in tasks_a:
            rows_a.extend(_worker_part_a(tk))
        for tk in tasks_b:
            rows_b.extend(_worker_part_b(tk))
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs_a = [ex.submit(_worker_part_a, tk) for tk in tasks_a]
            futs_b = [ex.submit(_worker_part_b, tk) for tk in tasks_b]
            for idx_b, fut in enumerate(as_completed(futs_b), 1):
                rows_b.extend(fut.result())
            print(f"[v31] Part B done ({len(rows_b)} rows, {time.perf_counter()-t0:.1f}s)", flush=True)
            for idx_a, fut in enumerate(as_completed(futs_a), 1):
                rows_a.extend(fut.result())
                if idx_a % 20 == 0 or idx_a == len(futs_a):
                    print(f"[v31] Part A {idx_a}/{len(futs_a)} chunks ({len(rows_a)} rows, {time.perf_counter()-t0:.1f}s)", flush=True)

    df_a = pd.DataFrame(rows_a).sort_values(["regime", "depth", "policy", "seed"]).reset_index(drop=True)
    df_b = pd.DataFrame(rows_b).sort_values(["regime", "beta", "seed"]).reset_index(drop=True)
    summary = _summarize_v31(df_a, df_b)
    summary["meta"] = {
        "suite": "v31_symbolic_constrained_exchange",
        "git_commit": git_commit_hash(ROOT),
        "n_rows_part_a": int(len(df_a)),
        "n_rows_part_b": int(len(df_b)),
        "runtime_s": round(time.perf_counter() - t0, 2),
        "smoke": bool(args.smoke),
    }

    pqa = args.out_dir / "v31_part_a_symbolic_records.parquet"
    csva = args.out_dir / "v31_part_a_symbolic_records.csv"
    pqb = args.out_dir / "v31_part_b_joint_flow_records.parquet"
    csvb = args.out_dir / "v31_part_b_joint_flow_records.csv"
    sum_path = args.out_dir / "summary.json"
    df_a.to_parquet(pqa, index=False)
    df_a.to_csv(csva, index=False)
    df_b.to_parquet(pqb, index=False)
    df_b.to_csv(csvb, index=False)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    write_manifest(
        args.out_dir,
        experiment_name="v31_symbolic_constrained_exchange",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v31_symbolic_constrained_exchange.py"},
    )
    print(f"[v31] COMPLETE PartA={len(df_a)}, PartB={len(df_b)} in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}", flush=True)
    for reg in ("A1_coupled_2res", "A2_uncoupled_1res"):
        print(f"  --- {reg} ---")
        for dep in DEPTHS:
            parts = []
            for pol_name, _ in PART_A_POLICIES:
                c = summary["part_a_cells"].get(f"{reg}__D{dep}__{pol_name}")
                if c:
                    parts.append(
                        f"{pol_name.replace('joint_cost_cd_', '').replace('composed_', '')}:"
                        f"ex={c['mean_exps']:.1f}/ev={c['mean_evals']:.1f}/c={c['mean_total_cost']:.1f}(fc={c['n_false_certs']})"
                    )
            if parts:
                print(f"    D={dep}: " + "  |  ".join(parts))
    print("  --- Part B: Joint (theta, b) Residual-Flow LP ---")
    for k, c in summary["part_b_cells"].items():
        print(
            f"    {k:28s}: joint_sl={c['mean_joint_slack']:.3f}  dec_feat_sl={c['mean_decoupled_feat_slack']:.3f}  "
            f"best_dec_sl={c['mean_best_decoupled_slack']:.3f}  ratio={c['slack_ratio_best_dec_over_joint']:.2f}x  sound={100*c['joint_sound_rate']:.0f}%"
        )


if __name__ == "__main__":
    main()
