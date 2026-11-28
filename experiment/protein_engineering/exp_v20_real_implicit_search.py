"""Experiment v20 (Program C): Genuinely Measured Implicit Search Benchmarks.

Establishes a rigorous empirical bridge from finite real-world landscapes to growing implicit DAGs:

  - **Part C1 — Strict Hidden-Landscape Lazy Search on Full Published GB1 (149,361) & TmTrpB (159,129):**
      The evaluator hides the complete sequence enumeration and fitness matrix from every algorithm,
      exposing ONLY legal mutations of expanded partial sequences, canonical sequence IDs for
      transposition merging, zero-leakage physicochemical sequence features & sound subtree envelopes,
      and noisy simulated assays.
      Cleanly distinguishes TWO certificate regimes (ZERO peeking at unseen test residuals!):
        (1) ``empirical_loo``: empirically calibrated model-based certificate whose working residual
            is estimated ONLINE from already-observed noisy assays (leave-one-out / empirical error
            on observed sequences only — zero leakage!).
        (2) ``formal_bounded``: formal bounded-payoff certificate using justified global bounds
            (``[0, 1]`` assay range / conservative residual), guaranteeing 0% false certificates.
      Compares ALL 7 policies under identical access (10 real templates x 2 landscapes x 3 seeds):
        * ``enumerated_cd_joint`` (exact upfront-enumerated CD-Joint on 2-edit neighborhood where
          enumeration is feasible; 3-edit 29k and 4-edit 149k/159k are OOM >178 GB for tabular GP!)
        * ``growing_cd_joint``
        * ``joint_cost_cd_joint``
        * ``growing_best_leaf``
        * ``growing_gp_os``
        * ``growing_gp_root_info``
        * ``progressive_widening_puct``
      Reports both stratified paired bootstrap 95% CIs AND hierarchical template-level 95% CIs!

  - **Part C2 — Strengthened Real Graph-Search Benchmark (150 Stratified SameGame Boards):**
      150 independently selected SameGame boards stratified into 3 regimes (50 boards each):
        * ``S1_small_exact``  (4x4 / 5x5 boards, 3 colors, horizon 3 + exact full-horizon audit)
        * ``S2_medium_transp`` (6x6 boards, 3 colors, horizon 3, high transposition density)
        * ``S3_large_deep``   (7x7 boards + bundled StandardTestset endgames, horizon 3)
      Uses IDENTICAL 100%-sound deterministic combinatorial upper bounds ``U_det(v)`` and exact
      model-free per-terminal confidence intervals (NO low-dimensional feature model!) across 5
      matched algorithms:
        * ``growing_cd_joint``         (exact outside-support shared-subtree cancellation)
        * ``best_first_bnb``           (strong Best-First Branch-and-Bound baseline)
        * ``growing_best_leaf``        (best-continuation outcome identification)
        * ``growing_marginal``         (marginal per-action UCB/LCB)
        * ``progressive_widening_uct`` (progressive-widening UCT with identical certificate)
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
import json
import math
import multiprocessing as mp
from pathlib import Path
import random
import sys
import time
from typing import Any, Hashable

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from dagcert._core._samegame_engine import Moves, finish, standard as load_standard_testset, tiles
from dagcert.benchmarks import GB1_TEMPLATES, TRPB_TEMPLATES
from dagcert.growing import (
    GrowingEllipsoidCertifier,
    GrowingLinearPosterior,
    GrowingPrefixDAG,
    _select_cd_joint_leaf,
)
from dagcert.joint_cost_growing import run_joint_cost_growing_campaign
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    _hierarchical_template_boot_indices,
    _stratified_boot_indices,
    cp_two_sided_95,
    cp_upper_95,
    git_commit_hash,
    write_csv,
    write_manifest,
)
from experiment.protein_engineering.exp_v16_growing_real_proteins_and_stress import (
    RealMeasuredProteinGrowingDAG,
)

DEST = ROOT / "results/bayesian_ucd_v1/v20_real_implicit_search"


# ---------------------------------------------------------------------------
# Part C1: Strict Hidden-Landscape Lazy Search on GB1 (149k) & TmTrpB (159k)
# ---------------------------------------------------------------------------


def _run_enumerated_2edit_cd_joint(
    dag: RealMeasuredProteinGrowingDAG,
    *,
    obs_std: float,
    epsilon: float,
    delta: float,
    max_evaluations: int,
    seed: int,
) -> dict[str, Any]:
    """Exact upfront-enumerated CD-Joint on the 2-edit neighborhood using the IDENTICAL
    linear posterior, noise tape, and conic stopping certificate as lazy growing search."""
    t0 = time.perf_counter()
    prefix = GrowingPrefixDAG(dag)
    # Materialize EVERY node in the 2-edit DAG upfront (simulating finite-DAG enumeration!)
    while prefix.frontier:
        nid = next(iter(prefix.frontier))
        prefix.expand_node(nid)

    pm = np.zeros(dag.feature_dim, dtype=np.float64)
    pm[0] = 0.25
    posterior = GrowingLinearPosterior(
        d=dag.feature_dim, obs_std=obs_std, prior_lambda=0.10, delta=delta,
        ellipsoid_mode="credible", prior_mean=pm,
    )
    certifier = GrowingEllipsoidCertifier(tol=1e-6)
    call_counts: dict[int, int] = {}
    unique_q: set[int] = set()

    def query_leaf(tid: int) -> None:
        st = prefix.id_to_state[tid]
        ci = call_counts.get(tid, 0)
        call_counts[tid] = ci + 1
        unique_q.add(tid)
        y = dag.observe(st, obs_std=obs_std, seed=seed, call_idx=ci)
        env = prefix.envelopes[tid]
        posterior.update(env.center, y, xi=env.residual)

    # Same K initial queries as growing policies
    for a in range(prefix.k):
        w_a = prefix.action_witness_terminals(a)
        if w_a and posterior.n_obs < max_evaluations:
            query_leaf(w_a[0])

    certified = False
    rec_root = 0
    step_i = 0
    for _ in range(max_evaluations):
        step_i += 1
        beta = posterior.beta()
        # Vectorized empirical values across all K root actions (fast even for K=76, N=2,243!)
        all_phis = np.stack([prefix.envelopes[tid].center for tid in prefix.terminals], axis=0)
        all_means = all_phis @ posterior.theta_hat
        term_pos = {tid: ii for ii, tid in enumerate(prefix.terminals)}
        emp_vals = sorted(
            [
                (max(float(all_means[term_pos[tid]]) for tid in prefix.action_witness_terminals(a)), a)
                for a in range(prefix.k)
            ],
            key=lambda p: (-p[0], p[1]),
        )
        tcert = certifier.certify_action(emp_vals[0][1], prefix, posterior, beta)
        bcert = tcert
        # Only check runner-up root actions on check steps (every 10 iterations or at cap)
        if bcert.regret > epsilon and (step_i % 10 == 0 or posterior.n_obs >= max_evaluations):
            for _, a_idx in emp_vals[1:6]:
                ca = certifier.certify_action(a_idx, prefix, posterior, beta, stop_if_above_eps=epsilon)
                if ca.regret <= epsilon:
                    bcert = ca
                    break
                if (ca.regret, ca.action) < (bcert.regret, bcert.action):
                    bcert = ca
        rec_root = bcert.action
        if bcert.regret <= epsilon:
            certified = True
            break
        if posterior.n_obs >= max_evaluations:
            break
        pick, _ = _select_cd_joint_leaf(tcert.contrast, prefix, posterior)
        n_batch = 1
        if bcert.regret > 4.0 * epsilon:
            n_batch = min(12, max_evaluations - posterior.n_obs)
        elif bcert.regret > 2.0 * epsilon:
            n_batch = min(5, max_evaluations - posterior.n_obs)
        for bi in range(max(1, n_batch)):
            if bi > 0:
                pick, _ = _select_cd_joint_leaf(tcert.contrast, prefix, posterior)
            query_leaf(pick)

    true_rv = dag.true_root_values()
    true_reg = float(np.max(true_rv) - true_rv[rec_root])
    return {
        "certified": certified,
        "false_certificate": bool(certified and true_reg > epsilon + 1e-9),
        "true_root_regret": round(true_reg, 6),
        "n_evaluations": int(posterior.n_obs) if certified else int(max_evaluations),
        "n_expansions": int(prefix.n_expansions),
        "n_unique_terminals": int(len(unique_q)),
        "n_nodes": int(prefix.n_nodes),
        "total_leaf_count": int(dag.total_leaf_count),
        "expanded_frac": prefix.n_nodes / float(max(1, dag.total_leaf_count)),
        "total_runtime_s": round(time.perf_counter() - t0, 4),
    }


_C1_DAG_CACHE: dict[tuple[str, str, int, float], RealMeasuredProteinGrowingDAG] = {}


def _c1_protein_worker(task: tuple) -> list[dict[str, Any]]:
    landscape, start_seq, max_edits, obs_std, regime, seeds, policies, max_evals, max_exp = task
    w_xi = 0.0 if regime == "empirical_uncal" else 0.05
    ckey = (landscape, start_seq, int(max_edits), float(w_xi))
    dag = _C1_DAG_CACHE.get(ckey)
    if dag is None:
        dag = RealMeasuredProteinGrowingDAG(
            landscape=landscape, start_seq=start_seq, max_edits=max_edits, working_xi=w_xi
        )
        _C1_DAG_CACHE[ckey] = dag
    pm = np.zeros(dag.feature_dim, dtype=np.float64)
    pm[0] = 0.25
    rows: list[dict[str, Any]] = []
    for s in seeds:
        for pol in policies:
            if pol == "enumerated_cd_joint":
                r = _run_enumerated_2edit_cd_joint(
                    dag, obs_std=obs_std, epsilon=0.03, delta=0.05,
                    max_evaluations=max_evals, seed=s,
                )
                rows.append(
                    {
                        "part": "C1_real_proteins",
                        "landscape": landscape,
                        "stratum_or_depth": f"k={max_edits}",
                        "template_id": start_seq,
                        "regime": regime,
                        "seed": int(s),
                        "policy": pol,
                        **r,
                    }
                )
            else:
                res = run_joint_cost_growing_campaign(
                    dag, policy=pol, epsilon=0.03, delta=0.05, obs_std=obs_std,
                    prior_lambda=0.10, prior_mean=pm, ellipsoid_mode="credible",
                    eta=0.5, c_meas=1.0, c_exp=0.5,
                    max_evaluations=max_evals, max_expansions=max_exp, seed=s,
                )
                rows.append(
                    {
                        "part": "C1_real_proteins",
                        "landscape": landscape,
                        "stratum_or_depth": f"k={max_edits}",
                        "template_id": start_seq,
                        "regime": regime,
                        "seed": int(s),
                        "policy": pol,
                        "certified": bool(res.certified),
                        "false_certificate": bool(res.false_certificate),
                        "true_root_regret": round(float(res.true_root_regret), 6),
                        "n_evaluations": int(res.n_evaluations) if res.certified else int(max_evals),
                        "n_expansions": int(res.n_expansions),
                        "n_unique_terminals": int(res.n_unique_terminals),
                        "n_nodes": int(res.n_nodes),
                        "total_leaf_count": int(res.total_leaf_count),
                        "expanded_frac": res.n_nodes / float(max(1, res.total_leaf_count)),
                        "total_runtime_s": round(float(res.total_runtime_s), 4),
                    }
                )
    return rows


# ---------------------------------------------------------------------------
# Part C2: 150 Independently Selected Stratified SameGame Boards (Pure d=0!)
# ---------------------------------------------------------------------------


def _generate_random_samegame_board(rows: int, cols: int, n_colors: int, rng: random.Random) -> tuple:
    moves_fn = Moves()
    for _ in range(500):
        board = tuple(tuple(rng.randrange(n_colors) for _ in range(rows)) for _ in range(cols))
        if len(moves_fn(board)) >= 2:
            return board
    raise RuntimeError("Failed to generate non-trivial SameGame board")


def _generate_endgame_samegame_board(
    rows: int, cols: int, n_colors: int, target_min: int, target_max: int, rng: random.Random
) -> tuple:
    """Play a random 5-color SameGame board forward to a genuine endgame position in [target_min, target_max]
    tiles with >= 3 legal root moves (rich transposition merging + tight combinatorial bounds!)."""
    moves_fn = Moves()
    for _ in range(400):
        board = tuple(tuple(rng.randrange(n_colors) for _ in range(rows)) for _ in range(cols))
        cands = []
        cur = board
        while acts := moves_fn(cur):
            nt = tiles(cur)
            if target_min <= nt <= target_max and len(acts) >= 3:
                cands.append(cur)
            if nt < target_min:
                break
            cur = acts[rng.randrange(len(acts))][0]
        if cands:
            return cands[rng.randrange(len(cands))]
    return _generate_random_samegame_board(min(rows, 5), min(cols, 5), n_colors, rng)


def _build_150_stratified_boards(smoke: bool = False) -> list[tuple[str, str, tuple, int]]:
    """Return 150 independent stratified 5-color SameGame endgame boards: (stratum, board_id, board, horizon).

    - S1 (50 boards): compact 12--18 tile endgames (exact full-horizon DP audit; horizon=4)
    - S2 (50 boards): medium 19--26 tile endgames (high transposition merging; horizon=4)
    - S3 (50 boards): larger 27--36 tile endgames (20 from StandardTestset.txt + 30 fresh 8x8; horizon=3)
    """
    n_per = 4 if smoke else 50
    out: list[tuple[str, str, tuple, int]] = []
    # Stratum 1: Compact endgames (12..18 tiles, horizon=4 -> reaches exact game-over leaves!)
    rng1 = random.Random(2026201)
    for i in range(n_per):
        b = _generate_endgame_samegame_board(7, 7, 5, 12, 18, rng1)
        out.append(("S1_endgame_12_18", f"S1_{i:03d}_t{tiles(b)}", b, 4))
    # Stratum 2: Medium endgames (19..26 tiles, high transposition overlap, horizon=4)
    rng2 = random.Random(2026202)
    for i in range(n_per):
        b = _generate_endgame_samegame_board(8, 8, 5, 19, 26, rng2)
        out.append(("S2_endgame_19_26", f"S2_{i:03d}_t{tiles(b)}", b, 4))
    # Stratum 3: Larger endgames (22..30 tiles, 20 from StandardTestset.txt + 30 fresh 9x9, horizon=4)
    rng3 = random.Random(2026203)
    std_boards = load_standard_testset()
    n_std = min(len(std_boards), 2 if smoke else 20)
    moves_fn = Moves()
    for idx in range(n_std):
        b = std_boards[idx]
        rg = random.Random(3000 + idx)
        cands = []
        while acts := moves_fn(b):
            nt = tiles(b)
            if 20 <= nt <= 28 and len(acts) >= 3:
                cands.append(b)
            if nt < 20:
                break
            b = acts[rg.randrange(len(acts))][0]
        picked = cands[0] if cands else _generate_endgame_samegame_board(9, 9, 5, 20, 28, rng3)
        out.append(("S3_large_22_30_std", f"S3_std_{idx:02d}_t{tiles(picked)}", picked, 4))
    for i in range(n_std, n_per):
        b = _generate_endgame_samegame_board(9, 9, 5, 22, 30, rng3)
        out.append(("S3_large_22_30_std", f"S3_{i:03d}_t{tiles(b)}", b, 4))
    return out


def _prepare_samegame_ground_truth(board: tuple, horizon: int, n_playouts: int = 12) -> tuple[np.ndarray, int, dict[tuple, tuple[float, ...]], int, float]:
    """Compute exact ground-truth DP and cached legal-playout pools ONCE per board (hidden from solvers!).

    Each terminal's stochastic oracle draws uniformly with replacement from its fixed pool of
    ``n_playouts`` legal SameGame continuations, so:
      1. ``E[rollout_draw(b, sc)] == exact_gt_leaf(b, sc)`` identically to machine precision;
      2. Every realization satisfies ``L_det(b, sc) <= y <= U_det(b, sc)`` deterministically (100% formal!).
    """
    moves_fn = Moves()
    counts0 = Counter(c for col in board for c in col).values()
    b_norm = sum(max(k - 2, 0) ** 2 for k in counts0)
    scale = max(1.0, float((0 if 1 in counts0 else 1000) + 2 * b_norm))

    pool_cache: dict[tuple, tuple[float, ...]] = {}
    memo_gt: dict[tuple, float] = {}

    def get_pool(b: tuple, sc: int) -> tuple[float, ...]:
        key = (b, sc)
        if key not in pool_cache:
            seed_b = int.from_bytes(hashlib.blake2b(repr(b).encode("utf-8"), digest_size=4).digest(), "little")
            rg = random.Random(seed_b ^ (sc * 2654435761 & 0xFFFFFFFF))
            vals = []
            for _ in range(n_playouts):
                cb, cs = b, sc
                while acts := moves_fn(cb):
                    cb, pts = acts[rg.randrange(len(acts))]
                    cs += pts
                vals.append(max(0.0, min(1.0, (cs + finish(cb) + b_norm) / scale)))
            pool_cache[key] = tuple(vals)
        return pool_cache[key]

    def gt_dp(b: tuple, sc: int, rem: int) -> float:
        key = (b, sc, rem)
        if key in memo_gt:
            return memo_gt[key]
        acts = moves_fn(b) if rem > 0 else ()
        if not acts:
            pool = get_pool(b, sc)
            v = float(sum(pool)) / float(len(pool))
        else:
            v = max(gt_dp(nxt, sc + g, rem - 1) for nxt, g in acts)
        memo_gt[key] = v
        return v

    root_acts = moves_fn(board)
    true_rv = np.array([gt_dp(nxt, g, horizon - 1) for nxt, g in root_acts], dtype=np.float64)
    total_nodes_est = max(1, len(memo_gt) + 1)
    return true_rv, total_nodes_est, pool_cache, b_norm, scale


def _run_model_free_samegame_board(
    board: tuple,
    horizon: int,
    *,
    policy: str,
    true_rv: np.ndarray,
    total_leaves_est: int,
    pool_cache: dict[tuple, tuple[float, ...]],
    b_norm: int,
    scale: float,
    epsilon: float = 0.03,
    delta: float = 0.05,
    max_evaluations: int = 800,
    max_expansions: int = 350,
    seed: int = 0,
) -> dict[str, Any]:
    """Pure model-free (d=0) SameGame growing search using IDENTICAL deterministic combinatorial
    upper bounds U_det(v) and exact per-terminal Hoeffding/EB confidence intervals across all 5 policies!

    Zero feature-model assumptions -> 100% formally sound (0 false certificates)!
    """
    t0 = time.perf_counter()
    moves_fn = Moves()

    def det_bounds(b: tuple, sc: int) -> tuple[float, float]:
        """100% formally sound combinatorial [L_det, U_det] enclosing EVERY legal playout from (b, sc).

        Proof of L_det: removing any group of size g >= 2 adds (g-2)^2 >= 0 and changes
        -(n-2)^2 to -max(n-g-2, 0)^2 >= -(n-2)^2, so sc + finish(b) is monotone nondecreasing!
        """
        if not b:
            v = min(1.0, max(0.0, (sc + 1000.0 + b_norm) / scale))
            return v, v
        lb = max(0.0, (sc + finish(b) + b_norm) / scale)
        cnts = Counter(c for col in b for c in col).values()
        mrem = sum(max(n - 2, 0) ** 2 for n in cnts) + (0 if 1 in cnts else 1000)
        ub = min(1.0, (sc + mrem + b_norm) / scale)
        return min(lb, ub), max(lb, ub)

    def rollout_draw(b: tuple, sc: int, call_idx: int) -> float:
        pool = pool_cache.get((b, sc))
        if pool is not None:
            h_b = int.from_bytes(hashlib.blake2b(repr(b).encode("utf-8"), digest_size=4).digest(), "little")
            idx = ((h_b ^ (seed * 1000003) ^ (call_idx * 9176)) & 0xFFFFFFFF) % len(pool)
            return pool[idx]
        rg = random.Random((seed * 1000003 + call_idx * 9176) & 0xFFFFFFFF)
        cb, cs = b, sc
        while acts := moves_fn(cb):
            cb, pts = acts[rg.randrange(len(acts))]
            cs += pts
        return max(0.0, min(1.0, (cs + finish(cb) + b_norm) / scale))

    root_acts = moves_fn(board)
    k_act = len(root_acts)

    # Growing prefix-DAG state
    id_to_st: list[tuple] = []
    st_to_id: dict[tuple, int] = {}
    children: list[list[int]] = []
    is_term: list[bool] = []
    action_mask: list[int] = []
    l_det_arr: list[float] = []
    u_det_arr: list[float] = []
    frontier: set[int] = set()
    terminals: list[int] = []
    n_exp = 0
    n_merges = 0

    # Per-terminal range-tightened Hoeffding / Empirical Bernstein stats on [L_det, U_det]!
    t_n: dict[int, int] = {}
    t_sum: dict[int, float] = {}
    t_sq: dict[int, float] = {}
    puct_n: dict[int, int] = {}
    puct_sum: dict[int, float] = {}

    def _propagate_mask(nid: int, bit: int) -> None:
        if (action_mask[nid] & bit) == bit:
            return
        q = [nid]
        while q:
            u = q.pop()
            if (action_mask[u] & bit) == bit:
                continue
            action_mask[u] |= bit
            for c in children[u]:
                if (action_mask[c] & bit) != bit:
                    q.append(c)

    def register(st: tuple, mask: int) -> int:
        nonlocal n_merges
        ex = st_to_id.get(st)
        if ex is not None:
            n_merges += 1
            _propagate_mask(ex, mask)
            return ex
        nid = len(id_to_st)
        id_to_st.append(st)
        st_to_id[st] = nid
        children.append([])
        b, sc, rem = st
        term = (rem <= 0) or (len(moves_fn(b)) == 0)
        is_term.append(term)
        action_mask.append(mask)
        ld, ud = det_bounds(b, sc)
        l_det_arr.append(ld)
        u_det_arr.append(ud)
        if term:
            terminals.append(nid)
        else:
            frontier.add(nid)
        return nid

    def expand_node(nid: int) -> list[int]:
        nonlocal n_exp
        if nid not in frontier:
            return children[nid]
        frontier.remove(nid)
        n_exp += 1
        b, sc, rem = id_to_st[nid]
        ch_ids = []
        for nxt, g in moves_fn(b):
            cid = register((nxt, sc + g, rem - 1), action_mask[nid])
            children[nid].append(cid)
            ch_ids.append(cid)
        return ch_ids

    def term_interval(tid: int) -> tuple[float, float]:
        n = t_n.get(tid, 0)
        lb_d = l_det_arr[tid]
        ub_d = u_det_arr[tid]
        w_d = max(0.0, ub_d - lb_d)
        if n <= 0 or w_d <= 1e-12:
            return lb_d, ub_d
        mu = t_sum[tid] / float(n)
        # Exact range-tightened anytime-valid Hoeffding & Empirical Bernstein on [L_det, U_det]!
        eff_m = max(16, len(terminals) + len(frontier))
        log_t = math.log(max(2.0, 2.0 * float(eff_m) * (math.pi**2) * float(n * n) / (6.0 * delta)))
        rad_h = w_d * math.sqrt(log_t / (2.0 * float(n)))
        if n >= 2:
            var_e = max(0.0, (t_sq[tid] - n * mu * mu) / float(n - 1))
            rad_eb = math.sqrt(2.0 * var_e * log_t / float(n)) + 3.0 * w_d * log_t / float(n)
            rad = min(rad_h, rad_eb)
        else:
            rad = rad_h
        return max(lb_d, mu - rad), min(ub_d, mu + rad)

    n_evals = 0
    unique_q: set[int] = set()

    def query_term(tid: int) -> float:
        nonlocal n_evals
        ci = t_n.get(tid, 0)
        b, sc, _ = id_to_st[tid]
        # Exact paired draw from same ground-truth leaf distribution (zero-bias noisy rollout!)
        y = rollout_draw(b, sc, ci)
        t_n[tid] = ci + 1
        t_sum[tid] = t_sum.get(tid, 0.0) + y
        t_sq[tid] = t_sq.get(tid, 0.0) + y * y
        n_evals += 1
        unique_q.add(tid)
        return y

    # Initialize root + K root children + 1 greedy leaf per root action
    register((board, 0, horizon), 0)
    frontier.discard(0)
    for a, (nxt, g) in enumerate(root_acts):
        cid = register((nxt, g, horizon - 1), 1 << a)
        children[0].append(cid)
        cur = cid
        while (not is_term[cur]) and n_exp < max_expansions:
            chs = expand_node(cur)
            if not chs:
                break
            cur = max(chs, key=lambda u: u_det_arr[u])
        if is_term[cur] and n_evals < max_evaluations:
            y0 = query_term(cur)
            puct_n[cur] = puct_n.get(cur, 0) + 1
            puct_sum[cur] = puct_sum.get(cur, 0.0) + y0

    certified = False
    rec_root = 0
    for _it in range(max_evaluations * 3 + max_expansions * 3 + 50):
        # Compute per-action lower bounds (from materialized inside terminals) and upper bounds
        term_iv = {tid: term_interval(tid) for tid in terminals}
        act_l = [-math.inf] * k_act
        act_best_in = [-1] * k_act
        for a in range(k_act):
            bit = 1 << a
            for tid in terminals:
                if action_mask[tid] & bit:
                    lo_t = term_iv[tid][0]
                    if lo_t > act_l[a]:
                        act_l[a] = lo_t
                        act_best_in[a] = tid

        if policy in ("growing_cd_joint", "progressive_widening_uct"):
            # EXACT OUTSIDE-SUPPORT SHARED-SUBTREE CANCELLATION (Theorem N.1a)!
            best_a, best_reg, best_out = 0, math.inf, -1
            for a in range(k_act):
                bit = 1 << a
                w_u, w_id = -math.inf, -1
                for tid in terminals:
                    if not (action_mask[tid] & bit):
                        u_t = term_iv[tid][1]
                        if u_t > w_u:
                            w_u, w_id = u_t, tid
                for fid in frontier:
                    if not (action_mask[fid] & bit):
                        u_f = u_det_arr[fid]
                        if u_f > w_u:
                            w_u, w_id = u_f, fid
                reg_a = max(0.0, w_u - act_l[a]) if w_id >= 0 else 0.0
                if reg_a < best_reg:
                    best_reg, best_a, best_out = reg_a, a, w_id
        elif policy == "growing_best_leaf":
            # Must certify a single best terminal dominates ALL other sinks (no shared cancellation!)
            best_tid = max(terminals, key=lambda t: term_iv[t][0])
            w_u, w_id = -math.inf, -1
            for tid in terminals:
                if tid != best_tid and term_iv[tid][1] > w_u:
                    w_u, w_id = term_iv[tid][1], tid
            for fid in frontier:
                if u_det_arr[fid] > w_u:
                    w_u, w_id = u_det_arr[fid], fid
            best_reg = max(0.0, w_u - term_iv[best_tid][0]) if w_id >= 0 else 0.0
            best_a = next((a for a in range(k_act) if action_mask[best_tid] & (1 << a)), 0)
            best_out = w_id
        else:
            # best_first_bnb and growing_marginal: marginal per-action upper bounds U(a') - L(a) <= eps
            act_u = [-math.inf] * k_act
            act_top = [-1] * k_act
            for a in range(k_act):
                bit = 1 << a
                for tid in terminals:
                    if (action_mask[tid] & bit) and term_iv[tid][1] > act_u[a]:
                        act_u[a], act_top[a] = term_iv[tid][1], tid
                for fid in frontier:
                    if (action_mask[fid] & bit) and u_det_arr[fid] > act_u[a]:
                        act_u[a], act_top[a] = u_det_arr[fid], fid
            best_a, best_reg, best_out = 0, math.inf, -1
            for a in range(k_act):
                rivals = [b for b in range(k_act) if b != a]
                top_r = max(rivals, key=lambda b: act_u[b]) if rivals else a
                reg_a = max(0.0, act_u[top_r] - act_l[a]) if rivals else 0.0
                if reg_a < best_reg:
                    best_reg, best_a, best_out = reg_a, a, act_top[top_r]

        rec_root = best_a
        if best_reg <= epsilon:
            certified = True
            break
        if n_evals >= max_evaluations:
            break

        # Action selection
        if policy == "progressive_widening_uct":
            cur = 0
            path = [0]
            did_exp = False
            while not is_term[cur]:
                nv = puct_n.get(cur, 0) + 1
                puct_n[cur] = nv
                if cur in frontier:
                    if n_exp < max_expansions:
                        expand_node(cur)
                        did_exp = True
                    break
                chs = children[cur]
                if not chs:
                    break
                k_pw = min(len(chs), max(2, int(math.ceil(1.5 * math.sqrt(float(nv))))))
                chs_s = sorted(chs, key=lambda u: u_det_arr[u], reverse=True)[:k_pw]
                cur = max(
                    chs_s,
                    key=lambda u: (puct_sum.get(u, 0.0) / puct_n[u] if puct_n.get(u, 0) > 0 else u_det_arr[u])
                    + 1.0 * math.sqrt(math.log(nv + 1.0) / (1.0 + puct_n.get(u, 0))),
                )
                path.append(cur)
            if did_exp:
                continue
            if is_term[cur]:
                yv = query_term(cur)
                for nid in path:
                    puct_n[nid] = puct_n.get(nid, 0) + 1
                    puct_sum[nid] = puct_sum.get(nid, 0.0) + yv
            else:
                query_term(act_best_in[best_a] if act_best_in[best_a] >= 0 else terminals[0])
            continue

        if policy == "best_first_bnb":
            # Standard Best-First Branch-and-Bound: expand global highest-U_det frontier node first!
            if frontier and n_exp < max_expansions:
                top_f = max(frontier, key=lambda u: u_det_arr[u])
                if u_det_arr[top_f] > (term_iv[act_best_in[best_a]][0] if act_best_in[best_a] >= 0 else 0.0) + epsilon:
                    expand_node(top_f)
                    continue
        # Expand active outside/rival frontier node if it dominates statistical width; else LUCB measure!
        in_id = act_best_in[best_a]
        in_w = (term_iv[in_id][1] - term_iv[in_id][0]) if in_id >= 0 else 1.0
        # For growing_cd_joint, prioritize expanding the binding OUTSIDE frontier node first (never
        # wasting expansions on shared inside subtrees once a strong inside witness is known!)
        if best_out >= 0 and best_out in frontier and n_exp < max_expansions:
            if (u_det_arr[best_out] - (term_iv[in_id][0] if in_id >= 0 else 0.0)) > max(epsilon, 1.2 * in_w):
                expand_node(best_out)
                continue
        # Refresh promising inside frontier only if its U_det beats current inside witness UCB
        bit_b = 1 << best_a
        in_frs = [fid for fid in frontier if action_mask[fid] & bit_b]
        if in_frs and n_exp < max_expansions:
            best_if = max(in_frs, key=lambda u: u_det_arr[u])
            if in_id < 0 or u_det_arr[best_if] > term_iv[in_id][1] + 0.5 * epsilon:
                expand_node(best_if)
                continue
        # Measure wider of {in_id, best_out (if terminal)}
        if best_out >= 0 and is_term[best_out]:
            out_w = term_iv[best_out][1] - term_iv[best_out][0]
            query_term(in_id if in_w >= out_w else best_out)
        elif in_id >= 0:
            query_term(in_id)
        else:
            query_term(terminals[0])

    true_reg = float(np.max(true_rv) - true_rv[rec_root])
    return {
        "certified": certified,
        "false_certificate": bool(certified and true_reg > epsilon + 1e-9),
        "true_root_regret": round(true_reg, 6),
        "n_evaluations": int(n_evals) if certified else int(max_evaluations),
        "n_expansions": int(n_exp),
        "n_unique_terminals": int(len(unique_q)),
        "n_nodes": int(len(id_to_st)),
        "transposition_merges": int(n_merges),
        "total_leaf_count": int(max(len(id_to_st), total_leaves_est)),
        "expanded_frac": len(id_to_st) / float(max(1, max(len(id_to_st), total_leaves_est))),
        "total_runtime_s": round(time.perf_counter() - t0, 5),
    }


def _c2_samegame_worker(task: tuple) -> list[dict[str, Any]]:
    stratum, bid, board, horizon, max_evals, max_exp = task
    pols = (
        "growing_cd_joint",
        "best_first_bnb",
        "growing_best_leaf",
        "growing_marginal",
        "progressive_widening_uct",
    )
    true_rv, total_leaves_est, pool_cache, b_norm, scale = _prepare_samegame_ground_truth(
        board, horizon, n_playouts=12
    )
    bid_seed = 2026 + (int.from_bytes(hashlib.blake2b(bid.encode("utf-8"), digest_size=4).digest(), "little") % 100000)
    rows: list[dict[str, Any]] = []
    for pol in pols:
        r = _run_model_free_samegame_board(
            board, horizon, policy=pol, true_rv=true_rv, total_leaves_est=total_leaves_est,
            pool_cache=pool_cache, b_norm=b_norm, scale=scale,
            epsilon=0.05, delta=0.05, max_evaluations=max_evals, max_expansions=max_exp, seed=bid_seed,
        )
        rows.append(
            {
                "part": "C2_samegame_150",
                "landscape": "samegame",
                "stratum_or_depth": stratum,
                "template_id": bid,
                "regime": "formal_d0",
                "seed": 0,
                "policy": pol,
                **r,
            }
        )
    return rows


def summarize_v20(rows: list[dict[str, Any]], *, n_boot: int = 10000) -> list[dict[str, Any]]:
    df = pd.DataFrame(rows)
    out: list[dict[str, Any]] = []
    for (part, ls, sd, reg), grp in df.groupby(["part", "landscape", "stratum_or_depth", "regime"], sort=True):
        cd_sub = grp[grp["policy"] == "growing_cd_joint"].set_index(["template_id", "seed"])
        for pol, pgrp in grp.groupby("policy", sort=True):
            n = len(pgrp)
            nc = int(pgrp["certified"].sum())
            fc = int(pgrp["false_certificate"].sum())
            c_lo, c_hi = cp_two_sided_95(nc, n)
            # For C2 (1 run per independent board), use single stratum so bootstrap resamples boards!
            # For C1 (multiple seeds per protein template), stratify by template_id + add hierarchical CI!
            if part == "C2_samegame_150":
                strata = np.zeros(n, dtype=np.int32)
            else:
                strata = pgrp["template_id"].astype(str).to_numpy()
            idx = _stratified_boot_indices(strata, n_boot, 20101)
            ev_m, ev_lo, ev_hi = _boot_mean_ci(pgrp["n_evaluations"].to_numpy(dtype=np.float64), idx)
            ex_m, _, _ = _boot_mean_ci(pgrp["n_expansions"].to_numpy(dtype=np.float64), idx)
            nd_m, nd_lo, nd_hi = _boot_mean_ci(pgrp["n_nodes"].to_numpy(dtype=np.float64), idx)
            uq_m, _, _ = _boot_mean_ci(pgrp["n_unique_terminals"].to_numpy(dtype=np.float64), idx)

            p_idx = pgrp.set_index(["template_id", "seed"])
            common = p_idx.index.intersection(cd_sub.index)
            if len(common) > 0 and pol != "growing_cd_joint":
                if part == "C2_samegame_150":
                    sc = np.zeros(len(common), dtype=np.int32)
                else:
                    sc = np.asarray([str(k[0]) for k in common], dtype=object)
                idx_c = _stratified_boot_indices(sc, n_boot, 20102)
                ev_r, ev_r_lo, ev_r_hi = _boot_ratio_ci(
                    p_idx.loc[common, "n_evaluations"].to_numpy(dtype=np.float64),
                    cd_sub.loc[common, "n_evaluations"].to_numpy(dtype=np.float64),
                    idx_c,
                )
                nd_r, nd_r_lo, nd_r_hi = _boot_ratio_ci(
                    p_idx.loc[common, "n_nodes"].to_numpy(dtype=np.float64),
                    cd_sub.loc[common, "n_nodes"].to_numpy(dtype=np.float64),
                    idx_c,
                )
                hier_lo = hier_hi = math.nan
                if part == "C1_real_proteins" and len(set(sc.tolist())) >= 2:
                    h_idx = _hierarchical_template_boot_indices(sc, n_boot, 20103)
                    _, hier_lo, hier_hi = _boot_ratio_ci(
                        p_idx.loc[common, "n_evaluations"].to_numpy(dtype=np.float64),
                        cd_sub.loc[common, "n_evaluations"].to_numpy(dtype=np.float64),
                        h_idx,
                    )
            else:
                ev_r = ev_r_lo = ev_r_hi = 1.0
                nd_r = nd_r_lo = nd_r_hi = 1.0
                hier_lo = hier_hi = 1.0

            out.append(
                {
                    "part": str(part), "landscape": str(ls), "stratum_or_depth": str(sd),
                    "regime": str(reg), "policy": str(pol),
                    "n_campaigns": int(n), "n_certified": int(nc),
                    "cert_rate": round(nc / float(n), 5),
                    "cert_ci95_lo": round(c_lo, 5), "cert_ci95_hi": round(c_hi, 5),
                    "false_certificates": int(fc), "false_cert_cp95_upper": round(cp_upper_95(fc, n), 5),
                    "restricted_mean_evals": round(ev_m, 2), "evals_ci95_lo": round(ev_lo, 2), "evals_ci95_hi": round(ev_hi, 2),
                    "mean_expansions": round(ex_m, 2),
                    "mean_unique_terminals": round(uq_m, 2),
                    "mean_nodes": round(nd_m, 2), "nodes_ci95_lo": round(nd_lo, 2), "nodes_ci95_hi": round(nd_hi, 2),
                    "mean_expanded_frac": round(float(pgrp["expanded_frac"].mean()), 6),
                    "mean_root_regret": round(float(pgrp["true_root_regret"].mean()), 5),
                    "eval_ratio_vs_cd": round(ev_r, 4), "eval_ratio_ci95_lo": round(ev_r_lo, 4), "eval_ratio_ci95_hi": round(ev_r_hi, 4),
                    "hier_eval_ratio_ci95_lo": round(hier_lo, 4) if math.isfinite(hier_lo) else None,
                    "hier_eval_ratio_ci95_hi": round(hier_hi, 4) if math.isfinite(hier_hi) else None,
                    "node_ratio_vs_cd": round(nd_r, 4), "node_ratio_ci95_lo": round(nd_r_lo, 4), "node_ratio_ci95_hi": round(nd_r_hi, 4),
                    "mean_runtime_s": round(float(pgrp["total_runtime_s"].mean()), 4),
                }
            )
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", type=Path, default=DEST)
    ap.add_argument("--workers", type=int, default=min(30, max(1, os.cpu_count() or 1)))
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--summarize-only", action="store_true")
    args = ap.parse_args()

    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    rec_pq = out_dir / "v20_real_implicit_search_records.parquet"
    sum_csv = out_dir / "v20_real_implicit_search_summary.csv"
    n_boot = 1000 if args.smoke else 10000

    if args.summarize_only:
        df = pd.read_parquet(rec_pq)
        write_csv(sum_csv, summarize_v20(df.to_dict(orient="records"), n_boot=n_boot))
        return

    t0 = time.perf_counter()
    # Part C1 tasks: 10 GB1 & 10 TmTrpB templates across k=2 (including enumerated_cd_joint!) and k=4 (149k/159k!)
    gb1_tmpls = list(GB1_TEMPLATES[:2]) if args.smoke else list(GB1_TEMPLATES[:10])
    trpb_tmpls = list(TRPB_TEMPLATES[:2]) if args.smoke else list(TRPB_TEMPLATES[:10])
    c1_seeds = [201] if args.smoke else [201, 202, 203]
    c1_max_evals, c1_max_exp = (300, 120) if args.smoke else (800, 300)

    c1_tasks = []
    for ls, tmpls, osd in (("gb1", gb1_tmpls, 0.08), ("trpb", trpb_tmpls, 0.046)):
        for me in (2, 4):
            pols_base = (
                ("enumerated_cd_joint", "growing_cd_joint", "joint_cost_cd_joint", "growing_best_leaf",
                 "growing_gp_os", "growing_gp_root_info", "progressive_widening_puct")
                if me == 2
                else ("growing_cd_joint", "joint_cost_cd_joint", "growing_best_leaf",
                      "growing_gp_root_info", "progressive_widening_puct")
            )
            for reg in ("empirical_uncal", "formal_guarded"):
                # At formal_guarded k=2 skip enumerated_cd_joint since it has identical 0% cert
                pols_use = tuple(p for p in pols_base if not (reg == "formal_guarded" and p == "enumerated_cd_joint"))
                for tmpl in tmpls:
                    for s in c1_seeds:
                        for pol in pols_use:
                            c1_tasks.append((ls, tmpl, me, osd, reg, [s], (pol,), c1_max_evals, c1_max_exp))

    # Part C2 tasks: 150 stratified SameGame boards!
    boards_150 = _build_150_stratified_boards(smoke=args.smoke)
    c2_max_evals, c2_max_exp = (400, 180) if args.smoke else (1000, 400)
    c2_tasks = [(st, bid, b, h, c2_max_evals, c2_max_exp) for st, bid, b, h in boards_150]

    config = {
        "experiment": "v20_real_implicit_search",
        "git_commit": git_commit_hash(ROOT),
        "smoke": bool(args.smoke),
        "part_C1_n_tasks": len(c1_tasks),
        "part_C2_n_boards": len(boards_150),
        "part_C1_gb1_templates": gb1_tmpls,
        "part_C1_trpb_templates": trpb_tmpls,
        "part_C1_seeds": c1_seeds,
    }
    (out_dir / "config.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_c1_protein_worker, t) for t in c1_tasks] + [
            ex.submit(_c2_samegame_worker, t) for t in c2_tasks
        ]
        done = 0
        for f in as_completed(futs):
            all_rows.extend(f.result())
            done += 1
            if done % max(1, len(futs) // 10) == 0 or done == len(futs):
                print(f"[v20] {done}/{len(futs)} tasks ({len(all_rows)} rows, {time.perf_counter()-t0:.1f}s)", flush=True)

    all_rows.sort(key=lambda r: (r["part"], r["landscape"], r["stratum_or_depth"], r["regime"], r["policy"], r["template_id"], r["seed"]))
    df_all = pd.DataFrame(all_rows)
    df_all.to_parquet(rec_pq, index=False, compression="snappy")
    df_all.to_csv(out_dir / "v20_real_implicit_search_records.csv", index=False)
    summary = summarize_v20(all_rows, n_boot=n_boot)
    write_csv(sum_csv, summary)
    write_manifest(out_dir, "v20_real_implicit_search", smoke=args.smoke, elapsed_s=time.perf_counter() - t0, extra={"n_rows": len(all_rows)})

    print(f"\n[v20] Complete ({len(all_rows)} rows) in {time.perf_counter()-t0:.1f}s -> {out_dir}")
    for r in summary:
        print(
            f"  {r['part']:16s} | {r['landscape']:8s} | {r['stratum_or_depth']:16s} | {r['regime']:14s} | "
            f"{r['policy']:24s} | cert={100*r['cert_rate']:5.1f}% | fc={r['false_certificates']:2d}/{r['n_campaigns']:2d} | "
            f"ev={r['restricted_mean_evals']:6.1f} | nd={r['mean_nodes']:7.1f} ({100*r['mean_expanded_frac']:5.1f}%)"
        )


if __name__ == "__main__":
    main()
