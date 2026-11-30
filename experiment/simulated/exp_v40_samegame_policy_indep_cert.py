"""Experiment v40: Search-Policy-Independent Joint Certification on Implicit SameGame Search Graphs.

Isolates the certification benefit of shared-frontier cancellation independently of the exploration
algorithm via a 3 x 2 matched-trajectory factorial on five-color SameGame endgames (pure model-free
d = 0, exact sound deterministic combinatorial envelopes [L_det, U_det], exact range-tightened
Hoeffding / Empirical Bernstein confidence intervals, eps = 0.05, delta = 0.05, cap = 1,000 evals /
400 expansions, matching the frozen v20 SameGame protocol):

  - Three search policies:
      1. ``pw_uct``           (Progressive-Widening UCT)
      2. ``best_first_bnb``   (Best-First Branch-and-Bound)
      3. ``growing_cd_joint`` (Growing CD-Joint)
  - Two matched stopping monitors evaluated at EVERY checkpoint on the IDENTICAL exploration
    trajectory, observations, revealed DAG, and sound bounds (neither monitor stops or alters
    exploration until BOTH certify or the budget is exhausted):
      1. ``marginal_dag`` : R_t^marg(a)  = [max_{b != a} U_t(b) - L_t(a)]_+
      2. ``joint_dag``    : R_t^joint(a) = [max_{v in O_t(a)} U_t(v) - L_t(a)]_+
  - Additional structural control (Section 7):
      3. ``marginal_tree``: Separate no-canonical-merging tree execution of each policy (disabling
         transposition merging completely, reporting canonical merging gain separately from pure
         matched-trajectory shared-frontier cancellation gain).

Cohorts (450 boards total -> 1,350 matched DAG trajectories + 1,350 no-merge tree controls):
  - ``val_150``  : Exact existing 150 v20 boards (50 S1 12-18 tiles, 50 S2 19-26, 50 S3 22-30).
  - ``conf_300`` : 300 strictly disjoint independent confirmation boards (100 per stratum),
                   evaluated with identical frozen settings.

Essential correctness audits enforced at EVERY checkpoint:
  1. Pathwise dominance R_t^joint(a) <= R_t^marg(a) for every action a and tau_joint <= tau_marg.
  2. Independent revealed-DAG BFS verifying every cancelled sink is genuinely reachable from a
     using strictly revealed edges (zero hidden descendant information).
  3. Offline optimal DP root values isolated strictly to post-hoc regret / false-certificate audit.
  4. Small-board exact enumeration check verifying frontier certificate soundness (R_joint >= true
     regret) and exact equality at full expansion with exact leaf means.
  5. Full accounting of evaluations, expansions, materialized nodes, and certificate-maintenance time.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
import json
import math
import multiprocessing as mp
from pathlib import Path
import random
import sys
import time
from typing import Any

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from dagcert._core._samegame_engine import Moves, finish, tiles
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)
from experiment.protein_engineering.exp_v20_real_implicit_search import (
    _build_150_stratified_boards,
    _generate_endgame_samegame_board,
    _prepare_samegame_ground_truth,
)

DEST = ROOT / "results/bayesian_ucd_v1/v40_samegame_policy_indep_cert"
POLICIES: tuple[str, ...] = ("pw_uct", "best_first_bnb", "growing_cd_joint")
EPS = 0.05
DELTA = 0.05
MAX_EVALS = 1000
MAX_EXP = 400
BUDGET_CURVE_GRID: tuple[int, ...] = tuple(range(0, 1001, 25))


def _build_conf_300_boards(existing_boards: set[tuple], smoke: bool = False) -> list[tuple[str, str, tuple, int]]:
    """Build 300 strictly disjoint confirmation boards (100 per stratum) with frozen v20 generators."""
    n_per = 4 if smoke else 100
    seen = set(existing_boards)
    out: list[tuple[str, str, tuple, int]] = []
    specs = (
        ("S1_endgame_12_18", "C1", 7, 7, 12, 18, 2026901),
        ("S2_endgame_19_26", "C2", 8, 8, 19, 26, 2026902),
        ("S3_large_22_30_std", "C3", 9, 9, 22, 30, 2026903),
    )
    for stratum, pfx, rows, cols, tmin, tmax, rseed in specs:
        rng = random.Random(rseed)
        added = 0
        while added < n_per:
            b = _generate_endgame_samegame_board(rows, cols, 5, tmin, tmax, rng)
            if b in seen:
                continue
            seen.add(b)
            out.append((stratum, f"{pfx}_{added:03d}_t{tiles(b)}", b, 4))
            added += 1
    return out


def _det_bounds(b: tuple, sc: int, b_norm: int, scale: float) -> tuple[float, float]:
    """100% sound deterministic combinatorial [L_det, U_det] enclosing every legal continuation."""
    if not b:
        v = min(1.0, max(0.0, (sc + 1000.0 + b_norm) / scale))
        return v, v
    lb = max(0.0, (sc + finish(b) + b_norm) / scale)
    cnts = Counter(c for col in b for c in col).values()
    mrem = sum(max(n - 2, 0) ** 2 for n in cnts) + (0 if 1 in cnts else 1000)
    ub = min(1.0, (sc + mrem + b_norm) / scale)
    return min(lb, ub), max(lb, ub)


def _independent_revealed_bfs_reach(children: list[list[int]], root_child: int) -> set[int]:
    """Independent BFS strictly over revealed edges from root_child (zero hidden descendant info)."""
    vis = {root_child}
    q = deque([root_child])
    while q:
        u = q.popleft()
        for c in children[u]:
            if c not in vis:
                vis.add(c)
                q.append(c)
    return vis


def _exact_small_board_enumeration_audit(
    board: tuple,
    horizon: int,
    true_rv: np.ndarray,
    pool_cache: dict[tuple, tuple[float, ...]],
) -> dict[str, Any]:
    """Audit full-expansion exact-mean Joint certificate against offline exact root regret."""
    moves_fn = Moves()
    root_acts = moves_fn(board)
    k_act = len(root_acts)
    id_to_st: list[tuple] = []
    st_to_id: dict[tuple, int] = {}
    children: list[list[int]] = []
    is_term: list[bool] = []
    action_mask: list[int] = []
    frontier: list[int] = []
    terminals: list[int] = []

    def _prop(nid: int, bit: int) -> None:
        if (action_mask[nid] & bit) == bit:
            return
        stk = [nid]
        while stk:
            u = stk.pop()
            if (action_mask[u] & bit) == bit:
                continue
            action_mask[u] |= bit
            for c in children[u]:
                if (action_mask[c] & bit) != bit:
                    stk.append(c)

    def _reg(st: tuple, mask: int) -> int:
        ex = st_to_id.get(st)
        if ex is not None:
            _prop(ex, mask)
            return ex
        nid = len(id_to_st)
        id_to_st.append(st)
        st_to_id[st] = nid
        children.append([])
        b, sc, rem = st
        term = (rem <= 0) or (len(moves_fn(b)) == 0)
        is_term.append(term)
        action_mask.append(mask)
        if term:
            terminals.append(nid)
        else:
            frontier.append(nid)
        return nid

    _reg((board, 0, horizon), 0)
    frontier.clear()
    for a, (nxt, g) in enumerate(root_acts):
        cid = _reg((nxt, g, horizon - 1), 1 << a)
        children[0].append(cid)

    # Expand entire horizon-4 DAG (bounded to <= 4,000 expansions for compact boards)
    cap_enum = 4000
    exp_cnt = 0
    while frontier and exp_cnt < cap_enum:
        u = frontier.pop()
        exp_cnt += 1
        b, sc, rem = id_to_st[u]
        for nxt, g in moves_fn(b):
            cid = _reg((nxt, sc + g, rem - 1), action_mask[u])
            children[u].append(cid)
    if frontier:
        return {"enumerated": False, "max_abs_err": 0.0}

    # Exact leaf means (L == U == mu) -> Joint certificate MUST equal exact root regret to < 1e-12!
    leaf_mu = {}
    for tid in terminals:
        b, sc, _ = id_to_st[tid]
        pl = pool_cache[(b, sc)]
        leaf_mu[tid] = float(sum(pl)) / float(len(pl))
    opt_v = float(np.max(true_rv))
    max_err = 0.0
    for a in range(k_act):
        bit = 1 << a
        in_v = max(leaf_mu[tid] for tid in terminals if action_mask[tid] & bit)
        out_vals = [leaf_mu[tid] for tid in terminals if not (action_mask[tid] & bit)]
        r_joint = max(0.0, (max(out_vals) - in_v)) if out_vals else 0.0
        r_true = max(0.0, opt_v - float(true_rv[a]))
        max_err = max(max_err, abs(r_joint - r_true))
    return {"enumerated": True, "max_abs_err": max_err, "n_nodes_full": len(id_to_st)}


def _run_matched_samegame_trajectory(
    board: tuple,
    horizon: int,
    *,
    policy: str,
    canonical_merge: bool,
    pool_cache: dict[tuple, tuple[float, ...]],
    b_norm: int,
    scale: float,
    epsilon: float = EPS,
    delta: float = DELTA,
    max_evaluations: int = MAX_EVALS,
    max_expansions: int = MAX_EXP,
    seed: int = 0,
    verify_bfs_reach: bool = True,
) -> dict[str, Any]:
    """Execute ONE exploration trajectory and evaluate Marginal & Joint monitors at EVERY checkpoint.

    CRITICAL PROTOCOL INVARIANT:
      - Offline ``true_rv`` is NEVER passed into this function (100% blind to ground truth!).
      - When ``canonical_merge=True`` (DAG mode), BOTH ``marginal_dag`` and ``joint_dag`` observe
        the exact same revealed DAG, observations, and intervals at every checkpoint, and the
        trajectory continues until BOTH monitors certify or ``max_evaluations`` is exhausted.
      - When ``canonical_merge=False`` (Tree structural control), every registered state gets a
        fresh tree node ID (zero transposition merging), and ``marginal_tree`` stops on certification
        or budget exhaustion.
    """
    t0 = time.perf_counter()
    moves_fn = Moves()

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

    t_n: dict[int, int] = {}
    t_sum: dict[int, float] = {}
    t_sq: dict[int, float] = {}
    puct_n: dict[int, int] = {}
    puct_sum: dict[int, float] = {}

    def _propagate_mask(nid: int, bit: int) -> None:
        if (action_mask[nid] & bit) == bit:
            return
        stk = [nid]
        while stk:
            u = stk.pop()
            if (action_mask[u] & bit) == bit:
                continue
            action_mask[u] |= bit
            for c in children[u]:
                if (action_mask[c] & bit) != bit:
                    stk.append(c)

    def register(st: tuple, mask: int) -> int:
        nonlocal n_merges
        if canonical_merge:
            ex = st_to_id.get(st)
            if ex is not None:
                n_merges += 1
                _propagate_mask(ex, mask)
                return ex
        nid = len(id_to_st)
        id_to_st.append(st)
        if canonical_merge:
            st_to_id[st] = nid
        children.append([])
        b, sc, rem = st
        term = (rem <= 0) or (len(moves_fn(b)) == 0)
        is_term.append(term)
        action_mask.append(mask)
        ld, ud = _det_bounds(b, sc, b_norm, scale)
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
        y = rollout_draw(b, sc, ci)
        t_n[tid] = ci + 1
        t_sum[tid] = t_sum.get(tid, 0.0) + y
        t_sq[tid] = t_sq.get(tid, 0.0) + y * y
        n_evals += 1
        unique_q.add(tid)
        return y

    # Identical v20 initialization: root + K root children + 1 greedy leaf per root action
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

    def _structural_stats(cand_a: int) -> dict[str, Any]:
        n_term = len(terminals)
        n_fr = len(frontier)
        n_sinks = n_term + n_fr
        sh_fr = sum(1 for fid in frontier if action_mask[fid].bit_count() >= 2)
        sh_term = sum(1 for tid in terminals if action_mask[tid].bit_count() >= 2)
        bit_a = 1 << cand_a
        canc_fr = sum(1 for fid in frontier if (action_mask[fid] & bit_a))
        canc_term = sum(1 for tid in terminals if (action_mask[tid] & bit_a))
        return {
            "n_sinks": n_sinks,
            "n_frontier": n_fr,
            "shared_frontier_frac": round(float(sh_fr) / max(1, n_fr), 4),
            "shared_sink_frac": round(float(sh_fr + sh_term) / max(1, n_sinks), 4),
            "cancelled_frontier_nodes": int(canc_fr),
            "cancelled_sinks": int(canc_fr + canc_term),
            "transposition_merges": int(n_merges),
        }

    # Stopping monitor records
    rec_marg: dict[str, Any] | None = None
    rec_joint: dict[str, Any] | None = None
    cert_time_marg = 0.0
    cert_time_joint = 0.0
    n_checkpoints = 0
    n_dominance_violations = 0
    n_bfs_reach_checks = 0
    n_bfs_reach_violations = 0

    for _it in range(max_evaluations * 3 + max_expansions * 3 + 50):
        n_checkpoints += 1
        # Shared statistical interval snapshot passed identically to BOTH monitors!
        t_iv0 = time.perf_counter()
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
        dt_shared = time.perf_counter() - t_iv0

        # ------------------------------------------------------------------
        # Monitor 1: Marginal certificate R_t^marg(a) = [max_{b!=a} U(b) - L(a)]_+
        # ------------------------------------------------------------------
        tm0 = time.perf_counter()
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
        r_marg_arr = [0.0] * k_act
        marg_best_a, marg_best_reg, marg_best_out = 0, math.inf, -1
        for a in range(k_act):
            rivals = [b for b in range(k_act) if b != a]
            if rivals:
                top_r = max(rivals, key=lambda b: act_u[b])
                ra = max(0.0, act_u[top_r] - act_l[a])
                out_r = act_top[top_r]
            else:
                ra, out_r = 0.0, -1
            r_marg_arr[a] = ra
            if ra < marg_best_reg:
                marg_best_reg, marg_best_a, marg_best_out = ra, a, out_r
        cert_time_marg += dt_shared + (time.perf_counter() - tm0)

        # ------------------------------------------------------------------
        # Monitor 2: Joint certificate R_t^joint(a) = [max_{v in O_t(a)} U(v) - L(a)]_+
        # ------------------------------------------------------------------
        tj0 = time.perf_counter()
        r_joint_arr = [0.0] * k_act
        joint_best_a, joint_best_reg, joint_best_out = 0, math.inf, -1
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
            ra = max(0.0, w_u - act_l[a]) if w_id >= 0 else 0.0
            r_joint_arr[a] = ra
            if ra < joint_best_reg:
                joint_best_reg, joint_best_a, joint_best_out = ra, a, w_id
        cert_time_joint += dt_shared + (time.perf_counter() - tj0)

        # ESSENTIAL CORRECTNESS AUDIT #1: Exact pathwise dominance at EVERY checkpoint!
        for a in range(k_act):
            if r_joint_arr[a] > r_marg_arr[a] + 1e-12:
                n_dominance_violations += 1
                raise AssertionError(
                    f"Pathwise dominance violated at ckpt {n_checkpoints}, action {a}: "
                    f"R_joint={r_joint_arr[a]} > R_marg={r_marg_arr[a]}"
                )

        # Record first certification time of each monitor WITHOUT stopping early (in DAG mode)!
        if rec_joint is None and joint_best_reg <= epsilon:
            # ESSENTIAL CORRECTNESS AUDIT #4: Independent revealed-DAG BFS verification on certification!
            if verify_bfs_reach:
                n_bfs_reach_checks += 1
                bfs_vis = _independent_revealed_bfs_reach(children, children[0][joint_best_a])
                bit_j = 1 << joint_best_a
                for vid in list(frontier) + list(terminals):
                    if (action_mask[vid] & bit_j) and (vid not in bfs_vis):
                        n_bfs_reach_violations += 1
                        raise AssertionError(f"Cancelled sink {vid} not reachable from action {joint_best_a}!")
            st_j = _structural_stats(joint_best_a)
            rec_joint = {
                "certified": True,
                "recommended_root": int(joint_best_a),
                "n_evaluations": int(n_evals),
                "n_expansions": int(n_exp),
                "n_nodes": int(len(id_to_st)),
                "n_unique_terminals": int(len(unique_q)),
                "cert_bound_at_stop": float(joint_best_reg),
                "cert_maint_time_s": round(cert_time_joint, 5),
                "total_runtime_s": round(time.perf_counter() - t0, 5),
                **st_j,
            }

        if rec_marg is None and marg_best_reg <= epsilon:
            st_m = _structural_stats(marg_best_a)
            rec_marg = {
                "certified": True,
                "recommended_root": int(marg_best_a),
                "n_evaluations": int(n_evals),
                "n_expansions": int(n_exp),
                "n_nodes": int(len(id_to_st)),
                "n_unique_terminals": int(len(unique_q)),
                "cert_bound_at_stop": float(marg_best_reg),
                "cert_maint_time_s": round(cert_time_marg, 5),
                "total_runtime_s": round(time.perf_counter() - t0, 5),
                **st_m,
            }

        # Stopping rule for trajectory loop:
        #   - Tree control (canonical_merge=False): only tracks marginal_tree -> stop when rec_marg is set!
        #   - Matched DAG (canonical_merge=True): continue until BOTH monitors certify or budget exhausted!
        if (not canonical_merge) and (rec_marg is not None):
            break
        if canonical_merge and (rec_marg is not None) and (rec_joint is not None):
            break
        if n_evals >= max_evaluations:
            break

        # ------------------------------------------------------------------
        # Exploration step: strictly independent of which monitor certified!
        # ------------------------------------------------------------------
        if policy == "pw_uct":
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
                # Monitor-independent fallback: best empirical lower-bound inside witness
                best_emp_a = max(range(k_act), key=lambda a: (act_l[a], -a))
                query_term(act_best_in[best_emp_a] if act_best_in[best_emp_a] >= 0 else terminals[0])
            continue

        if policy == "best_first_bnb":
            # Exact frozen v20 Best-First Branch-and-Bound acquisition (marginal driver)
            drv_a, drv_out = marg_best_a, marg_best_out
            if frontier and n_exp < max_expansions:
                top_f = max(frontier, key=lambda u: u_det_arr[u])
                if u_det_arr[top_f] > (term_iv[act_best_in[drv_a]][0] if act_best_in[drv_a] >= 0 else 0.0) + epsilon:
                    expand_node(top_f)
                    continue
        else:
            # Exact frozen v20 Growing CD-Joint acquisition (joint driver, independent of stopping!)
            drv_a, drv_out = joint_best_a, joint_best_out

        in_id = act_best_in[drv_a]
        in_w = (term_iv[in_id][1] - term_iv[in_id][0]) if in_id >= 0 else 1.0
        if drv_out >= 0 and drv_out in frontier and n_exp < max_expansions:
            if (u_det_arr[drv_out] - (term_iv[in_id][0] if in_id >= 0 else 0.0)) > max(epsilon, 1.2 * in_w):
                expand_node(drv_out)
                continue
        bit_b = 1 << drv_a
        in_frs = [fid for fid in frontier if action_mask[fid] & bit_b]
        if in_frs and n_exp < max_expansions:
            best_if = max(in_frs, key=lambda u: u_det_arr[u])
            if in_id < 0 or u_det_arr[best_if] > term_iv[in_id][1] + 0.5 * epsilon:
                expand_node(best_if)
                continue
        if drv_out >= 0 and is_term[drv_out]:
            out_w = term_iv[drv_out][1] - term_iv[drv_out][0]
            query_term(in_id if in_w >= out_w else drv_out)
        elif in_id >= 0:
            query_term(in_id)
        else:
            query_term(terminals[0])

    # Finalize censored monitors at cap
    rt_end = round(time.perf_counter() - t0, 5)
    if rec_joint is None:
        st_j = _structural_stats(joint_best_a)
        rec_joint = {
            "certified": False,
            "recommended_root": int(joint_best_a),
            "n_evaluations": int(max_evaluations),
            "n_expansions": int(n_exp),
            "n_nodes": int(len(id_to_st)),
            "n_unique_terminals": int(len(unique_q)),
            "cert_bound_at_stop": float(joint_best_reg),
            "cert_maint_time_s": round(cert_time_joint, 5),
            "total_runtime_s": rt_end,
            **st_j,
        }
    if rec_marg is None:
        st_m = _structural_stats(marg_best_a)
        rec_marg = {
            "certified": False,
            "recommended_root": int(marg_best_a),
            "n_evaluations": int(max_evaluations),
            "n_expansions": int(n_exp),
            "n_nodes": int(len(id_to_st)),
            "n_unique_terminals": int(len(unique_q)),
            "cert_bound_at_stop": float(marg_best_reg),
            "cert_maint_time_s": round(cert_time_marg, 5),
            "total_runtime_s": rt_end,
            **st_m,
        }

    # Hard assertion: pathwise stopping-time dominance tau_joint <= tau_marg!
    if canonical_merge:
        assert rec_joint["n_evaluations"] <= rec_marg["n_evaluations"], (
            f"tau_joint evals {rec_joint['n_evaluations']} > tau_marg {rec_marg['n_evaluations']}"
        )
        assert rec_joint["n_expansions"] <= rec_marg["n_expansions"], (
            f"tau_joint exps {rec_joint['n_expansions']} > tau_marg {rec_marg['n_expansions']}"
        )
        assert rec_joint["n_nodes"] <= rec_marg["n_nodes"], (
            f"tau_joint nodes {rec_joint['n_nodes']} > tau_marg {rec_marg['n_nodes']}"
        )
        if rec_marg["certified"]:
            assert rec_joint["certified"], "Marginal certified without Joint certifying!"

    # Also capture final revealed graph overlap at end of trajectory (or joint stop)
    return {
        "marginal": rec_marg,
        "joint": rec_joint,
        "audit": {
            "n_checkpoints": int(n_checkpoints),
            "n_dominance_violations": int(n_dominance_violations),
            "n_bfs_reach_checks": int(n_bfs_reach_checks),
            "n_bfs_reach_violations": int(n_bfs_reach_violations),
        },
    }


def _board_worker(task: tuple) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    cohort, stratum, bid, board, horizon, max_evals, max_exp, do_enum_audit = task
    true_rv, total_nodes_est, pool_cache, b_norm, scale = _prepare_samegame_ground_truth(
        board, horizon, n_playouts=12
    )
    opt_v = float(np.max(true_rv))
    bid_seed = 2026 + (
        int.from_bytes(hashlib.blake2b(bid.encode("utf-8"), digest_size=4).digest(), "little") % 100000
    )

    enum_info = {"enumerated": False, "max_abs_err": 0.0}
    if do_enum_audit:
        enum_info = _exact_small_board_enumeration_audit(board, horizon, true_rv, pool_cache)

    rows: list[dict[str, Any]] = []
    tot_ckpts = 0
    tot_dom_v = 0
    tot_bfs_c = 0
    tot_bfs_v = 0

    for pol in POLICIES:
        # 1. Matched-trajectory DAG run: BOTH marginal_dag & joint_dag on IDENTICAL trajectory!
        res_dag = _run_matched_samegame_trajectory(
            board, horizon, policy=pol, canonical_merge=True,
            pool_cache=pool_cache, b_norm=b_norm, scale=scale,
            epsilon=EPS, delta=DELTA, max_evaluations=max_evals, max_expansions=max_exp,
            seed=bid_seed, verify_bfs_reach=True,
        )
        au = res_dag["audit"]
        tot_ckpts += au["n_checkpoints"]
        tot_dom_v += au["n_dominance_violations"]
        tot_bfs_c += au["n_bfs_reach_checks"]
        tot_bfs_v += au["n_bfs_reach_violations"]

        # Record shared-overlap at joint stop for overlap-binned analysis on BOTH paired monitors
        ref_overlap = float(res_dag["joint"]["shared_sink_frac"])
        ref_fr_overlap = float(res_dag["joint"]["shared_frontier_frac"])

        for mon_name, rdict in (("marginal_dag", res_dag["marginal"]), ("joint_dag", res_dag["joint"])):
            act = int(rdict["recommended_root"])
            tr = max(0.0, opt_v - float(true_rv[act]))
            # Essential audit #7: soundness check on every monitor (bound >= true regret)!
            sound_ok = bool(rdict["cert_bound_at_stop"] + 1e-9 >= tr)
            rows.append(
                {
                    "cohort": cohort,
                    "stratum": stratum,
                    "board_id": bid,
                    "n_tiles": int(tiles(board)),
                    "policy": pol,
                    "monitor": mon_name,
                    "canonical_merge": True,
                    "shared_cancellation": bool(mon_name == "joint_dag"),
                    "total_nodes_est": int(total_nodes_est),
                    "true_root_regret": float(tr),
                    "false_certificate": bool(rdict["certified"] and tr > EPS + 1e-9),
                    "bound_sound": sound_ok,
                    "ref_shared_sink_frac": ref_overlap,
                    "ref_shared_frontier_frac": ref_fr_overlap,
                    **rdict,
                }
            )

        # 2. Separate no-canonical-merging Tree structural control (marginal_tree)
        res_tree = _run_matched_samegame_trajectory(
            board, horizon, policy=pol, canonical_merge=False,
            pool_cache=pool_cache, b_norm=b_norm, scale=scale,
            epsilon=EPS, delta=DELTA, max_evaluations=max_evals, max_expansions=max_exp,
            seed=bid_seed, verify_bfs_reach=False,
        )
        rt_m = res_tree["marginal"]
        act_t = int(rt_m["recommended_root"])
        tr_t = max(0.0, opt_v - float(true_rv[act_t]))
        rows.append(
            {
                "cohort": cohort,
                "stratum": stratum,
                "board_id": bid,
                "n_tiles": int(tiles(board)),
                "policy": pol,
                "monitor": "marginal_tree",
                "canonical_merge": False,
                "shared_cancellation": False,
                "total_nodes_est": int(total_nodes_est),
                "true_root_regret": float(tr_t),
                "false_certificate": bool(rt_m["certified"] and tr_t > EPS + 1e-9),
                "bound_sound": bool(rt_m["cert_bound_at_stop"] + 1e-9 >= tr_t),
                "ref_shared_sink_frac": ref_overlap,
                "ref_shared_frontier_frac": ref_fr_overlap,
                **rt_m,
            }
        )

    audit_rec = {
        "board_id": bid,
        "checkpoints": tot_ckpts,
        "dominance_violations": tot_dom_v,
        "bfs_reach_checks": tot_bfs_c,
        "bfs_reach_violations": tot_bfs_v,
        "enum_audited": bool(enum_info["enumerated"]),
        "enum_max_abs_err": float(enum_info["max_abs_err"]),
    }
    return rows, audit_rec


def _paired_board_boot(
    df_j: pd.DataFrame,
    df_m: pd.DataFrame,
    *,
    rng: np.random.Generator,
    n_boot: int = 10000,
) -> dict[str, Any]:
    """Board-level paired bootstrap 95% CIs comparing Joint vs. Marginal (never dropping uncensored runs!)."""
    m = df_j[
        ["board_id", "n_evaluations", "n_expansions", "n_nodes", "certified", "total_runtime_s"]
    ].merge(
        df_m[["board_id", "n_evaluations", "n_expansions", "n_nodes", "certified", "total_runtime_s"]],
        on="board_id",
        suffixes=("_j", "_m"),
    )
    n = len(m)
    if n == 0:
        return {}
    idx = rng.integers(0, n, size=(n_boot, n))

    def _pair_metric(col: str) -> dict[str, Any]:
        xj = m[f"{col}_j"].to_numpy(dtype=np.float64)
        xm = m[f"{col}_m"].to_numpy(dtype=np.float64)
        mj, mm = float(np.mean(xj)), float(np.mean(xm))
        rat = mj / max(1e-12, mm)
        spd = mm / max(1e-12, mj)
        br = np.mean(xj[idx], axis=1) / np.maximum(1e-12, np.mean(xm[idx], axis=1))
        bs = np.mean(xm[idx], axis=1) / np.maximum(1e-12, np.mean(xj[idx], axis=1))
        return {
            "mean_joint": round(mj, 2),
            "mean_marg": round(mm, 2),
            "ratio_j_over_m": round(rat, 4),
            "ratio_ci95": [round(float(np.quantile(br, 0.025)), 4), round(float(np.quantile(br, 0.975)), 4)],
            "speedup_m_over_j": round(spd, 4),
            "speedup_ci95": [round(float(np.quantile(bs, 0.025)), 4), round(float(np.quantile(bs, 0.975)), 4)],
        }

    cj = m["certified_j"].to_numpy(dtype=np.float64)
    cm = m["certified_m"].to_numpy(dtype=np.float64)
    cdiff = 100.0 * (np.mean(cj[idx], axis=1) - np.mean(cm[idx], axis=1))
    return {
        "n_boards": int(n),
        "cert_joint_pct": round(100.0 * float(np.mean(cj)), 2),
        "cert_marg_pct": round(100.0 * float(np.mean(cm)), 2),
        "cert_gain_pp": round(100.0 * float(np.mean(cj) - np.mean(cm)), 2),
        "cert_gain_pp_ci95": [round(float(np.quantile(cdiff, 0.025)), 2), round(float(np.quantile(cdiff, 0.975)), 2)],
        "evaluations": _pair_metric("n_evaluations"),
        "expansions": _pair_metric("n_expansions"),
        "nodes": _pair_metric("n_nodes"),
        "strictly_faster_pct": round(100.0 * float(np.mean(m["n_evaluations_j"] < m["n_evaluations_m"])), 2),
        "joint_only_cert_pct": round(100.0 * float(np.mean((cj > 0.5) & (cm < 0.5))), 2),
    }


def _cert_budget_curve(df: pd.DataFrame) -> dict[str, list[float]]:
    ev = df["n_evaluations"].to_numpy(dtype=np.float64)
    ok = df["certified"].to_numpy(dtype=bool)
    vals = [round(100.0 * float(np.mean(ok & (ev <= b))), 2) for b in BUDGET_CURVE_GRID]
    return {"budgets": list(BUDGET_CURVE_GRID), "cert_pct": vals}


def _summarize_v40(df: pd.DataFrame, audit_recs: list[dict[str, Any]]) -> dict[str, Any]:
    rng = np.random.default_rng(20261129)
    out: dict[str, Any] = {
        "audit": {},
        "cells": {},
        "paired_joint_vs_marg_dag": {},
        "paired_dag_vs_tree_marg": {},
        "cert_curves": {},
        "overlap_mechanism": {},
    }

    # Global correctness audit summary
    enum_ok = [a for a in audit_recs if a["enum_audited"]]
    out["audit"] = {
        "n_boards_total": int(len(audit_recs)),
        "n_dag_trajectories": int(len(df[df["monitor"] == "joint_dag"])),
        "total_checkpoints_audited": int(sum(a["checkpoints"] for a in audit_recs)),
        "pathwise_dominance_violations": int(sum(a["dominance_violations"] for a in audit_recs)),
        "bfs_reachability_checks": int(sum(a["bfs_reach_checks"] for a in audit_recs)),
        "bfs_reachability_violations": int(sum(a["bfs_reach_violations"] for a in audit_recs)),
        "total_false_certificates": int(df["false_certificate"].sum()),
        "total_unsound_bounds": int((~df["bound_sound"]).sum()),
        "small_board_enum_audited": int(len(enum_ok)),
        "small_board_enum_max_abs_err": round(max((a["enum_max_abs_err"] for a in enum_ok), default=0.0), 12),
    }

    def _agg(sub: pd.DataFrame) -> dict[str, Any]:
        ev = sub["n_evaluations"].to_numpy(dtype=np.float64)
        idx = rng.integers(0, len(ev), size=(5000, len(ev)))
        m_ev, lo_ev, hi_ev = _boot_mean_ci(ev, idx)
        n_fc = int(sub["false_certificate"].sum())
        fc_lo, fc_hi = cp_two_sided_95(n_fc, len(sub))
        return {
            "n": int(len(sub)),
            "cert_pct": round(100.0 * float(sub["certified"].mean()), 2),
            "mean_evals": round(m_ev, 1),
            "evals_ci95": [round(lo_ev, 1), round(hi_ev, 1)],
            "median_evals": round(float(np.median(ev)), 1),
            "mean_expansions": round(float(sub["n_expansions"].mean()), 1),
            "mean_nodes": round(float(sub["n_nodes"].mean()), 1),
            "false_certs": n_fc,
            "emp_error_cp95_pct": [round(100.0 * fc_lo, 3), round(100.0 * fc_hi, 3)],
            "mean_true_regret": round(float(sub["true_root_regret"].mean()), 5),
            "mean_shared_frontier_frac": round(float(sub["shared_frontier_frac"].mean()), 4),
            "mean_shared_sink_frac": round(float(sub["shared_sink_frac"].mean()), 4),
            "mean_cancelled_frontier": round(float(sub["cancelled_frontier_nodes"].mean()), 1),
            "mean_cancelled_sinks": round(float(sub["cancelled_sinks"].mean()), 1),
            "mean_merges": round(float(sub["transposition_merges"].mean()), 1),
            "mean_cert_maint_ms": round(1000.0 * float(sub["cert_maint_time_s"].mean()), 2),
            "mean_total_ms": round(1000.0 * float(sub["total_runtime_s"].mean()), 2),
        }

    # Slices: val_150, conf_300, pooled_450 (both overall and per stratum!)
    cohort_slices = (
        ("val_150", df[df["cohort"] == "val_150"]),
        ("conf_300", df[df["cohort"] == "conf_300"]),
        ("pooled_450", df),
    )
    for cname, cdf in cohort_slices:
        if len(cdf) == 0:
            continue
        for pol in POLICIES:
            pdf = cdf[cdf["policy"] == pol]
            for mon in ("marginal_tree", "marginal_dag", "joint_dag"):
                mdf = pdf[pdf["monitor"] == mon]
                if len(mdf) == 0:
                    continue
                out["cells"][f"{cname}__ALL__{pol}__{mon}"] = _agg(mdf)
                out["cert_curves"][f"{cname}__ALL__{pol}__{mon}"] = _cert_budget_curve(mdf)
            out["paired_joint_vs_marg_dag"][f"{cname}__ALL__{pol}"] = _paired_board_boot(
                pdf[pdf["monitor"] == "joint_dag"], pdf[pdf["monitor"] == "marginal_dag"], rng=rng
            )
            out["paired_dag_vs_tree_marg"][f"{cname}__ALL__{pol}"] = _paired_board_boot(
                pdf[pdf["monitor"] == "marginal_dag"], pdf[pdf["monitor"] == "marginal_tree"], rng=rng
            )
            for st, sdf in pdf.groupby("stratum"):
                for mon in ("marginal_tree", "marginal_dag", "joint_dag"):
                    mdf = sdf[sdf["monitor"] == mon]
                    if len(mdf) > 0:
                        out["cells"][f"{cname}__{st}__{pol}__{mon}"] = _agg(mdf)
                        out["cert_curves"][f"{cname}__{st}__{pol}__{mon}"] = _cert_budget_curve(mdf)
                out["paired_joint_vs_marg_dag"][f"{cname}__{st}__{pol}"] = _paired_board_boot(
                    sdf[sdf["monitor"] == "joint_dag"], sdf[sdf["monitor"] == "marginal_dag"], rng=rng
                )
                out["paired_dag_vs_tree_marg"][f"{cname}__{st}__{pol}"] = _paired_board_boot(
                    sdf[sdf["monitor"] == "marginal_dag"], sdf[sdf["monitor"] == "marginal_tree"], rng=rng
                )

    # Overlap-quartile mechanistic analysis on pooled_450
    for pol in POLICIES:
        pdf = df[(df["policy"] == pol) & (df["monitor"].isin(["joint_dag", "marginal_dag"]))]
        j_all = pdf[pdf["monitor"] == "joint_dag"]
        qs = np.quantile(j_all["ref_shared_sink_frac"].to_numpy(dtype=np.float64), [0.0, 0.25, 0.50, 0.75, 1.0])
        bins = []
        for qi in range(4):
            lo_q, hi_q = float(qs[qi]), float(qs[qi + 1])
            if qi < 3:
                mask = (pdf["ref_shared_sink_frac"] >= lo_q) & (pdf["ref_shared_sink_frac"] < hi_q)
            else:
                mask = (pdf["ref_shared_sink_frac"] >= lo_q) & (pdf["ref_shared_sink_frac"] <= hi_q + 1e-9)
            sub_b = pdf[mask]
            jb = sub_b[sub_b["monitor"] == "joint_dag"]
            mb = sub_b[sub_b["monitor"] == "marginal_dag"]
            if len(jb) > 0:
                pstat = _paired_board_boot(jb, mb, rng=rng, n_boot=4000)
                bins.append(
                    {
                        "quartile": qi + 1,
                        "overlap_range": [round(lo_q, 3), round(hi_q, 3)],
                        "mean_overlap": round(float(jb["ref_shared_sink_frac"].mean()), 3),
                        "mean_cancelled_frontier": round(float(jb["cancelled_frontier_nodes"].mean()), 1),
                        **pstat,
                    }
                )
        out["overlap_mechanism"][pol] = bins

    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v40: Search-Policy-Independent Joint Certification on SameGame")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=min(16, max(1, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    val_boards = _build_150_stratified_boards(smoke=args.smoke)
    existing_set = {b for _, _, b, _ in val_boards}
    conf_boards = _build_conf_300_boards(existing_set, smoke=args.smoke)

    max_ev, max_ex = (400, 180) if args.smoke else (MAX_EVALS, MAX_EXP)
    tasks: list[tuple] = []
    for st, bid, b, h in val_boards:
        do_enum = (st == "S1_endgame_12_18")
        tasks.append(("val_150", st, bid, b, h, max_ev, max_ex, do_enum))
    for st, bid, b, h in conf_boards:
        tasks.append(("conf_300", st, bid, b, h, max_ev, max_ex, False))

    all_rows: list[dict[str, Any]] = []
    audit_recs: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in tasks:
            rs, ar = _board_worker(tk)
            all_rows.extend(rs)
            audit_recs.append(ar)
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs = [ex.submit(_board_worker, tk) for tk in tasks]
            done = 0
            for f in as_completed(futs):
                rs, ar = f.result()
                all_rows.extend(rs)
                audit_recs.append(ar)
                done += 1
                if done % 75 == 0 or done == len(tasks):
                    print(f"[v40] Completed {done}/{len(tasks)} boards ({time.perf_counter() - t0:.1f}s)", flush=True)

    df = pd.DataFrame(all_rows).sort_values(
        ["cohort", "stratum", "policy", "monitor", "board_id"]
    ).reset_index(drop=True)
    summary = _summarize_v40(df, audit_recs)
    summary["meta"] = {
        "suite": "v40_samegame_policy_indep_cert",
        "git_commit": git_commit_hash(ROOT),
        "n_boards": int(len(tasks)),
        "n_rows": int(len(df)),
        "runtime_s": round(time.perf_counter() - t0, 2),
        "smoke": bool(args.smoke),
    }

    df.to_parquet(args.out_dir / "v40_samegame_policy_indep_cert.parquet", index=False)
    df.to_csv(args.out_dir / "v40_samegame_policy_indep_cert.csv", index=False)
    (args.out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    write_manifest(
        args.out_dir,
        experiment_name="v40_samegame_policy_indep_cert",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v40_samegame_policy_indep_cert.py"},
    )

    au = summary["audit"]
    print(f"\n[v40] Done {len(df)} rows ({len(tasks)} boards) in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    print(f"  AUDIT: {au}")
    for cname in ("val_150", "conf_300", "pooled_450"):
        print(f"\n  === {cname} (ALL strata) ===")
        for pol in POLICIES:
            p = summary["paired_joint_vs_marg_dag"][f"{cname}__ALL__{pol}"]
            t_c = summary["cells"][f"{cname}__ALL__{pol}__marginal_tree"]
            print(
                f"    {pol:18s} | Tree={t_c['cert_pct']:5.1f}% ({t_c['mean_evals']:5.1f}) "
                f"| MargDAG={p['cert_marg_pct']:5.1f}% ({p['evaluations']['mean_marg']:5.1f}) "
                f"| JointDAG={p['cert_joint_pct']:5.1f}% ({p['evaluations']['mean_joint']:5.1f}) "
                f"| +{p['cert_gain_pp']:4.1f}pp {p['cert_gain_pp_ci95']} | spd={p['evaluations']['speedup_m_over_j']:.2f}x {p['evaluations']['speedup_ci95']}"
            )


if __name__ == "__main__":
    main()
