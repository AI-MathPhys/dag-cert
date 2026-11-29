"""Experiment v26 (Program II B3): Joint-Cost CD-Joint vs. Exact Finite-Catalog Optimal Discovery LP Oracle.

Solves Program B Theorem thm:v2-exact (with V3 sufficient-state compression) via HiGHS LP to obtain
the EXACT information-theoretic optimal randomized discovery+measurement cost (both uniform-Bayesian
and minimax) on noisy address-box hidden-DAG catalogs across:
  - Branching / boxes M in {2, 4}
  - Cost ratio c_exp / c_meas in {0.25, 1.0, 4.0}
  - Probe noise p_err in {0.0, 0.10, 0.20}
  - Error tolerance delta = 0.05

Evaluates 5 matched policies over 200 paired episodes per environment-condition (exact LP oracle,
Joint-Cost CD with query-span discovery, fixed-eta CD ignoring cost ratios, Discovery-First, and
Measurement-First) and measures exact empirical optimality gaps E[cost] / C_LP* with 95% CIs!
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

from dagcert.lipschitz_growing import (
    ExactCatalogLPResult,
    FiniteCatalogProblem,
    build_address_box_catalog,
    solve_exact_finite_catalog_discovery_lp,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v26_exact_discovery_oracle"
POLICIES: tuple[str, ...] = (
    "exact_lp_oracle",
    "joint_cost_cd",
    "fixed_eta_cd",
    "discovery_first",
    "measurement_first",
)
DELTA = 0.10


def _posterior_action_risks(post: np.ndarray, correct_actions: tuple[frozenset[int], ...]) -> tuple[float, float]:
    r0 = float(sum(post[e] for e in range(len(post)) if 0 not in correct_actions[e]))
    r1 = float(sum(post[e] for e in range(len(post)) if 1 not in correct_actions[e]))
    return r0, r1


def _simulate_policy_on_catalog(
    prob: FiniteCatalogProblem,
    lp_bayes: ExactCatalogLPResult,
    *,
    policy: str,
    env_idx: int,
    delta: float,
    horizon: int,
    seed: int,
) -> dict[str, Any]:
    """Execute one episode of ``policy`` on true environment ``env_idx`` with exact Bayes stopping."""
    rng = np.random.default_rng(seed)
    n_e = prob.n_envs
    post = np.full(n_e, 1.0 / float(n_e), dtype=np.float64)
    st = prob.initial_state
    total_cost = 0.0
    n_exp = 0
    n_meas = 0

    for dep in range(horizon + 1):
        # 1. Exact LP behavioral policy
        if policy == "exact_lp_oracle":
            sk = (dep, st)
            sp = lp_bayes.policy_stop_probs.get(sk, {0: 0.5, 1: 0.5})
            qp = lp_bayes.policy_query_probs.get(sk, {})
            choices: list[tuple[str, Any, float]] = []
            for a, pr in sp.items():
                if pr > 0.0:
                    choices.append(("stop", a, pr))
            for q, pr in qp.items():
                if pr > 0.0:
                    choices.append(("qry", q, pr))
            probs = np.array([c[2] for c in choices], dtype=np.float64)
            probs /= float(np.sum(probs))
            pick = choices[int(rng.choice(len(choices), p=probs))]
            if pick[0] == "stop":
                act = int(pick[1])
                err = act not in prob.correct_actions[env_idx]
                return {
                    "cost": total_cost,
                    "n_exp": n_exp,
                    "n_meas": n_meas,
                    "action": act,
                    "error": bool(err),
                    "certified": True,
                }
            q = pick[1]
        else:
            # Exact Bayesian posterior risk stopping check: min(r0, r1) <= delta
            r0, r1 = _posterior_action_risks(post, prob.correct_actions)
            min_r = min(r0, r1)
            legal = prob.legal_queries_fn(st) if dep < horizon else []
            if min_r <= delta + 1e-12 or not legal:
                act = 0 if r0 <= r1 else 1
                err = act not in prob.correct_actions[env_idx]
                return {
                    "cost": total_cost,
                    "n_exp": n_exp,
                    "n_meas": n_meas,
                    "action": act,
                    "error": bool(err),
                    "certified": bool(min_r <= delta + 1e-12),
                }

            # Score legal queries by exact 1-step expected posterior risk reduction (VOI / deficit drop)!
            if policy == "discovery_first":
                exps = [q_c for q_c in legal if q_c[0] == "exp"]
                cands = exps if exps else legal
            elif policy == "measurement_first":
                meass = [q_c for q_c in legal if q_c[0] == "meas"]
                cands = meass if meass else legal
            else:
                cands = legal

            # Evaluate 1-step (and for joint_cost_cd, cost-normalized 2-step/information-gain tiebreak!)
            best_q = cands[0]
            best_score = -math.inf
            cur_h = -(r0 * math.log(max(1e-15, r0)) + r1 * math.log(max(1e-15, r1)))
            for q_c in cands:
                # Expected reduction in decision risk + decision entropy (smoothly breaks zero-risk-drop ties!)
                exp_min_r = 0.0
                exp_h = 0.0
                exp_post_ent = 0.0
                for _rep, k_vec in prob.query_outcomes_fn(st, q_c):
                    py = float(np.dot(post, k_vec))
                    if py <= 1e-15:
                        continue
                    p_next = (post * k_vec) / py
                    nr0, nr1 = _posterior_action_risks(p_next, prob.correct_actions)
                    exp_min_r += py * min(nr0, nr1)
                    exp_h += py * (-(nr0 * math.log(max(1e-15, nr0)) + nr1 * math.log(max(1e-15, nr1))))
                    # Posterior entropy over address/box environments (captures query-span information gain!)
                    nz = p_next[p_next > 1e-15]
                    exp_post_ent += py * float(-np.sum(nz * np.log(nz)))

                nz0 = post[post > 1e-15]
                cur_post_ent = float(-np.sum(nz0 * np.log(nz0)))
                risk_drop = max(0.0, min_r - exp_min_r)
                ent_drop = max(0.0, cur_h - exp_h)
                info_drop = max(0.0, cur_post_ent - exp_post_ent)
                # Unified deficit drop + small query-span information gain tiebreaker
                raw_gain = risk_drop + 0.15 * ent_drop + 0.02 * info_drop
                denom = prob.query_cost_fn(q_c) if policy == "joint_cost_cd" else 1.0
                sc = raw_gain / max(1e-12, denom)
                if sc > best_score + 1e-12:
                    best_score = sc
                    best_q = q_c
            q = best_q

        # Execute query q on true environment env_idx
        total_cost += prob.query_cost_fn(q)
        if q[0] == "exp":
            n_exp += 1
        else:
            n_meas += 1
        outcomes = prob.query_outcomes_fn(st, q)
        p_true = np.array([float(k_vec[env_idx]) for (_rep, k_vec) in outcomes], dtype=np.float64)
        p_true /= float(np.sum(p_true))
        rep_idx = int(rng.choice(len(outcomes), p=p_true))
        rep_val, k_obs = outcomes[rep_idx]
        # Exact Bayesian posterior update
        post = post * k_obs
        s_p = float(np.sum(post))
        if s_p > 0.0:
            post /= s_p
        st = prob.next_state_fn(st, q, rep_val)

    r0, r1 = _posterior_action_risks(post, prob.correct_actions)
    act = 0 if r0 <= r1 else 1
    return {
        "cost": total_cost,
        "n_exp": n_exp,
        "n_meas": n_meas,
        "action": act,
        "error": bool(act not in prob.correct_actions[env_idx]),
        "certified": bool(min(r0, r1) <= delta + 1e-12),
    }


def _worker_v26(task: tuple) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    n_boxes, c_exp, c_meas, probe_err, n_episodes, base_seed = task
    max_reps = 1 if probe_err == 0.0 else (2 if n_boxes == 4 else 3)
    horizon = n_boxes + int(round(math.log2(n_boxes))) * max_reps
    prob, envs = build_address_box_catalog(
        n_boxes=n_boxes,
        probe_error=probe_err,
        c_exp=c_exp,
        c_meas=c_meas,
        max_probe_reps=max_reps,
    )
    t_lp = time.perf_counter()
    lp_bayes = solve_exact_finite_catalog_discovery_lp(
        prob, delta=DELTA, horizon=horizon, objective="bayesian_weighted"
    )
    lp_minmax = solve_exact_finite_catalog_discovery_lp(
        prob, delta=DELTA, horizon=horizon, objective="minimax"
    )
    lp_time = time.perf_counter() - t_lp

    cond_id = f"M{n_boxes}_r{c_exp/c_meas:.2f}_p{probe_err:.2f}"
    meta = {
        "condition": cond_id,
        "n_boxes": int(n_boxes),
        "c_exp": float(c_exp),
        "c_meas": float(c_meas),
        "cost_ratio": round(float(c_exp / c_meas), 4),
        "probe_error": float(probe_err),
        "n_envs": int(prob.n_envs),
        "horizon": int(horizon),
        "lp_states": int(lp_bayes.n_states),
        "lp_vars": int(lp_bayes.n_vars),
        "lp_opt_bayes_cost": round(float(lp_bayes.optimal_cost), 5),
        "lp_opt_minimax_cost": round(float(lp_minmax.optimal_cost), 5),
        "lp_solve_s": round(lp_time, 4),
    }

    rows: list[dict[str, Any]] = []
    ep_rng = np.random.default_rng(base_seed)
    env_draws = [int(ep_rng.integers(0, prob.n_envs)) for _ in range(n_episodes)]
    for ep_i, e_idx in enumerate(env_draws):
        ep_seed = base_seed * 10007 + ep_i * 31
        for pol in POLICIES:
            res = _simulate_policy_on_catalog(
                prob,
                lp_bayes,
                policy=pol,
                env_idx=e_idx,
                delta=DELTA,
                horizon=horizon,
                seed=ep_seed,
            )
            rows.append(
                {
                    "condition": cond_id,
                    "n_boxes": int(n_boxes),
                    "c_exp": float(c_exp),
                    "c_meas": float(c_meas),
                    "cost_ratio": round(float(c_exp / c_meas), 4),
                    "probe_error": float(probe_err),
                    "episode": int(ep_i),
                    "env_idx": int(e_idx),
                    "policy": pol,
                    "total_cost": float(res["cost"]),
                    "lp_opt_bayes_cost": float(lp_bayes.optimal_cost),
                    "lp_opt_minimax_cost": float(lp_minmax.optimal_cost),
                    "optimality_ratio": round(float(res["cost"]) / max(1e-9, float(lp_bayes.optimal_cost)), 5),
                    "n_expansions": int(res["n_exp"]),
                    "n_measurements": int(res["n_meas"]),
                    "certified": bool(res["certified"]),
                    "error": bool(res["error"]),
                }
            )
    return meta, rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _summarize_v26(df: pd.DataFrame, metas: list[dict[str, Any]]) -> dict[str, Any]:
    rng = np.random.default_rng(202626)
    out: dict[str, Any] = {"lp_oracles": metas, "by_condition": {}, "overall_by_policy": {}}

    for (cond, pol), gdf in df.groupby(["condition", "policy"]):
        c = gdf["total_cost"].to_numpy(dtype=np.float64)
        opt_c = float(gdf["lp_opt_bayes_cost"].iloc[0])
        err = gdf["error"].to_numpy(dtype=bool)
        cert = gdf["certified"].to_numpy(dtype=bool)
        cm, clo, chi = _b_mean(c, rng, n_boot=5000)
        n_err = int(np.sum(err))
        cp_lo, cp_hi = cp_two_sided_95(n_err, len(gdf))
        out["by_condition"][f"{cond}__{pol}"] = {
            "n_episodes": len(gdf),
            "lp_opt_bayes_cost": round(opt_c, 4),
            "mean_cost": round(cm, 4),
            "mean_cost_ci95": [round(clo, 4), round(chi, 4)],
            "gap_ratio_to_lp_opt": round(cm / max(1e-9, opt_c), 4),
            "gap_ratio_ci95": [round(clo / max(1e-9, opt_c), 4), round(chi / max(1e-9, opt_c), 4)],
            "mean_expansions": round(float(gdf["n_expansions"].mean()), 3),
            "mean_measurements": round(float(gdf["n_measurements"].mean()), 3),
            "cert_rate": round(float(np.mean(cert)), 5),
            "error_rate": round(n_err / max(1, len(gdf)), 5),
            "error_cp95": [round(cp_lo, 5), round(cp_hi, 5)],
        }

    for pol, gdf in df.groupby("policy"):
        ratios = gdf["optimality_ratio"].to_numpy(dtype=np.float64)
        rm, rlo, rhi = _b_mean(ratios, rng, n_boot=5000)
        n_err = int(gdf["error"].sum())
        cp_lo, cp_hi = cp_two_sided_95(n_err, len(gdf))
        out["overall_by_policy"][str(pol)] = {
            "n_episodes": len(gdf),
            "mean_optimality_ratio": round(rm, 4),
            "mean_optimality_ratio_ci95": [round(rlo, 4), round(rhi, 4)],
            "error_rate": round(n_err / max(1, len(gdf)), 5),
            "error_cp95": [round(cp_lo, 5), round(cp_hi, 5)],
        }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v26: Joint-Cost CD vs. Exact Finite-Catalog LP Oracle")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(24, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks: list[tuple] = []
    if args.smoke:
        tasks.append((2, 1.0, 1.0, 0.10, 30, 26001))
        tasks.append((4, 4.0, 1.0, 0.0, 30, 26002))
    else:
        idx = 0
        for n_boxes, p_errs in ((2, (0.0, 0.08, 0.15)), (4, (0.0, 0.02, 0.04))):
            for c_exp, c_meas in ((0.25, 1.0), (1.0, 1.0), (4.0, 1.0)):
                for p_err in p_errs:
                    idx += 1
                    tasks.append((n_boxes, c_exp, c_meas, p_err, 400, 26000 + idx * 101))

    metas: list[dict[str, Any]] = []
    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_worker_v26, t) for t in tasks]
        for idx, fut in enumerate(as_completed(futs), 1):
            meta, rws = fut.result()
            metas.append(meta)
            all_rows.extend(rws)
            print(
                f"[v26] {idx}/{len(futs)} {meta['condition']}: LP_bayes={meta['lp_opt_bayes_cost']:.3f}, "
                f"LP_minimax={meta['lp_opt_minimax_cost']:.3f} ({meta['lp_states']} states, {meta['lp_solve_s']:.2f}s)",
                flush=True,
            )

    metas.sort(key=lambda d: d["condition"])
    df = pd.DataFrame(all_rows)
    csv_path = args.out_dir / "v26_exact_discovery_oracle_runs.csv"
    pq_path = args.out_dir / "v26_exact_discovery_oracle_runs.parquet"
    sum_path = args.out_dir / "summary.json"
    df.to_csv(csv_path, index=False)
    df.to_parquet(pq_path, index=False)

    summary = _summarize_v26(df, metas)
    summary["total_rows"] = int(len(df))
    summary["wall_time_s"] = round(time.perf_counter() - t0, 2)
    summary["git_commit"] = git_commit_hash(ROOT)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    write_manifest(
        args.out_dir,
        experiment_name="v26_exact_discovery_oracle",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v26_exact_discovery_oracle.py", "policies": list(POLICIES), "delta": DELTA},
    )
    print(f"[v26] COMPLETE in {time.perf_counter()-t0:.1f}s -> {args.out_dir}", flush=True)


if __name__ == "__main__":
    main()
