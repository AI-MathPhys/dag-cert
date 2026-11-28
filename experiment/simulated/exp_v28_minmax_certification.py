"""Experiment v28 (Program IV / Program D): Adversarial MIN--MAX Root Certification & Active Acquisition.

Evaluates alternating MIN--MAX DAGs across controllable:
  - Depth D in {2, 3, 4} (MAX->MIN->LEAF, MAX->MIN->MAX->LEAF, MAX->MIN->MAX->MIN->LEAF)
  - Transposition sharing rho in {0.0, 0.4, 0.8}
  - Feature dimension d in {2 (exact planar 1+2M(M-1) algebraic oracle audit!), 6 (higher-d)}

Decouples stopping and acquisition cleanly:
  - **Stopping comparison on identical paired trajectories:**
      1. ``marginal_interval``    : Bottom-up marginal interval propagation through MIN/MAX
      2. ``tractable_relaxation`` : 100%-sound polynomial-time strategy-pair relaxation (keeps cancellation!)
      3. ``exact_opposing``       : Exact winning--blocking opposing-mixture conic dual (Program D)
         (verified bit-exact against Program D V4's exact planar 1+2M(M-1) rational oracle on d=2!)
  - **Matched active acquisition policies:**
      1. ``opposing_mixture_cd``  : Contrast-directed acquisition targeting g* = Phi_W p* - Phi_H q*
      2. ``marginal_minmax_lucb`` : Marginal MIN--MAX LUCB (audited under both marginal & exact stopping)
      3. ``best_leaf``            : Outcome-identification baseline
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

from dagcert.growing import GrowingLinearPosterior
from dagcert.minmax_cert import (
    certify_minmax_action,
    check_minmax_stopping,
    generate_random_minmax_dag,
    select_minmax_arm,
    solve_exact_planar_minmax_ellipsoid,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v28_minmax_certification"
POLICIES: tuple[str, ...] = ("opposing_mixture_cd", "marginal_minmax_lucb", "best_leaf")
STOP_MODES: tuple[str, ...] = ("exact_opposing", "tractable_relaxation", "marginal_interval")
EPS = 0.03
DELTA = 0.05
OBS_STD = 0.15
CAP = 1200


def _worker_v28(task: tuple) -> list[dict[str, Any]]:
    d_feat, depth, rho, seeds = task
    rows: list[dict[str, Any]] = []
    # Verify planar exact 1+2M(M-1) oracle on first 20 seeds of d=2!
    for s in seeds:
        inst_seed = 280000 + d_feat * 10000 + depth * 1000 + int(round(rho * 100)) * 7 + s * 29
        dag, theta_star = generate_random_minmax_dag(
            k_actions=3,
            depth=depth,
            branch=2,
            d_feat=d_feat,
            transposition_rho=rho,
            feature_corr=0.55,
            seed=inst_seed,
        )
        true_regs = dag.eval_root_regrets(theta_star)
        true_leaf_means = dag.phi @ theta_star
        # Paired observation tapes
        tape_rng = np.random.default_rng(inst_seed * 1013 + 99)
        tapes = true_leaf_means[:, None] + OBS_STD * tape_rng.standard_normal((dag.m, CAP + 2))

        # Audit planar oracle parity once per instance on d=2 (at initial prior ellipsoid)
        planar_max_diff = 0.0
        planar_n_cands = 0
        if d_feat == 2 and s < 25:
            m0 = np.zeros(2, dtype=np.float64)
            l0 = np.eye(2, dtype=np.float64) * 0.5
            ex_regs, n_c = solve_exact_planar_minmax_ellipsoid(
                dag, m0, l0, beta=1.5, denom_limit=10**4, verify_independently=True
            )
            planar_n_cands = int(n_c)
            for a in range(dag.k_actions):
                r_op = certify_minmax_action(dag, a, m0, l0, beta=1.5, epsilon=EPS, mode="exact_opposing")
                planar_max_diff = max(planar_max_diff, abs(r_op.regret_bound - float(ex_regs[a])))

        # Check whether exact_opposing is tractable for this DAG (always true for depth<=4, branch=2!)
        can_exact = True
        try:
            dag.winning_and_blocking_families(max_sets=256)
        except OverflowError:
            can_exact = False

        for pol in POLICIES:
            t_start = time.perf_counter()
            post = GrowingLinearPosterior(
                d=d_feat,
                obs_std=OBS_STD,
                prior_lambda=1.0,
                theta_norm_bound=1.0,
                delta=DELTA,
                ellipsoid_mode="abbasi_yadkori",
            )
            arm_cnt = np.zeros(dag.m, dtype=np.int64)
            rec_ex: dict[str, Any] | None = None if can_exact else {}
            rec_rx: dict[str, Any] | None = None
            rec_mg: dict[str, Any] | None = None
            cert_s_ex = 0.0
            cert_s_rx = 0.0
            cert_s_mg = 0.0
            acq_s = 0.0
            n_cancel_seen = 0
            n_solved_seen = 0
            max_supp_seen = 0

            def _pack(smode: str, steps: int, ok: bool, act: int, ct: float, reg_b: float) -> dict[str, Any]:
                tr = float(true_regs[act])
                return {
                    "d_feat": int(d_feat),
                    "depth": int(depth),
                    "transposition_rho": float(rho),
                    "n_nodes": int(dag.n_nodes),
                    "n_leaves": int(dag.m),
                    "seed": int(s),
                    "policy": pol,
                    "stopping_mode": smode,
                    "n_evaluations": int(steps) if ok else int(CAP),
                    "certified": bool(ok),
                    "recommended_root": int(act),
                    "cert_regret_bound": round(float(reg_b), 6) if math.isfinite(reg_b) else None,
                    "true_root_regret": round(tr, 6),
                    "false_certificate": bool(ok and tr > EPS + 1e-12),
                    "n_pairs_cancelled": int(n_cancel_seen),
                    "n_pairs_solved": int(n_solved_seen),
                    "cancel_frac": round(
                        n_cancel_seen / float(max(1, n_cancel_seen + n_solved_seen)), 4
                    ),
                    "max_opposing_support": int(max_supp_seen),
                    "planar_oracle_max_diff": round(planar_max_diff, 7),
                    "planar_oracle_n_cands": int(planar_n_cands),
                    "acq_time_s": round(acq_s, 5),
                    "cert_time_s": round(ct, 5),
                    "total_runtime_s": round(time.perf_counter() - t_start, 5),
                }

            cached_g: np.ndarray | None = None
            for step in range(1, CAP + 1):
                t_done = step - 1
                if t_done > 0 and (
                    (t_done <= 20 and t_done % 2 == 0)
                    or (20 < t_done <= 120 and t_done % 5 == 0)
                    or (120 < t_done <= 400 and t_done % 15 == 0)
                    or (t_done > 400 and t_done % 40 == 0)
                ):
                    beta_t = float(post.beta())
                    l_mat = post.l_t.T  # Note: post.l_t is L^T, so L = post.l_t.T satisfies L L^T = V_inv!
                    if can_exact and rec_ex is None:
                        tc0 = time.perf_counter()
                        ok_e, act_e, reg_e, res_e = check_minmax_stopping(
                            dag, post.theta_hat, l_mat, beta_t, EPS, mode="exact_opposing"
                        )
                        cert_s_ex += time.perf_counter() - tc0
                        n_cancel_seen = max(n_cancel_seen, res_e.n_pairs_cancelled)
                        n_solved_seen = max(n_solved_seen, res_e.n_pairs_solved)
                        max_supp_seen = max(max_supp_seen, res_e.max_total_support)
                        cached_g = res_e.active_contrast
                        if ok_e:
                            rec_ex = _pack("exact_opposing", t_done, True, act_e, cert_s_ex, reg_e)

                    if rec_rx is None:
                        tc0 = time.perf_counter()
                        ok_r, act_r, reg_r, _ = check_minmax_stopping(
                            dag, post.theta_hat, l_mat, beta_t, EPS, mode="tractable_relaxation"
                        )
                        cert_s_rx += time.perf_counter() - tc0
                        if ok_r:
                            rec_rx = _pack("tractable_relaxation", t_done, True, act_r, cert_s_rx, reg_r)

                    if rec_mg is None:
                        tc0 = time.perf_counter()
                        ok_m, act_m, reg_m, _ = check_minmax_stopping(
                            dag, post.theta_hat, l_mat, beta_t, EPS, mode="marginal_interval"
                        )
                        cert_s_mg += time.perf_counter() - tc0
                        if ok_m:
                            rec_mg = _pack("marginal_interval", t_done, True, act_m, cert_s_mg, reg_m)

                    if rec_ex is not None and rec_rx is not None and rec_mg is not None:
                        break

                ta0 = time.perf_counter()
                l_mat = post.l_t.T
                if pol == "opposing_mixture_cd" and cached_g is not None and (t_done % 5 != 0):
                    # Fast O(M d) CD update reusing cached active opposing contrast between checks
                    g_use = cached_g
                    if float(np.linalg.norm(g_use)) <= 1e-12:
                        stds_t = np.linalg.norm(dag.phi @ l_mat, axis=1)
                        arm = int(np.argmax(stds_t))
                    else:
                        vg = post.v_inv @ g_use
                        proj = dag.phi @ vg
                        denom = (OBS_STD ** 2) + np.maximum(1e-18, np.sum((dag.phi @ post.v_inv) * dag.phi, axis=1))
                        arm = int(np.argmax((proj * proj) / denom))
                else:
                    arm = select_minmax_arm(
                        dag,
                        post.theta_hat,
                        post.v_inv,
                        l_mat,
                        beta=float(post.beta()),
                        epsilon=EPS,
                        obs_std=OBS_STD,
                        policy=pol,
                        cert_mode="exact_opposing" if can_exact else "tractable_relaxation",
                    )
                acq_s += time.perf_counter() - ta0
                ci = int(arm_cnt[arm])
                y = float(tapes[arm, ci])
                arm_cnt[arm] = ci + 1
                post.update(dag.phi[arm], y)

            # Finalize any uncertified modes at CAP
            vals_end = dag.eval_values_from_leaf_payoffs(dag.phi @ post.theta_hat)
            emp_a = max(range(dag.k_actions), key=lambda a: float(vals_end[dag.children[0][a]]))
            beta_end = float(post.beta())
            l_end = post.l_t.T
            if can_exact:
                if rec_ex is None:
                    tc0 = time.perf_counter()
                    ok_e, act_e, reg_e, _ = check_minmax_stopping(
                        dag, post.theta_hat, l_end, beta_end, EPS, mode="exact_opposing"
                    )
                    cert_s_ex += time.perf_counter() - tc0
                    rec_ex = _pack("exact_opposing", CAP, ok_e, act_e if ok_e else emp_a, cert_s_ex, reg_e)
                rows.append(rec_ex)
            if rec_rx is None:
                tc0 = time.perf_counter()
                ok_r, act_r, reg_r, _ = check_minmax_stopping(
                    dag, post.theta_hat, l_end, beta_end, EPS, mode="tractable_relaxation"
                )
                cert_s_rx += time.perf_counter() - tc0
                rec_rx = _pack("tractable_relaxation", CAP, ok_r, act_r if ok_r else emp_a, cert_s_rx, reg_r)
            rows.append(rec_rx)
            if rec_mg is None:
                tc0 = time.perf_counter()
                ok_m, act_m, reg_m, _ = check_minmax_stopping(
                    dag, post.theta_hat, l_end, beta_end, EPS, mode="marginal_interval"
                )
                cert_s_mg += time.perf_counter() - tc0
                rec_mg = _pack("marginal_interval", CAP, ok_m, act_m if ok_m else emp_a, cert_s_mg, reg_m)
            rows.append(rec_mg)
    return rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 4000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _b_ratio(num: np.ndarray, den: np.ndarray, rng: np.random.Generator, n_boot: int = 4000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(num), size=(n_boot, len(num)))
    return _boot_ratio_ci(num, den, idx)


def _summarize_v28(df: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(202628)
    out: dict[str, Any] = {
        "planar_oracle_audit": {
            "max_abs_diff_vs_exact_surd_oracle": float(df["planar_oracle_max_diff"].max()),
            "n_instances_audited": int(df[(df["d_feat"] == 2) & (df["planar_oracle_n_cands"] > 0)]["seed"].nunique()),
        },
        "cells": {},
        "paired_exact_vs_marginal_same_traj": {},
        "paired_acq_under_exact_stopping": {},
    }
    for (dfeat, dep, rho, pol, smode), gdf in df.groupby(
        ["d_feat", "depth", "transposition_rho", "policy", "stopping_mode"]
    ):
        key = f"d{dfeat}__D{dep}__rho{rho:.1f}__{pol}__{smode}"
        ev = gdf["n_evaluations"].to_numpy(dtype=np.float64)
        cert = gdf["certified"].to_numpy(dtype=bool)
        fc = gdf["false_certificate"].to_numpy(dtype=bool)
        mm, mlo, mhi = _b_mean(ev, rng, n_boot=4000)
        n_fc = int(np.sum(fc))
        cp_lo, cp_hi = cp_two_sided_95(n_fc, len(gdf))
        out["cells"][key] = {
            "n_total": len(gdf),
            "cert_rate": round(float(np.mean(cert)), 5),
            "mean_evals": round(mm, 2),
            "mean_evals_ci95": [round(mlo, 2), round(mhi, 2)],
            "median_evals": round(float(np.median(ev)), 2),
            "n_false_certs": n_fc,
            "false_cert_cp95": [round(cp_lo, 5), round(cp_hi, 5)],
            "mean_cancel_frac": round(float(gdf["cancel_frac"].mean()), 4),
            "max_opposing_support": int(gdf["max_opposing_support"].max()),
            "mean_cert_ms": round(1000.0 * float(gdf["cert_time_s"].mean()), 2),
            "mean_runtime_s": round(float(gdf["total_runtime_s"].mean()), 4),
        }

    # Identical-trajectory stopping comparison: exact_opposing vs marginal_interval under opposing_mixture_cd
    for (dfeat, dep, rho), cdf in df[df["policy"] == "opposing_mixture_cd"].groupby(
        ["d_feat", "depth", "transposition_rho"]
    ):
        g_ex = cdf[cdf["stopping_mode"] == "exact_opposing"].sort_values("seed")
        g_rx = cdf[cdf["stopping_mode"] == "tractable_relaxation"].sort_values("seed")
        g_mg = cdf[cdf["stopping_mode"] == "marginal_interval"].sort_values("seed")
        if len(g_ex) == len(g_mg) and len(g_ex) > 0:
            r_em, lo_em, hi_em = _b_ratio(
                g_ex["n_evaluations"].to_numpy(dtype=np.float64),
                g_mg["n_evaluations"].to_numpy(dtype=np.float64),
                rng,
                n_boot=4000,
            )
            r_rm, lo_rm, hi_rm = _b_ratio(
                g_rx["n_evaluations"].to_numpy(dtype=np.float64),
                g_mg["n_evaluations"].to_numpy(dtype=np.float64),
                rng,
                n_boot=4000,
            )
            r_re, lo_re, hi_re = _b_ratio(
                g_rx["n_evaluations"].to_numpy(dtype=np.float64),
                g_ex["n_evaluations"].to_numpy(dtype=np.float64),
                rng,
                n_boot=4000,
            )
            out["paired_exact_vs_marginal_same_traj"][f"d{dfeat}__D{dep}__rho{rho:.1f}"] = {
                "ratio_exact_over_marginal": round(r_em, 4),
                "exact_over_marginal_ci95": [round(lo_em, 4), round(hi_em, 4)],
                "ratio_relax_over_marginal": round(r_rm, 4),
                "relax_over_marginal_ci95": [round(lo_rm, 4), round(hi_rm, 4)],
                "ratio_relax_over_exact": round(r_re, 4),
                "relax_over_exact_ci95": [round(lo_re, 4), round(hi_re, 4)],
            }

    # Acquisition comparison under identical exact_opposing stopping
    for (dfeat, dep, rho), cdf in df[df["stopping_mode"] == "exact_opposing"].groupby(
        ["d_feat", "depth", "transposition_rho"]
    ):
        g_cd = cdf[cdf["policy"] == "opposing_mixture_cd"].sort_values("seed")
        for pol in ("marginal_minmax_lucb", "best_leaf"):
            g_p = cdf[cdf["policy"] == pol].sort_values("seed")
            if len(g_cd) == len(g_p) and len(g_cd) > 0:
                rm, lo, hi = _b_ratio(
                    g_cd["n_evaluations"].to_numpy(dtype=np.float64),
                    g_p["n_evaluations"].to_numpy(dtype=np.float64),
                    rng,
                    n_boot=4000,
                )
                out["paired_acq_under_exact_stopping"][f"d{dfeat}__D{dep}__rho{rho:.1f}__cd_over_{pol}"] = {
                    "ratio": round(rm, 4),
                    "ci95": [round(lo, 4), round(hi, 4)],
                }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v28: Adversarial MIN--MAX Root Certification")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(48, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks: list[tuple] = []
    if args.smoke:
        tasks.append((2, 3, 0.8, [0, 1, 2]))
        tasks.append((6, 3, 0.4, [0, 1, 2]))
    else:
        for d_feat in (2, 6):
            for depth in (2, 3, 4):
                for rho in (0.0, 0.4, 0.8):
                    for start in range(0, 120, 20):
                        tasks.append((d_feat, depth, rho, list(range(start, start + 20))))

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_worker_v28, t) for t in tasks]
        for idx, fut in enumerate(as_completed(futs), 1):
            all_rows.extend(fut.result())
            if idx % 20 == 0 or idx == len(futs):
                print(f"[v28] {idx}/{len(futs)} chunks done ({len(all_rows)} rows, {time.perf_counter()-t0:.1f}s)", flush=True)

    df = pd.DataFrame(all_rows)
    csv_path = args.out_dir / "v28_minmax_certification_runs.csv"
    pq_path = args.out_dir / "v28_minmax_certification_runs.parquet"
    sum_path = args.out_dir / "summary.json"
    df.to_csv(csv_path, index=False)
    df.to_parquet(pq_path, index=False)

    summary = _summarize_v28(df)
    summary["total_rows"] = int(len(df))
    summary["wall_time_s"] = round(time.perf_counter() - t0, 2)
    summary["git_commit"] = git_commit_hash(ROOT)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    write_manifest(
        args.out_dir,
        experiment_name="v28_minmax_certification",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v28_minmax_certification.py", "policies": list(POLICIES), "stop_modes": list(STOP_MODES)},
    )
    print(f"[v28] COMPLETE in {time.perf_counter()-t0:.1f}s -> {args.out_dir}", flush=True)


if __name__ == "__main__":
    main()
