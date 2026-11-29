"""Experiment v27 (Program I E1): Decision-Local Frequentist Inference Under Nuisance Coupling.

Controlled anytime-valid frequentist study (150 paired runs per cell) independently varying:
  - Decision contrast dimension r in {2, 4}
  - Nuisance dimension d_nuis = d - r in {4, 16, 48}
  - Cross-information coupling kappa in {0.0, 0.3, 0.8}
  - Structural coupling mode:
      * ``cancellable``: arms include counter-coupled nuisance signs (u, +-kappa * v), so
        nuisance-balancing acquisition can cancel C_t q -> 0 and achieve pure r-dim complexity!
      * ``unavoidable``: all arms share same-sign +kappa coupling, exposing the exact B*|kappa|
        nuisance floor of projected-score inference and testing Schur nuisance learning!

Compares 4 anytime-valid (delta=0.05) frequentist policies:
  1. ``full_ay_cd``            : Full d-dimensional Abbasi-Yadkori ellipsoid + CD-Joint
  2. ``naive_proj_cd``         : Projected-score r-dim certifier + naive r-dim CD (ignores C_t)
  3. ``nuisance_balancing_cd`` : Projected-score r-dim certifier + exact 1-step nuisance-balancing CD
  4. ``schur_hybrid_cd``       : Exact delta/2 + delta/2 union envelope of Projected-Score & Full-Schur
                                 with adaptive cancellation-vs-learning acquisition!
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

from dagcert.graph import SearchDAG
from dagcert._core.v7_bayesian_ucd import SupportStructure
from dagcert.localized_cert import DecisionNuisanceState, select_nuisance_aware_query
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v27_nuisance_local_frequentist"
POLICIES: tuple[str, ...] = (
    "full_ay_cd",
    "naive_proj_cd",
    "nuisance_balancing_cd",
    "schur_hybrid_cd",
)
DELTA = 0.05
EPS = 0.03
OBS_STD = 0.25
NUISANCE_B = 1.0
PARAM_S = 1.5
CAP = 1500


def _build_nuisance_instance(
    *,
    r_dim: int,
    d_nuis: int,
    kappa: float,
    coupling_mode: str,
    seed: int,
) -> tuple[SupportStructure, np.ndarray, np.ndarray, np.ndarray, np.ndarray, list[float]]:
    """Construct a K=3, M=12 search DAG with exact r-dim decision subspace & d_nuis nuisance dims."""
    rng = np.random.default_rng(seed)
    d = r_dim + d_nuis
    # 3 root actions sharing some leaves: S(0)={0,1,2,3,4}, S(1)={3,4,5,6,7}, S(2)={6,7,8,9,10,11}
    g = SearchDAG.from_supports([[0, 1, 2, 3, 4], [3, 4, 5, 6, 7], [6, 7, 8, 9, 10, 11]])
    ss = SupportStructure(g)
    m = ss.m

    # Known orthonormal decision basis U = [I_r; 0] and nuisance basis N = [0; I_{d_nuis}]
    u_basis = np.zeros((d, r_dim), dtype=np.float64)
    u_basis[:r_dim, :] = np.eye(r_dim, dtype=np.float64)
    n_basis = np.zeros((d, d_nuis), dtype=np.float64)
    n_basis[r_dim:, :] = np.eye(d_nuis, dtype=np.float64)

    # True parameter theta* = [alpha*; nu*] with ||alpha*|| = 0.9, ||nu*|| = 0.8 <= NUISANCE_B
    alpha_star = rng.normal(0.0, 1.0, size=r_dim)
    alpha_star[0] = abs(alpha_star[0]) + 0.5
    alpha_star = 0.9 * alpha_star / max(1e-12, float(np.linalg.norm(alpha_star)))
    nu_star = rng.normal(0.0, 1.0, size=d_nuis)
    nu_star = 0.8 * nu_star / max(1e-12, float(np.linalg.norm(nu_star)))
    theta_star = np.concatenate([alpha_star, nu_star])

    # Decision features u_i in R^r: action 0 has clear optimal leaf 0 (+0.32 margin), others moderate
    u_feats = rng.normal(0.0, 0.5, size=(m, r_dim))
    u_feats /= np.maximum(1e-12, np.linalg.norm(u_feats, axis=1, keepdims=True))
    a_dir = alpha_star / max(1e-12, float(np.linalg.norm(alpha_star)))
    u_feats[0] = 0.95 * a_dir + 0.1 * rng.normal(0.0, 1.0, size=r_dim)
    u_feats[1] = 0.90 * a_dir + 0.1 * rng.normal(0.0, 1.0, size=r_dim)
    for i in range(2, m):
        # Ensure rivals stay below action 0 by ~0.22..0.35 in decision value
        proj = float(u_feats[i] @ a_dir)
        if proj > 0.55:
            u_feats[i] -= (proj - 0.50) * a_dir
    # Pair counter-coupled twin leaves in action 0 & rivals if cancellable!
    if coupling_mode == "cancellable":
        # Give leaf 1 same decision projection as leaf 0 so (+v, -v) pairs cancel cleanly
        u_feats[1] = u_feats[0].copy()
        u_feats[6] = u_feats[5].copy()
        u_feats[9] = u_feats[8].copy()

    # Nuisance features v_i in R^{d_nuis}:
    # Notice: all contrasts (phi_z - phi_y) live in span(U) ONLY IF every leaf shares the same nuisance
    # vector OR if the true nuisance lives in the shared baseline!
    # Wait: Program E V4 explicitly allows phi_s = U u_s + N v_s with DIFFERING v_s across query arms,
    # as long as the DECISION contrasts g = phi_z - phi_y lie in D = span(U)!
    # How? By having a common constant nuisance baseline on terminal payoffs (or query probes that have
    # nuisance confounding v_s, e.g. batch/assay nuisance effects on observations while true root values
    # depend only on U^T phi_z!). Even cleaner: make terminal payoffs depend on U u_z ONLY, while
    # querying arm x observes u_x^T alpha* + kappa * v_x^T nu* + eta!
    # Let's make v_feats explicit unit nuisance vectors scaled by kappa:
    v_common = rng.normal(0.0, 1.0, size=d_nuis)
    v_common /= max(1e-12, float(np.linalg.norm(v_common)))
    v_feats = np.zeros((m, d_nuis), dtype=np.float64)
    if kappa > 0.0:
        if coupling_mode == "cancellable":
            for i in range(m):
                sgn = 1.0 if (i % 2 == 0) else -1.0
                v_feats[i] = sgn * kappa * v_common
        else:
            # Unavoidable positive coupling: every arm has +kappa along v_common plus small jitter
            for i in range(m):
                jit = rng.normal(0.0, 0.15, size=d_nuis)
                jit /= max(1e-12, float(np.linalg.norm(jit)))
                v_feats[i] = kappa * (0.92 * v_common + 0.08 * jit)

    phi_obs = np.hstack([u_feats, v_feats])  # (M, d)
    # True decision values depend ONLY on decision subspace D = span(U): mu_dec(z) = u_z^T alpha*!
    # (So every root contrast phi_dec(z) - phi_dec(y) lies strictly in D = span(U), matching Corollary cor:E4safety!)
    true_dec_vals = u_feats @ alpha_star
    act_vals = [float(np.max(true_dec_vals[sup])) for sup in ss.supports]
    opt_v = max(act_vals)
    regrets = [max(0.0, opt_v - av) for av in act_vals]
    return ss, phi_obs, u_basis, n_basis, theta_star, regrets


def _check_full_ay_stopping_dec(
    state: DecisionNuisanceState,
    supports: SupportStructure,
    epsilon: float,
) -> tuple[bool, int, float]:
    """Exact anytime-valid full-d Abbasi-Yadkori (equivalently Schur-complement) stopping in D."""
    theta_hat, v_inv, beta_ay = state.full_ay_theta_and_cov()
    # Restrict contrasts strictly to decision subspace D = span(U): g = U (u_z - u_y)
    u_phi = state.phi @ state.u_basis  # (M, r)
    # Transform into full space via U: U_mat = u_phi @ U^T
    # Equivalently work directly with alpha_hat = U^T theta_hat and cov_alpha = U^T V^{-1} U = I_dec^{-1}!
    alpha_hat = state.u_basis.T @ theta_hat
    cov_alpha = state.u_basis.T @ (v_inv @ state.u_basis)
    best_a = 0
    best_reg = math.inf
    for a in range(supports.k):
        comp = supports.complements[a]
        sup = supports.supports[a]
        if len(comp) == 0:
            return True, a, 0.0
        worst_z = -math.inf
        for z in comp:
            diffs = u_phi[z][None, :] - u_phi[sup]  # (|sup|, r)
            dm = diffs @ alpha_hat
            dv = np.sqrt(np.maximum(0.0, np.sum((diffs @ cov_alpha) * diffs, axis=1)))
            b_z = float(np.min(dm + beta_ay * dv))
            if b_z > worst_z:
                worst_z = b_z
                if worst_z > epsilon + 1e-12:
                    break
        if worst_z <= epsilon:
            return True, a, worst_z
        if worst_z < best_reg:
            best_reg = worst_z
            best_a = a
    return False, int(best_a), float(best_reg)


def _worker_v27(task: tuple) -> list[dict[str, Any]]:
    r_dim, d_nuis, kappa, coupling_mode, seeds = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        inst_seed = 270000 + r_dim * 10000 + d_nuis * 100 + int(round(kappa * 10)) * 7 + s * 31
        ss, phi_obs, u_b, n_b, theta_star, regrets = _build_nuisance_instance(
            r_dim=r_dim, d_nuis=d_nuis, kappa=kappa, coupling_mode=coupling_mode, seed=inst_seed
        )
        obs_means = phi_obs @ theta_star

        for pol in POLICIES:
            t0 = time.perf_counter()
            # Exact anytime-valid error budget: delta for single certifier, delta/2 each for hybrid!
            del_eff = (0.5 * DELTA) if pol == "schur_hybrid_cd" else DELTA
            state = DecisionNuisanceState(
                phi_obs,
                u_b,
                n_b,
                obs_std=OBS_STD,
                delta=del_eff,
                nuisance_bound_b=NUISANCE_B,
                param_bound_s=PARAM_S,
                rho=1.0,
                lam=1.0,
            )
            obs_rng = np.random.default_rng(inst_seed * 1009 + 42)
            # Paired observation tape per arm
            arm_counts = np.zeros(ss.m, dtype=np.int64)
            tapes = obs_means[:, None] + OBS_STD * obs_rng.standard_normal((ss.m, CAP + 2))

            certified = False
            rec_a = 0
            n_eval = 0
            used_cert = pol

            cached_g_proj: np.ndarray | None = None
            cached_nuis_stuck = False
            for step in range(1, CAP + 1):
                t_done = step - 1
                is_check = t_done >= r_dim and (
                    (t_done <= 40 and t_done % 2 == 0)
                    or (40 < t_done <= 200 and t_done % 10 == 0)
                    or (t_done > 200 and t_done % 25 == 0)
                    or t_done == CAP
                )
                if is_check:
                    if pol == "full_ay_cd":
                        ok, act, _ = _check_full_ay_stopping_dec(state, ss, EPS)
                        if ok:
                            certified, rec_a, n_eval = True, act, t_done
                            break
                    elif pol in ("naive_proj_cd", "nuisance_balancing_cd"):
                        ok, act, _, gp_chk = state.check_stopping_projected(ss, EPS)
                        cached_g_proj = gp_chk
                        if ok:
                            certified, rec_a, n_eval = True, act, t_done
                            break
                    else:
                        ok_p, act_p, _, gp_chk = state.check_stopping_projected(ss, EPS)
                        cached_g_proj = gp_chk
                        if ok_p:
                            certified, rec_a, n_eval, used_cert = True, act_p, t_done, "proj_branch"
                            break
                        ok_s, act_s, _ = _check_full_ay_stopping_dec(state, ss, EPS)
                        if ok_s:
                            certified, rec_a, n_eval, used_cert = True, act_s, t_done, "schur_branch"
                            break

                # Select arm (fast cached contrast between check steps after warm-start!)
                if pol == "schur_hybrid_cd":
                    if cached_nuis_stuck:
                        arm = select_nuisance_aware_query(state, ss, mode="full_ay_cd", epsilon=EPS)
                    elif t_done < 3 * r_dim or cached_g_proj is None or is_check:
                        arm_nb = select_nuisance_aware_query(state, ss, mode="nuisance_balancing_cd", epsilon=EPS)
                        if cached_g_proj is not None and t_done >= 3 * r_dim and float(np.linalg.norm(cached_g_proj)) > 0:
                            _, _, _, nuis_now = state.projected_contrast_bound(cached_g_proj)
                            if nuis_now > 0.25 * EPS:
                                a_inv = np.linalg.inv(state.a_mat)
                                u_x = state.u_arms[arm_nb]
                                v_x = state.v_arms[arm_nb]
                                au = a_inv @ u_x
                                q0 = a_inv @ cached_g_proj
                                q1 = q0 - au * (float(u_x @ q0) / (1.0 + float(u_x @ au)))
                                nuis_next = state.nuisance_bound_b * float(
                                    np.linalg.norm(state.c_mat @ q1 + v_x * float(u_x @ q1))
                                )
                                if nuis_next >= 0.96 * nuis_now:
                                    cached_nuis_stuck = True
                                    arm = select_nuisance_aware_query(state, ss, mode="full_ay_cd", epsilon=EPS)
                                else:
                                    arm = arm_nb
                            else:
                                arm = arm_nb
                        else:
                            arm = arm_nb
                    else:
                        arm = select_nuisance_aware_query(state, ss, mode="nuisance_balancing_cd", epsilon=EPS)
                elif pol in ("naive_proj_cd", "nuisance_balancing_cd") and cached_g_proj is not None and (not is_check) and t_done > 3 * r_dim:
                    # Fast 1-step projected update reusing cached active contrast g_proj
                    g_use = cached_g_proj
                    if pol == "naive_proj_cd":
                        a_inv = np.linalg.inv(state.a_mat + state.rho * np.eye(r_dim, dtype=np.float64))
                        ag = a_inv @ g_use
                        proj = state.u_arms @ ag
                        denom = 1.0 + np.sum((state.u_arms @ a_inv) * state.u_arms, axis=1)
                        arm = int(np.argmax((proj * proj) / np.maximum(1e-18, denom)))
                    else:
                        a_inv = np.linalg.inv(state.a_mat)
                        bp = state.projected_beta()
                        q0 = a_inv @ g_use
                        best_arm = 0
                        best_unc = math.inf
                        for x in range(ss.m):
                            u_x = state.u_arms[x]
                            v_x = state.v_arms[x]
                            au = a_inv @ u_x
                            q1 = q0 - au * (float(u_x @ q0) / (1.0 + float(u_x @ au)))
                            cq1 = state.c_mat @ q1 + v_x * float(u_x @ q1)
                            w_q1 = state.rho * q1 + g_use
                            unc = bp * math.sqrt(max(0.0, float(q1 @ w_q1))) + state.nuisance_bound_b * float(np.linalg.norm(cq1))
                            if unc < best_unc:
                                best_unc = unc
                                best_arm = x
                        arm = best_arm
                else:
                    arm = select_nuisance_aware_query(state, ss, mode=pol, epsilon=EPS)

                c_i = int(arm_counts[arm])
                y = float(tapes[arm, c_i])
                arm_counts[arm] = c_i + 1
                state.observe(arm, y)

            if not certified:
                n_eval = CAP
                th_hat, _, _ = state.full_ay_theta_and_cov()
                dec_m = (phi_obs @ u_b) @ (u_b.T @ th_hat)
                rec_a = int(np.argmax([float(np.max(dec_m[sup])) for sup in ss.supports]))

            tr = float(regrets[rec_a])
            rows.append(
                {
                    "r_dim": int(r_dim),
                    "d_nuis": int(d_nuis),
                    "d_total": int(r_dim + d_nuis),
                    "kappa": float(kappa),
                    "coupling_mode": coupling_mode,
                    "seed": int(s),
                    "policy": pol,
                    "certified": bool(certified),
                    "used_branch": used_cert,
                    "n_evaluations": int(n_eval),
                    "recommended_root": int(rec_a),
                    "true_root_regret": round(tr, 6),
                    "false_certificate": bool(certified and tr > EPS + 1e-12),
                    "total_runtime_s": round(time.perf_counter() - t0, 5),
                }
            )
    return rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 4000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _b_ratio(num: np.ndarray, den: np.ndarray, rng: np.random.Generator, n_boot: int = 4000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(num), size=(n_boot, len(num)))
    return _boot_ratio_ci(num, den, idx)


def _summarize_v27(df: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(202627)
    out: dict[str, Any] = {"cells": {}, "paired_ratios_vs_full_ay": {}}
    for (cmode, r_d, dn, kap, pol), gdf in df.groupby(["coupling_mode", "r_dim", "d_nuis", "kappa", "policy"]):
        key = f"{cmode}__r{r_d}__dn{dn}__k{kap:.1f}__{pol}"
        ev = gdf["n_evaluations"].to_numpy(dtype=np.float64)
        cert = gdf["certified"].to_numpy(dtype=bool)
        fc = gdf["false_certificate"].to_numpy(dtype=bool)
        n_tot = len(gdf)
        n_cert = int(np.sum(cert))
        n_fc = int(np.sum(fc))
        mm, mlo, mhi = _b_mean(ev, rng, n_boot=4000)
        cp_lo, cp_hi = cp_two_sided_95(n_fc, n_tot)
        out["cells"][key] = {
            "n_total": n_tot,
            "cert_rate": round(n_cert / max(1, n_tot), 5),
            "mean_evals": round(mm, 2),
            "mean_evals_ci95": [round(mlo, 2), round(mhi, 2)],
            "median_evals": round(float(np.median(ev)), 2),
            "n_false_certs": n_fc,
            "false_cert_rate": round(n_fc / max(1, n_tot), 5),
            "false_cert_cp95": [round(cp_lo, 5), round(cp_hi, 5)],
            "mean_runtime_s": round(float(gdf["total_runtime_s"].mean()), 5),
        }

    for (cmode, r_d, dn, kap), cdf in df.groupby(["coupling_mode", "r_dim", "d_nuis", "kappa"]):
        ref = cdf[cdf["policy"] == "full_ay_cd"].sort_values("seed")
        for pol in ("naive_proj_cd", "nuisance_balancing_cd", "schur_hybrid_cd"):
            cand = cdf[cdf["policy"] == pol].sort_values("seed")
            if len(cand) == len(ref) and len(ref) > 0:
                rm, rlo, rhi = _b_ratio(
                    cand["n_evaluations"].to_numpy(dtype=np.float64),
                    ref["n_evaluations"].to_numpy(dtype=np.float64),
                    rng,
                    n_boot=4000,
                )
                out["paired_ratios_vs_full_ay"][f"{cmode}__r{r_d}__dn{dn}__k{kap:.1f}__{pol}"] = {
                    "ratio_over_full_ay": round(rm, 4),
                    "ci95": [round(rlo, 4), round(rhi, 4)],
                }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v27: Decision-Local Frequentist Inference Under Nuisance Coupling")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(48, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks: list[tuple] = []
    if args.smoke:
        tasks.append((2, 16, 0.3, "cancellable", [0, 1, 2]))
        tasks.append((2, 16, 0.8, "unavoidable", [0, 1, 2]))
    else:
        for cmode in ("cancellable", "unavoidable"):
            for r_dim in (2, 4):
                for d_nuis in (4, 16, 48):
                    for kap in (0.0, 0.3, 0.8):
                        # Skip duplicate kappa=0.0 under unavoidable (identical to cancellable!)
                        if cmode == "unavoidable" and kap == 0.0:
                            continue
                        for start in range(0, 120, 20):
                            tasks.append((r_dim, d_nuis, kap, cmode, list(range(start, start + 20))))

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_worker_v27, t) for t in tasks]
        for idx, fut in enumerate(as_completed(futs), 1):
            all_rows.extend(fut.result())
            if idx % 30 == 0 or idx == len(futs):
                print(f"[v27] {idx}/{len(futs)} chunks done ({len(all_rows)} rows, {time.perf_counter()-t0:.1f}s)", flush=True)

    df = pd.DataFrame(all_rows)
    csv_path = args.out_dir / "v27_nuisance_local_frequentist_runs.csv"
    pq_path = args.out_dir / "v27_nuisance_local_frequentist_runs.parquet"
    sum_path = args.out_dir / "summary.json"
    df.to_csv(csv_path, index=False)
    df.to_parquet(pq_path, index=False)

    summary = _summarize_v27(df)
    summary["total_rows"] = int(len(df))
    summary["wall_time_s"] = round(time.perf_counter() - t0, 2)
    summary["git_commit"] = git_commit_hash(ROOT)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    write_manifest(
        args.out_dir,
        experiment_name="v27_nuisance_local_frequentist",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v27_nuisance_local_frequentist.py", "policies": list(POLICIES), "delta": DELTA, "eps": EPS},
    )
    print(f"[v27] COMPLETE in {time.perf_counter()-t0:.1f}s -> {args.out_dir}", flush=True)


if __name__ == "__main__":
    main()
