"""Experiment v29 (Program F V4/V5): Bounded-Feature Unbounded Acquisition Separation,
Actual Production Safeguard Discrepancy & Terminal-Only Quadratic Obstruction.

Implements Program F V4/V5's exact bounded-feature family (all ||phi_x||_2 <= 1):
  - Action A support: S(A) = {e_1, -e_1}  (retained leaves 0 and 1; midpoint mixture is 0)
  - Action B support: S(B) = {a * e_0}    (challenger leaf 2 with a = 1 / R)
  - Optional proxy:   x_proxy = e_0       (nonterminal measurement arm 3 in R^2; unit norm)
  - Tolerance:        eps = a / 2 = 1 / (2 R)
  - Forced exploration period q (with effective separation parameter H = min(R, q))

Under the EXACT SAME anytime-valid ellipsoidal stopping rule:
  - **Part A (Proxy-Enabled Program F V4 Theorem Verification at theta* = 0):**
      ``v4_mixture_cd`` vs. ``v4_singleton_forced`` verifies E_0[tau_mix] = O_delta(1) vs.
      E_0[tau_sing] = Theta_delta(H log(e H)) across H = R = q in {4, 8, 16, 32, 64, 128}
      (150 paired replicates per H, 95% bootstrap CIs).
  - **Part B (Actual Production Mean-Margin Safeguard Audit, Program F V5 Prop. f5-safeguard):**
      ``prod_cd_joint`` and ``prod_cd_single_witness`` implement the EXACT production
      ``dagcert/acquisition.py`` & ``dagcert/adaptive_ma.py`` optimistic-root selector and
      mean-margin safeguard ``gap_hat = g_dual^T m_t > eps / 2`` (replacing ``g_dual`` with
      the singleton contrast ``e_{z_t} - e_{y_opt}``). Empirically verifies F V5's positive-
      probability safeguard discrepancy and quantifies its exact sample-complexity impact,
      plus the nonzero-theta* caveat at theta* = (0, c * a) for c in {0.25} and fixed 0.25.
  - **Part C (Terminal-Only Query Dictionary Obstruction, Program F V5 Thm. f5-terminal-lower):**
      ``terminal_only_cd_joint`` removes the nonterminal proxy ``e_0`` (querying ONLY
      ``{e_1, -e_1, a * e_0}``) across H in {4, 8, 16, 32}, empirically verifying the
      information-theoretic lower bound E_0[tau] >= R^2 log(1 / (4 delta (1 - delta))) >=
      (1 - 2 delta)^2 R^2 = Omega(R^2) for every uniformly delta-correct terminal-only policy.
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

from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v29_mixture_separation_safeguard"
H_VALUES: tuple[int, ...] = (4, 8, 16, 32, 64, 128)
TERMINAL_ONLY_H_VALUES: tuple[int, ...] = (4, 8, 16, 32)
DELTA = 0.05
OBS_STD = 1.0
LAM = 1.0


def _exact_v4_s_opt(m1: float, v0: float, v1: float, a_val: float, beta: float) -> float:
    """Exact optimal mixture coordinate s* = 2p* - 1 in [-1, 1] for action A."""
    am1 = abs(m1)
    b_sv1 = beta / math.sqrt(v1)
    if am1 >= b_sv1 - 1e-15:
        return 1.0 if m1 >= 0.0 else -1.0
    denom = math.sqrt(max(1e-30, (beta * beta) / v1 - m1 * m1))
    s_mag = min(1.0, (a_val / math.sqrt(v0)) * (am1 / denom))
    return s_mag if m1 >= 0.0 else -s_mag


def _exact_v4_stopping(
    m0: float, m1: float, v0: float, v1: float, a_val: float, eps: float, beta: float
) -> tuple[bool, int]:
    """Exact ellipsoidal stopping for S(A)={e_1, -e_1}, S(B)={a*e_0} with diagonal V_t = diag(v0, v1)."""
    a2_v0 = (a_val * a_val) / v0
    s_opt = _exact_v4_s_opt(m1, v0, v1, a_val, beta)
    r_a = max(0.0, a_val * m0 - s_opt * m1 + beta * math.sqrt(a2_v0 + (s_opt * s_opt) / v1))
    if r_a <= eps + 1e-15:
        return True, 0
    r_b = max(0.0, abs(m1) - a_val * m0 + beta * math.sqrt(1.0 / v1 + a2_v0))
    if r_b <= eps + 1e-15:
        return True, 1
    return False, 0


def _run_one_v29(
    *,
    h_val: int,
    theta_scale_c: float,
    policy: str,
    seed: int,
    cap: int,
) -> dict[str, Any]:
    """Simulate one replicate on Program F V4/V5 bounded-feature family with diagonal exact updates."""
    a_val = 1.0 / float(h_val)
    eps = 0.5 * a_val
    q_period = int(h_val)
    theta0 = 0.0
    # Negative theta_scale_c encodes fixed signal |theta_scale_c| independent of H (large-signal caveat)
    theta1 = abs(float(theta_scale_c)) if float(theta_scale_c) < 0.0 else float(theta_scale_c) * a_val
    true_regrets = (0.0, abs(theta1))

    # Diagonal sufficient statistics: V_t = diag(v0, v1), sum_xY = (s0, s1)
    # Arm 0: e_1, Arm 1: -e_1, Arm 2: a*e_0, Arm 3 (proxy): e_0
    v0 = float(LAM)
    v1 = float(LAM)
    s0 = 0.0
    s1 = 0.0

    # Paired noise streams by arm index so every policy sees identical observations per arm pull
    arm_rngs = [np.random.default_rng(seed * 10007 + k * 97 + h_val * 13) for k in range(4)]

    # Valid anytime-valid Abbasi-Yadkori radius for ||theta*||_2 <= 0.5
    param_s = 0.5
    n_e0_pulls = 0
    n_e1_pulls = 0
    n_sg_triggers = 0
    certified = False
    rec_a = 0
    t_stop = cap
    two_log_inv_delta = 2.0 * math.log(1.0 / DELTA)
    sqrt_lam_s = math.sqrt(LAM) * param_s
    a2 = a_val * a_val

    for t in range(1, cap + 1):
        t_done = t - 1
        m0 = s0 / v0
        m1 = s1 / v1
        beta = math.sqrt(math.log(v0 / LAM) + math.log(v1 / LAM) + two_log_inv_delta) + sqrt_lam_s

        if t_done > 0:
            ok, act = _exact_v4_stopping(m0, m1, v0, v1, a_val, eps, beta)
            if ok:
                certified = True
                rec_a = act
                t_stop = t_done
                break

        if policy == "v4_mixture_cd":
            # Exact Program F V4 fixed-candidate mixture rule (proxy-enabled, no mean-margin override)
            s_opt = _exact_v4_s_opt(m1, v0, v1, a_val, beta)
            sc_e0 = ((a_val / v0) ** 2) / (1.0 + 1.0 / v0)
            sc_e1 = ((s_opt / v1) ** 2) / (1.0 + 1.0 / v1)
            arm = 3 if sc_e0 >= sc_e1 else 0

        elif policy == "v4_singleton_forced":
            # Exact Program F V4 singleton-witness policy with forced exploration period q = H
            if (t % q_period) == 0:
                arm = 3
            else:
                sc_e0 = ((a_val / v0) ** 2) / (1.0 + 1.0 / v0)
                sc_e1 = ((1.0 / v1) ** 2) / (1.0 + 1.0 / v1)
                arm = 3 if sc_e0 >= sc_e1 else (0 if m1 >= 0.0 else 1)

        elif policy == "prod_cd_joint":
            # Exact production dagcert/acquisition.py & adaptive_ma.py selector (proxy-enabled):
            #   1. Optimistic terminal y_opt among {e_1, -e_1, a*e_0} -> candidate root b_t
            #   2. Compute conic dual contrast g_dual for b_t
            #   3. TRUE production mean-margin safeguard: if gap_hat = g_dual^T m_t > 0.5 * eps,
            #      replace g_dual by singleton contrast e_{z_t} - e_{y_opt}!
            u_a = abs(m1) + beta / math.sqrt(v1)
            u_b = a_val * m0 + beta * a_val / math.sqrt(v0)
            s_y = 1.0 if m1 >= 0.0 else -1.0
            if u_a >= u_b:
                # b_t = A, y_opt = (0 if m1>=0 else 1), z_t = 2 (a*e_0)
                s_opt = _exact_v4_s_opt(m1, v0, v1, a_val, beta)
                gap_hat = a_val * m0 - s_opt * m1
                if gap_hat > 0.5 * eps:
                    n_sg_triggers += 1
                    g0, g1 = a_val, -s_y
                else:
                    g0, g1 = a_val, -s_opt
            else:
                # b_t = B, y_opt = 2 (a*e_0), z_t = (0 if m1>=0 else 1)
                g0, g1 = -a_val, s_y
            sc_0 = ((g1 / v1) ** 2) / (1.0 + 1.0 / v1)
            sc_2 = ((g0 * a_val / v0) ** 2) / (1.0 + a2 / v0)
            sc_3 = ((g0 / v0) ** 2) / (1.0 + 1.0 / v0)
            if sc_3 >= sc_0 and sc_3 >= sc_2:
                arm = 3
            elif sc_0 >= sc_2:
                arm = 0 if m1 >= 0.0 else 1
            else:
                arm = 2

        elif policy == "prod_cd_single_witness":
            # Production CD-Single-Witness with true gap_hat > 0.5 * eps safeguard + forced exploration q = H
            if (t % q_period) == 0:
                arm = 3
            else:
                u_a = abs(m1) + beta / math.sqrt(v1)
                u_b = a_val * m0 + beta * a_val / math.sqrt(v0)
                s_y = 1.0 if m1 >= 0.0 else -1.0
                if u_a >= u_b:
                    gap_hat = a_val * m0 - s_y * m1
                    if gap_hat > 0.5 * eps:
                        n_sg_triggers += 1
                    g0, g1 = a_val, -s_y
                else:
                    g0, g1 = -a_val, s_y
                sc_0 = ((g1 / v1) ** 2) / (1.0 + 1.0 / v1)
                sc_3 = ((g0 / v0) ** 2) / (1.0 + 1.0 / v0)
                arm = 3 if sc_3 >= sc_0 else (0 if s_y > 0.0 else 1)

        elif policy == "terminal_only_cd_joint":
            # Program F V5 Theorem f5-terminal-lower audit: EXACT production CD-Joint restricted to
            # the 3 terminal arms {0: e_1, 1: -e_1, 2: a*e_0} (NO nonterminal proxy e_0!).
            u_a = abs(m1) + beta / math.sqrt(v1)
            u_b = a_val * m0 + beta * a_val / math.sqrt(v0)
            s_y = 1.0 if m1 >= 0.0 else -1.0
            if u_a >= u_b:
                s_opt = _exact_v4_s_opt(m1, v0, v1, a_val, beta)
                gap_hat = a_val * m0 - s_opt * m1
                if gap_hat > 0.5 * eps:
                    n_sg_triggers += 1
                    g0, g1 = a_val, -s_y
                else:
                    g0, g1 = a_val, -s_opt
            else:
                g0, g1 = -a_val, s_y
            sc_0 = ((g1 / v1) ** 2) / (1.0 + 1.0 / v1)
            sc_2 = ((g0 * a_val / v0) ** 2) / (1.0 + a2 / v0)
            if sc_2 >= sc_0:
                arm = 2
            else:
                arm = 0 if m1 >= 0.0 else 1

        else:
            raise ValueError(f"Unknown policy: {policy}")

        # Observe chosen arm
        noise = float(OBS_STD * arm_rngs[arm].standard_normal())
        if arm == 0:
            y = theta1 + noise
            v1 += 1.0
            s1 += y
            n_e1_pulls += 1
        elif arm == 1:
            y = -theta1 + noise
            v1 += 1.0
            s1 -= y
            n_e1_pulls += 1
        elif arm == 2:
            y = a_val * theta0 + noise
            v0 += a2
            s0 += a_val * y
            n_e0_pulls += 1
        else:
            y = theta0 + noise
            v0 += 1.0
            s0 += y
            n_e0_pulls += 1

    tr = float(true_regrets[rec_a])
    return {
        "H": int(h_val),
        "theta_scale_c": float(theta_scale_c),
        "policy": policy,
        "seed": int(seed),
        "tau": int(t_stop),
        "certified": bool(certified),
        "recommended_root": int(rec_a),
        "n_e0_pulls": int(n_e0_pulls),
        "n_e1_pulls": int(n_e1_pulls),
        "n_safeguard_triggers": int(n_sg_triggers),
        "true_root_regret": round(tr, 6),
        "false_certificate": bool(certified and tr > eps + 1e-12),
    }


def _worker_v29(task: tuple) -> list[dict[str, Any]]:
    h_val, c_val, policies, seeds, cap = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        for pol in policies:
            rows.append(_run_one_v29(h_val=h_val, theta_scale_c=c_val, policy=pol, seed=s, cap=cap))
    return rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _b_ratio(num: np.ndarray, den: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(num), size=(n_boot, len(num)))
    return _boot_ratio_ci(num, den, idx)


def _summarize_v29(df: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(202629)
    out: dict[str, Any] = {
        "cells": {},
        "separation_ratios": {},
        "terminal_only_lower_bound_audit": {},
    }
    kl_half_delta = 0.5 * math.log(1.0 / (4.0 * DELTA * (1.0 - DELTA)))

    for (c_val, h_val, pol), gdf in df.groupby(["theta_scale_c", "H", "policy"]):
        key = f"c{c_val:.2f}__H{h_val}__{pol}"
        tau = gdf["tau"].to_numpy(dtype=np.float64)
        cert = gdf["certified"].to_numpy(dtype=bool)
        fc = gdf["false_certificate"].to_numpy(dtype=bool)
        sg = gdf["n_safeguard_triggers"].to_numpy(dtype=np.float64)
        mm, mlo, mhi = _b_mean(tau, rng, n_boot=5000)
        n_fc = int(np.sum(fc))
        cp_lo, cp_hi = cp_two_sided_95(n_fc, len(gdf))
        entry = {
            "n_total": len(gdf),
            "cert_rate": round(float(np.mean(cert)), 5),
            "mean_tau": round(mm, 2),
            "mean_tau_ci95": [round(mlo, 2), round(mhi, 2)],
            "median_tau": round(float(np.median(tau)), 2),
            "tau_over_HlogH": round(mm / (float(h_val) * math.log(math.e * float(h_val))), 4),
            "tau_over_R2": round(mm / float(h_val * h_val), 4),
            "mean_e0_pulls": round(float(gdf["n_e0_pulls"].mean()), 2),
            "mean_e1_pulls": round(float(gdf["n_e1_pulls"].mean()), 2),
            "mean_safeguard_triggers": round(float(np.mean(sg)), 2),
            "safeguard_trigger_frac": round(float(np.mean(sg > 0)), 4),
            "n_false_certs": n_fc,
            "false_cert_cp95": [round(cp_lo, 5), round(cp_hi, 5)],
        }
        out["cells"][key] = entry
        if pol == "terminal_only_cd_joint" and abs(float(c_val)) < 1e-12:
            f5_kl_lb = 2.0 * float(h_val * h_val) * kl_half_delta
            f5_quad_lb = ((1.0 - 2.0 * DELTA) ** 2) * float(h_val * h_val)
            out["terminal_only_lower_bound_audit"][f"H{h_val}"] = {
                "mean_tau": round(mm, 2),
                "mean_tau_ci95": [round(mlo, 2), round(mhi, 2)],
                "f5_exact_kl_lb": round(f5_kl_lb, 2),
                "f5_pinsker_quad_lb": round(f5_quad_lb, 2),
                "tau_over_R2": round(mm / float(h_val * h_val), 3),
                "exceeds_f5_lb": bool(mlo >= f5_kl_lb),
            }

    for (c_val, h_val), cdf in df.groupby(["theta_scale_c", "H"]):
        for (p_s, p_m, lbl) in (
            ("v4_singleton_forced", "v4_mixture_cd", "v4_sing_over_mix"),
            ("prod_cd_single_witness", "prod_cd_joint", "prod_sing_over_mix"),
            ("prod_cd_joint", "v4_mixture_cd", "prod_mix_over_v4_mix"),
            ("terminal_only_cd_joint", "v4_mixture_cd", "term_only_over_v4_mix"),
        ):
            gs = cdf[cdf["policy"] == p_s].sort_values("seed")
            gm = cdf[cdf["policy"] == p_m].sort_values("seed")
            if len(gs) == len(gm) and len(gs) > 0:
                rm, lo, hi = _b_ratio(
                    gs["tau"].to_numpy(dtype=np.float64),
                    gm["tau"].to_numpy(dtype=np.float64),
                    rng,
                    n_boot=5000,
                )
                out["separation_ratios"][f"c{c_val:.2f}__H{h_val}__{lbl}"] = {
                    "ratio": round(rm, 3),
                    "ci95": [round(lo, 3), round(hi, 3)],
                }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Experiment v29: Program F V4/V5 Mixture Separation, Production Safeguard & Terminal-Only Audit"
    )
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    proxy_pols = ("v4_mixture_cd", "v4_singleton_forced", "prod_cd_joint", "prod_cd_single_witness")
    tasks: list[tuple] = []
    if args.smoke:
        for h in (4, 16):
            tasks.append((h, 0.0, proxy_pols + ("terminal_only_cd_joint",), list(range(10)), 25000))
    else:
        # Part A + Part B (proxy-enabled) at theta* = 0 across H in {4, 8, 16, 32, 64, 128} (150 reps each)
        for h in H_VALUES:
            cap = max(6000, 350 * h)
            for start in range(0, 150, 30):
                tasks.append((h, 0.0, proxy_pols, list(range(start, start + 30)), cap))
        # Part C (terminal-only obstruction, F V5 Thm f5-terminal-lower) across H in {4, 8, 16, 32} (150 reps each)
        for h in TERMINAL_ONLY_H_VALUES:
            cap = max(20000, 650 * h * h)
            for start in range(0, 150, 30):
                tasks.append((h, 0.0, ("terminal_only_cd_joint",), list(range(start, start + 30)), cap))
        # Nonzero-theta* caveat check: small signal 0.25*a & fixed large signal 0.25 (encoded as -0.25)
        for c_val in (0.25, -0.25):
            for h in (8, 32, 128):
                cap = max(6000, 350 * h)
                for start in range(0, 100, 25):
                    tasks.append((h, c_val, proxy_pols, list(range(start, start + 25)), cap))

    rows: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in tasks:
            rows.extend(_worker_v29(tk))
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs = [ex.submit(_worker_v29, tk) for tk in tasks]
            for fut in as_completed(futs):
                rows.extend(fut.result())

    df = pd.DataFrame(rows).sort_values(["theta_scale_c", "H", "policy", "seed"]).reset_index(drop=True)
    summary = _summarize_v29(df)
    summary["meta"] = {
        "suite": "v29_mixture_separation_safeguard",
        "git_commit": git_commit_hash(ROOT),
        "n_rows": len(df),
        "runtime_s": round(time.perf_counter() - t0, 2),
        "smoke": bool(args.smoke),
        "f5_repair": True,
    }

    pq_path = args.out_dir / "v29_mixture_separation_records.parquet"
    csv_path = args.out_dir / "v29_mixture_separation_records.csv"
    sum_path = args.out_dir / "summary.json"
    df.to_parquet(pq_path, index=False)
    df.to_csv(csv_path, index=False)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n")
    write_manifest(
        args.out_dir,
        experiment_name="v29_mixture_separation_safeguard",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v29_mixture_separation_safeguard.py", "f5_repair": True},
    )

    print(f"[v29] Done {len(df)} rows in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    for h in H_VALUES:
        c_mix = summary["cells"].get(f"c0.00__H{h}__v4_mixture_cd")
        c_sing = summary["cells"].get(f"c0.00__H{h}__v4_singleton_forced")
        c_pm = summary["cells"].get(f"c0.00__H{h}__prod_cd_joint")
        c_to = summary["cells"].get(f"c0.00__H{h}__terminal_only_cd_joint")
        if c_mix and c_sing and c_pm:
            to_s = f"term_only={c_to['mean_tau']:.1f} ({c_to['tau_over_R2']:.1f}*R^2)" if c_to else "term_only=n/a"
            print(
                f"  H={h:3d}: v4_mix={c_mix['mean_tau']:6.1f}  v4_sing={c_sing['mean_tau']:8.1f}  "
                f"prod_mix={c_pm['mean_tau']:7.1f} (sg={100*c_pm['safeguard_trigger_frac']:.1f}%, e1={c_pm['mean_e1_pulls']:.1f})  {to_s}"
            )


if __name__ == "__main__":
    main()
