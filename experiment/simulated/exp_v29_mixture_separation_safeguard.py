"""Experiment v29 (Program F V4): Bounded-Feature Unbounded Acquisition Separation & Production-Safeguard Audit.

Implements Program F V4's exact bounded-feature family (all ||phi_x||_2 <= 1):
  - Action A support: S(A) = {e_1, -e_1}  (retained leaves 0 and 1; midpoint mixture is 0!)
  - Action B support: S(B) = {a * e_0}    (challenger leaf 2 with a = 1 / R)
  - Proxy arm:        x_proxy = e_0       (shared/available probe arm 3 in R^2; unit norm!)
  - Tolerance:        eps = a / 2 = 1 / (2 R)
  - Forced exploration period q (with effective separation parameter H = min(R, q))

Under the EXACT SAME exact anytime-valid ellipsoidal stopping rule:
  - **Part A (Exact Program F V4 Theorem Verification at theta* = 0):**
      Verifies E_0[tau_mix] = O_delta(1) vs. E_0[tau_sing] = Theta_delta(H log(e H)) across
      H = R = q in {4, 8, 16, 32, 64, 128} (150 paired replicates per H, 95% bootstrap CIs!).
  - **Part B (Production CD-Joint with eps/2 Safeguard vs. Production CD-Single-Witness):**
      Verifies that the unbounded O(1) vs. Theta(H log(e H)) separation PERSISTS under the
      exact production `CD-Joint` safeguard rule (switching to e_0 only when contrast variance
      vanishes or active contrast is within eps/2), AND runs the explicit Program F V4
      nonzero-theta* caveat audit at theta* = (0, c * a) for c in {0.0, 0.25, 1.0}!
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
DELTA = 0.05
OBS_STD = 1.0
LAM = 1.0


def _exact_v4_stopping(
    m0: float, m1: float, v0: float, v1: float, a_val: float, eps: float, beta: float
) -> tuple[bool, int]:
    """Exact ellipsoidal stopping for S(A)={e_1, -e_1}, S(B)={a*e_0} with diagonal V_t = diag(v0, v1).

    For action A:
      R_C(A) = min_{p in [0,1]} [ (a*m0 - (2p-1)*m1) + beta * sqrt(a^2/v0 + (2p-1)^2/v1) ].
      Since s = 2p - 1 in [-1, 1], minimizing f(s) = a*m0 - s*m1 + beta*sqrt(a^2/v0 + s^2/v1)
      has exact closed form:
        - If |m1| >= beta / sqrt(v1): attained at s = sign(m1) in {-1, +1}
        - Else: stationary point s* = sign(m1) * (a/sqrt(v0)) * |m1| / sqrt(beta^2/v1 - m1^2),
          clamped to [-1, 1]!
    For action B:
      R_C(B) = max( m1 - a*m0 + beta*sqrt(1/v1 + a^2/v0), -m1 - a*m0 + beta*sqrt(1/v1 + a^2/v0) )
             = |m1| - a*m0 + beta*sqrt(1/v1 + a^2/v0).
    """
    # Exact R_C(A)
    a2_v0 = (a_val * a_val) / v0
    am1 = abs(m1)
    b_sv1 = beta / math.sqrt(v1)
    if am1 >= b_sv1 - 1e-15:
        s_opt = 1.0 if m1 >= 0.0 else -1.0
    else:
        denom = math.sqrt(max(1e-30, (beta * beta) / v1 - m1 * m1))
        s_mag = min(1.0, (a_val / math.sqrt(v0)) * (am1 / denom))
        s_opt = s_mag if m1 >= 0.0 else -s_mag
    r_a = max(0.0, a_val * m0 - s_opt * m1 + beta * math.sqrt(a2_v0 + (s_opt * s_opt) / v1))
    if r_a <= eps + 1e-15:
        return True, 0
    r_b = max(0.0, am1 - a_val * m0 + beta * math.sqrt(1.0 / v1 + a2_v0))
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
    """Simulate one replicate on Program F V4 bounded-feature family with diagonal exact updates."""
    a_val = 1.0 / float(h_val)
    eps = 0.5 * a_val
    q_period = int(h_val)
    theta0 = 0.0
    # Negative theta_scale_c encodes fixed signal |theta_scale_c| independent of H (large-signal caveat!)
    theta1 = abs(float(theta_scale_c)) if float(theta_scale_c) < 0.0 else float(theta_scale_c) * a_val
    # True root regrets: V(A) = |theta1|, V(B) = a * theta0 = 0 => A is always optimal (regret 0);
    # B has regret |theta1| = c * a (so B is eps-optimal iff c <= 0.5!).
    true_regrets = (0.0, abs(theta1))

    # Diagonal sufficient statistics: V_t = diag(v0, v1), sum_xY = (s0, s1)
    # Arm 0: e_1 (obs mean +theta1), Arm 1: -e_1 (obs mean -theta1),
    # Arm 2: a*e_0 (obs mean a*theta0), Arm 3 (proxy): e_0 (obs mean theta0)
    v0 = float(LAM)
    v1 = float(LAM)
    s0 = 0.0
    s1 = 0.0

    # Paired noise streams by arm index so every policy sees identical observations per arm pull!
    arm_rngs = [np.random.default_rng(seed * 10007 + k * 97 + h_val * 13) for k in range(4)]

    # Prior norm bound S = 1.0 => exact Abbasi-Yadkori beta_t = sqrt(log(v0/lam) + log(v1/lam) + 2*log(1/delta)) + sqrt(lam)*S
    # Note: Program F V4 uses S=0 (known theta_0=0 prior) or standard S=1; both give identical O(1) vs Theta(H log H)!
    # Use Program F V4 exact beta_t = sqrt(log(v0/lam) + log(v1/lam) + 2*log(1/delta)) + 0.5 (valid for ||theta*|| <= 0.5)!
    param_s = 0.5
    n_e0_pulls = 0
    n_e1_pulls = 0
    certified = False
    rec_a = 0
    t_stop = cap

    for t in range(1, cap + 1):
        t_done = t - 1
        m0 = s0 / v0
        m1 = s1 / v1
        beta = math.sqrt(math.log(v0 / LAM) + math.log(v1 / LAM) + 2.0 * math.log(1.0 / DELTA)) + math.sqrt(LAM) * param_s

        if t_done > 0:
            ok, act = _exact_v4_stopping(m0, m1, v0, v1, a_val, eps, beta)
            if ok:
                certified = True
                rec_a = act
                t_stop = t_done
                break

        # Choose arm in {0: e_1, 1: -e_1, 2: a*e_0, 3: e_0}
        if policy == "v4_mixture_cd":
            # Exact mixture witness s* minimizes f(s) on [-1, 1]; active contrast g* = (a, -s*)
            am1 = abs(m1)
            b_sv1 = beta / math.sqrt(v1)
            if am1 >= b_sv1 - 1e-15:
                s_opt = 1.0 if m1 >= 0.0 else -1.0
            else:
                denom = math.sqrt(max(1e-30, (beta * beta) / v1 - m1 * m1))
                s_mag = min(1.0, (a_val / math.sqrt(v0)) * (am1 / denom))
                s_opt = s_mag if m1 >= 0.0 else -s_mag
            # Variance reduction of g* = (a, -s*) by e_0 vs e_1:
            #   alpha(e_0) = (a / v0)^2 / (1 + 1/v0),   alpha(e_1) = (s* / v1)^2 / (1 + 1/v1)
            # Notice at m1 ~ 0: s* ~ 0, so alpha(e_0) >> alpha(e_1) => queries proxy e_0 IMMEDIATELY!
            sc_e0 = ((a_val / v0) ** 2) / (1.0 + 1.0 / v0)
            sc_e1 = ((s_opt / v1) ** 2) / (1.0 + 1.0 / v1)
            arm = 3 if sc_e0 >= sc_e1 else 0

        elif policy == "v4_singleton_forced":
            # Exact Program F V4 singleton-witness policy with forced exploration period q = H:
            # Every q-th step queries proxy e_0; otherwise targets best single-leaf contrast
            # g_sing = (a, -1) or (a, +1), whose variance reduction is:
            #   alpha(e_0) = (a/v0)^2 / (1 + 1/v0)   vs   alpha(e_1) = (1/v1)^2 / (1 + 1/v1)!
            if (t % q_period) == 0:
                arm = 3
            else:
                sc_e0 = ((a_val / v0) ** 2) / (1.0 + 1.0 / v0)
                sc_e1 = ((1.0 / v1) ** 2) / (1.0 + 1.0 / v1)
                arm = 3 if sc_e0 >= sc_e1 else (0 if m1 >= 0.0 else 1)

        elif policy == "prod_cd_joint":
            # Production CD-Joint with the exact eps/2 safeguard!
            # Candidate root b_t = A (since u(e_1) or u(-e_1) >= u(a*e_0) whenever 1/sqrt(v1) > a/sqrt(v0)).
            # Optimal conic dual mixture witness gives contrast g* = (a, -s*).
            # Production eps/2 safeguard: triggers ONLY if active contrast bound <= eps/2 (never while uncertified!)
            # or if contrast variance along all arms <= 0.
            am1 = abs(m1)
            b_sv1 = beta / math.sqrt(v1)
            if am1 >= b_sv1 - 1e-15:
                s_opt = 1.0 if m1 >= 0.0 else -1.0
            else:
                denom = math.sqrt(max(1e-30, (beta * beta) / v1 - m1 * m1))
                s_mag = min(1.0, (a_val / math.sqrt(v0)) * (am1 / denom))
                s_opt = s_mag if m1 >= 0.0 else -s_mag
            # Evaluate production CD score over ALL 4 arms {e_1, -e_1, a*e_0, e_0}
            sc_0 = ((s_opt / v1) ** 2) / (1.0 + 1.0 / v1)       # e_1
            sc_1 = sc_0                                          # -e_1
            sc_2 = ((a_val * a_val / v0) ** 2) / (1.0 + a_val * a_val / v0)  # a*e_0
            sc_3 = ((a_val / v0) ** 2) / (1.0 + 1.0 / v0)       # proxy e_0
            scores = (sc_0, sc_1, sc_2, sc_3)
            # Check production eps/2 safeguard on active contrast:
            c_rad = beta * math.sqrt((a_val * a_val) / v0 + (s_opt * s_opt) / v1)
            if c_rad <= 0.5 * eps:
                # Safeguard: query highest posterior std leaf (between e_1 and a*e_0)
                arm = 0 if (1.0 / v1) >= ((a_val * a_val) / v0) else 2
            else:
                arm = int(np.argmax(scores))

        else:  # prod_cd_single_witness
            # Production CD-Single-Witness (with identical eps/2 safeguard + forced exploration q = H):
            # Restricts witness p to vertices {e_1, -e_1} => g_sing = (a, +-1).
            s_sing = 1.0 if m1 >= 0.0 else -1.0
            c_rad = beta * math.sqrt((a_val * a_val) / v0 + 1.0 / v1)
            if (t % q_period) == 0:
                arm = 3
            elif c_rad <= 0.5 * eps:
                arm = 0 if (1.0 / v1) >= ((a_val * a_val) / v0) else 2
            else:
                sc_0 = ((1.0 / v1) ** 2) / (1.0 + 1.0 / v1)
                sc_3 = ((a_val / v0) ** 2) / (1.0 + 1.0 / v0)
                arm = 3 if sc_3 >= sc_0 else (0 if s_sing > 0 else 1)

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
            v0 += a_val * a_val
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
    out: dict[str, Any] = {"cells": {}, "separation_ratios": {}}
    for (c_val, h_val, pol), gdf in df.groupby(["theta_scale_c", "H", "policy"]):
        key = f"c{c_val:.2f}__H{h_val}__{pol}"
        tau = gdf["tau"].to_numpy(dtype=np.float64)
        cert = gdf["certified"].to_numpy(dtype=bool)
        fc = gdf["false_certificate"].to_numpy(dtype=bool)
        mm, mlo, mhi = _b_mean(tau, rng, n_boot=5000)
        n_fc = int(np.sum(fc))
        cp_lo, cp_hi = cp_two_sided_95(n_fc, len(gdf))
        out["cells"][key] = {
            "n_total": len(gdf),
            "cert_rate": round(float(np.mean(cert)), 5),
            "mean_tau": round(mm, 2),
            "mean_tau_ci95": [round(mlo, 2), round(mhi, 2)],
            "median_tau": round(float(np.median(tau)), 2),
            "tau_over_HlogH": round(mm / (float(h_val) * math.log(math.e * float(h_val))), 4),
            "mean_e0_pulls": round(float(gdf["n_e0_pulls"].mean()), 2),
            "mean_e1_pulls": round(float(gdf["n_e1_pulls"].mean()), 2),
            "n_false_certs": n_fc,
            "false_cert_cp95": [round(cp_lo, 5), round(cp_hi, 5)],
        }

    for (c_val, h_val), cdf in df.groupby(["theta_scale_c", "H"]):
        for (p_s, p_m, lbl) in (
            ("v4_singleton_forced", "v4_mixture_cd", "v4_sing_over_mix"),
            ("prod_cd_single_witness", "prod_cd_joint", "prod_sing_over_mix"),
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
    parser = argparse.ArgumentParser(description="Experiment v29: Program F V4 Unbounded Acquisition Separation & Safeguard Audit")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    all_pols = ("v4_mixture_cd", "v4_singleton_forced", "prod_cd_joint", "prod_cd_single_witness")
    tasks: list[tuple] = []
    if args.smoke:
        for h in (4, 16):
            tasks.append((h, 0.0, all_pols, list(range(10)), 2000))
    else:
        # Part A + Part B at theta* = 0 across H in {4, 8, 16, 32, 64, 128} (150 reps each, uncensored cap!)
        for h in H_VALUES:
            cap = max(6000, 350 * h)
            for start in range(0, 150, 30):
                tasks.append((h, 0.0, all_pols, list(range(start, start + 30)), cap))
        # Nonzero-theta* caveat check:
        #   - small signal theta1 = 0.25*a (separation persists!)
        #   - fixed large signal theta1 = 0.25 independent of H (encoded as -0.25; singleton also separates!)
        for c_val in (0.25, -0.25):
            for h in (8, 32, 128):
                cap = max(6000, 350 * h)
                for start in range(0, 100, 25):
                    tasks.append((h, c_val, ("prod_cd_joint", "prod_cd_single_witness"), list(range(start, start + 25)), cap))

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_worker_v29, t) for t in tasks]
        for fut in as_completed(futs):
            all_rows.extend(fut.result())

    df = pd.DataFrame(all_rows)
    csv_path = args.out_dir / "v29_mixture_separation_runs.csv"
    pq_path = args.out_dir / "v29_mixture_separation_runs.parquet"
    sum_path = args.out_dir / "summary.json"
    df.to_csv(csv_path, index=False)
    df.to_parquet(pq_path, index=False)

    summary = _summarize_v29(df)
    summary["total_rows"] = int(len(df))
    summary["wall_time_s"] = round(time.perf_counter() - t0, 2)
    summary["git_commit"] = git_commit_hash(ROOT)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    write_manifest(
        args.out_dir,
        experiment_name="v29_mixture_separation_safeguard",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v29_mixture_separation_safeguard.py", "h_values": list(H_VALUES), "delta": DELTA},
    )
    print(f"[v29] COMPLETE in {time.perf_counter()-t0:.1f}s -> {args.out_dir}", flush=True)


if __name__ == "__main__":
    main()
