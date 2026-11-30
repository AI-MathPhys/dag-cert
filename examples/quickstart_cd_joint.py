"""Quickstart example: Joint Root Certification with `dagcert` v2.0.

Demonstrates the core pillars of the paper on a small overlapping search DAG:
  1. Exact shared-support cancellation (Figure 1a).
  2. Matched-model Bayesian experimental design under full ellipsoidal stopping
     (`adaptive_lma_cd`, `cd_joint`, `gp_root_info`, `gp_os`, `kg`).
  3. Decision-local Bayesian certification (`summed_tails` and `loo_calibrated_summed_tails`).
  4. Model-independent validation on bounded [0, 1] observations (`df_lcv_se` vs. `distribution_free`).
"""
from __future__ import annotations

import numpy as np

from dagcert import SearchDAG, certify_root_action, exact_rectangular_regret


def main() -> None:
    # 1. Exact shared-support cancellation (Figure 1a)
    # Action 0 reaches {z1, z_s}; Action 1 reaches {z_s, z2}. Shared z_s cancels!
    best_a, min_reg, regrets = exact_rectangular_regret(
        supports=[[0, 1], [1, 2]],
        lower=[0.72, 0.40, 0.30],
        upper=[0.80, 0.95, 0.55],
    )
    print(f"1. Shared-support cancellation: best_action={best_a}, exact regrets={regrets.tolist()}")

    # 2. Correlated overlapping search DAG (4 root actions, 8 canonical terminals)
    dag = SearchDAG.from_supports(
        supports=[
            [0, 1, 2, 3],
            [1, 2, 4, 5],
            [2, 3, 5, 6],
            [3, 4, 6, 7],
        ],
        action_labels=["commit_A", "commit_B", "commit_C", "commit_D"],
    )
    true_means = np.array([0.84, 0.68, 0.64, 0.60, 0.56, 0.52, 0.48, 0.44])
    idx = np.arange(8, dtype=float)
    kernel = 0.04 * np.exp(-np.abs(idx[:, None] - idx[None, :]) / 2.5) + 0.005 * np.eye(8)

    print("\n2. Matched 95% joint contrast credible ellipsoid:")
    for policy in ("adaptive_lma_cd", "cd_joint", "gp_root_info", "gp_os", "kg"):
        rng = np.random.default_rng(2026)
        res = certify_root_action(
            dag=dag,
            observe_fn=lambda z, r=rng: float(true_means[z] + 0.08 * r.standard_normal()),
            kernel=kernel,
            prior_mean=0.55,
            obs_std=0.08,
            policy=policy,
            stopping="credible_ellipsoid",
            epsilon=0.03,
            delta=0.05,
            max_evals=2000,
        )
        print(
            f"  {policy:16s} | certified={res.certified} | action={res.action} | "
            f"evals={res.steps:4d} | reg_bound={res.regret_bound:.4f} (rank={res.contrast_rank})"
        )

    # 3. Decision-local Bayesian certification (Summed Tails & LOO-Calibrated Summed Tails)
    print("\n3. Decision-local Bayesian certification (Proposition 2.5 & Appendix L.8):")
    for stop in ("summed_tails", "loo_calibrated_summed_tails"):
        rng = np.random.default_rng(2026)
        res_loc = certify_root_action(
            dag=dag,
            observe_fn=lambda z, r=rng: float(true_means[z] + 0.08 * r.standard_normal()),
            kernel=kernel,
            prior_mean=0.55,
            obs_std=0.08,
            policy="tail_coupled_lma_cd",
            stopping=stop,
            epsilon=0.03,
            delta=0.05,
            max_evals=1000,
        )
        print(
            f"  {stop:28s} | certified={res_loc.certified} | action={res_loc.action} | "
            f"evals={res_loc.steps:4d} | Q_t={res_loc.tail_risk_bound:.4f} | tau_loo={res_loc.loo_scale}"
        )

    # 4. Model-independent validation on bounded [0, 1] data (DF-LCV-SE vs. zero-GP DF-OS)
    print("\n4. Model-independent validation on bounded [0, 1] observations (Theorem 2.6):")
    for stop in ("df_lcv_se", "distribution_free"):
        rng = np.random.default_rng(2026)
        res_df = certify_root_action(
            dag=dag,
            observe_fn=lambda z, r=rng: float(np.clip(true_means[z] + 0.12 * r.uniform(-1, 1), 0.0, 1.0)),
            kernel=kernel,
            prior_mean=0.55,
            obs_std=0.08,
            stopping=stop,
            epsilon=0.03,
            delta=0.05,
            max_evals=5000,
            seed=2026,
        )
        print(
            f"  {stop:18s} ({res_df.policy:36s}) | certified={res_df.certified} | "
            f"action={res_df.action} | evals={res_df.steps:4d}"
        )


if __name__ == "__main__":
    main()
