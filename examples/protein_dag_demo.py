"""Protein engineering example: certifying an initial GB1 mutation on a canonical 3-edit DAG.

Compares localized Bayesian certification (`summed_tails` with `adaptive_lma_cd`) and
model-independent sequential contrast validation (`df_lcv_se`, Theorem 2.6) on the
measured Wu et al. (2016) GB1 fitness landscape.
"""
from __future__ import annotations

from dagcert import SupportStructure, certify_root_action
from dagcert.benchmarks import (
    GB1MutationCampaignProblem,
    protein_sequence_kernel,
)


def main() -> None:
    prob = GB1MutationCampaignProblem(start_seq="ADGV", max_edits=3, panel="panel5", noise_model="calibrated")
    ss = SupportStructure(prob.graph)
    seqs = [prob.variant_of_leaf[z] for z in ss.leaves]
    kernel = protein_sequence_kernel(seqs, prior_scale=0.22, lengthscale=3.0, nugget=0.02)
    true_vals = prob.graph.optimal_values(prob.means)
    opt_val = float(true_vals[prob.graph.root])

    print(f"GB1 ADGV canonical 3-edit DAG (M={ss.m} variants, K={ss.k} first-step mutations):")
    for stop, pol, cap in (
        ("summed_tails", "adaptive_lma_cd", 1500),
        ("loo_calibrated_summed_tails", "adaptive_lma_cd", 1500),
        ("df_lcv_se", "tail_coupled_lma_cd", 15000),
    ):
        oracle = prob.oracle(seed=801001)
        res = certify_root_action(
            dag=prob.graph,
            observe_fn=lambda idx, _o=oracle: float(_o.sample(ss.leaves[idx])),
            kernel=kernel,
            prior_mean=0.28,
            obs_std=0.16,
            policy=pol,
            stopping=stop,
            epsilon=0.015,
            delta=0.05,
            max_evals=cap,
            seed=801001,
        )
        chosen_node = prob.graph.children[prob.graph.root][res.action]
        reg = max(0.0, opt_val - float(true_vals[chosen_node]))
        print(
            f"  {stop:28s} | certified={res.certified} | assays={res.steps:5d} | "
            f"action={res.action} ({prob.graph.labels[chosen_node]}) | true_regret={reg:.5f}"
        )


if __name__ == "__main__":
    main()
