"""Growing implicit DAG example: shared-frontier cancellation without enumerating the search space.

Instantiates the exponential decision-vs.-outcome discovery separation family (Theorem 2.8,
Figure 1c & Figure 2h): two root actions share an unresolved binary subtree of 2^{D-1} hidden
leaves. `growing_cd_joint` cancels the shared frontier in O(D) expansions, whereas
`growing_best_leaf` must expand Omega(2^D) nodes to resolve the hidden plateau.
"""
from __future__ import annotations

from dagcert import SharedPlateauSeparationDAG, run_growing_campaign


def main() -> None:
    depth = 10
    dag = SharedPlateauSeparationDAG(depth=depth, internal_residual=0.45)
    print(f"SharedPlateauSeparationDAG (depth={depth}, total hidden leaves={dag.total_leaf_count}):")
    for policy in ("growing_cd_joint", "growing_marginal", "growing_best_leaf"):
        res = run_growing_campaign(
            dag,
            policy=policy,
            epsilon=0.05,
            delta=0.05,
            obs_std=0.15,
            max_evaluations=1000,
            max_expansions=1500,
            seed=7,
        )
        print(
            f"  {policy:18s} | certified={res.certified} | action={res.recommended_root} | "
            f"expansions={res.n_expansions:4d} | evals={res.n_evaluations:4d} | "
            f"nodes={res.n_nodes:4d} | true_regret={res.true_root_regret:.4f}"
        )


if __name__ == "__main__":
    main()
