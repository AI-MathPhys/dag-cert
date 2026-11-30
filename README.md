# Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs (`dagcert`)

[![PyPI](https://img.shields.io/pypi/v/dagcert.svg)](https://pypi.org/project/dagcert/)
[![Preprint DOI](https://img.shields.io/badge/Preprint%20DOI-10.5281%2Fzenodo.24672266-blue.svg)](https://doi.org/10.5281/zenodo.24672266)
[![Software DOI](https://img.shields.io/badge/Software%20DOI-10.5281%2Fzenodo.24672341-blue.svg)](https://doi.org/10.5281/zenodo.24672341)
[![CI](https://github.com/AI-MathPhys/dag-cert/actions/workflows/ci.yml/badge.svg)](https://github.com/AI-MathPhys/dag-cert/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/AI-MathPhys/dag-cert/blob/main/LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://github.com/AI-MathPhys/dag-cert/blob/main/pyproject.toml)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF-red.svg)](https://github.com/AI-MathPhys/dag-cert/blob/main/manuscript/dag_cert_manuscript.pdf)
[![Lean 4](https://img.shields.io/badge/Formalization-Lean%204-purple.svg)](https://github.com/AI-MathPhys/dag-cert/tree/main/lean/)

Official Python library (`dagcert` v2.0.0), complete experimental suite (`experiment/`, 76 SHA-256-verified suites across 4 domains), bundled benchmark datasets, verified run archives (`results/`), Lean 4 formalizations (`lean/`), and manuscript figures (`figures/`) accompanying:

> **Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs**  
> Aurélien Pélissier · Preprint DOI: [`10.5281/zenodo.24672266`](https://doi.org/10.5281/zenodo.24672266) · Software v2.0.0 DOI: [`10.5281/zenodo.24672341`](https://doi.org/10.5281/zenodo.24672341)

- **Manuscript (257 pp., 34 figures, 108 tables, Appendices A–S):** [Zenodo Preprint (DOI: `10.5281/zenodo.24672266`)](https://doi.org/10.5281/zenodo.24672266) · local PDF [`manuscript/dag_cert_manuscript.pdf`](https://github.com/AI-MathPhys/dag-cert/blob/main/manuscript/dag_cert_manuscript.pdf) (LaTeX source: [`manuscript/dag_cert_manuscript.tex`](https://github.com/AI-MathPhys/dag-cert/blob/main/manuscript/dag_cert_manuscript.tex); standalone LaTeX repo: [`Aurelien-Pelissier/dag-uct-latex`](https://github.com/Aurelien-Pelissier/dag-uct-latex)).
- **Complete artifact-to-paper map:** [`REPRODUCIBILITY.md`](https://github.com/AI-MathPhys/dag-cert/blob/main/REPRODUCIBILITY.md) maps every main panel, supplementary figure (Figures 1–33), and table to its executable script under `experiment/` and SHA-256-verified archive under `results/` (**100% coverage, zero missing experiments**).
- **Lean 4 formalization:** Complete machine-checked proofs of the manuscript's theoretical statements and reusable Mathlib extensions are provided in [`lean/`](https://github.com/AI-MathPhys/dag-cert/blob/main/lean/README.md).

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/dag-cert/main/figures/decision_vs_outcome_graphical_abstract.png" width="96%" alt="Bayesian outcome optimization versus Bayesian decision certification"/>
</p>

*An initial commitment can be certified as $\varepsilon$-optimal long before its best full continuation is known: only excluded outcomes can invalidate the root decision.*

---

## Overview: Four Pillars of Joint Root Certification

Many sequential decision spaces—combinatorial protein engineering, agentic workflow configuration, routing, and puzzle lookahead—form **directed acyclic graphs (DAGs)** in which distinct action sequences reach overlapping terminal sets and evidence is **statistically correlated**. **Joint Root Certification** evaluates competing commitments under a *common uncertain environment*, unifying Bayesian experimental design, adaptive graph discovery, and statistical certification:

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/dag-cert/main/figures/fig1_joint_root_certification_framework.png" width="98%" alt="Joint Root Certification framework overview"/>
</p>

1. **Exact Decision Geometry (§2.1, App. A):** Evaluating all outcomes under one common parameter cancels shared continuations from root regret. Over a correlated Gaussian or fixed-feature ellipsoid, worst-case decision regret admits an exact sparse conic minimax dual supported on at most $\operatorname{rank}(L_t)+1$ retained witnesses (Theorem 2.1).
2. **What to Measure? (§2.2, Apps. B–C):** **CD-Joint** and credit-gated **Adaptive LMA-CD** (Algorithm 1) target active outside–inside contrasts—canceling nuisance directions via witness mixtures (Theorem C.7), exploiting informative low-valued proxies, and banking relative contrast progress ($\gamma = 0.75$) for witness discovery while guaranteeing a finite-sample cost bound within $1/\gamma$ of exact CD-Joint (Theorem 2.2).
3. **Where to Explore? (§2.3, Apps. D, P):** In large implicit DAGs that cannot be enumerated upfront, **shared-frontier cancellation** (Theorem D.2) discards entire unexplored subtrees reachable from a candidate root. **Growing CD-Joint** and zero-tuning **Joint-Cost CD-Joint** unify graph expansion and noisy measurement, achieving an exponential $O(1)$ vs. $\Omega(2^D)$ discovery separation over outcome identification (Theorem 2.3).
4. **When to Stop? (§2.4, Apps. E–F):** Decision-local **Summed Tails** ($Q_t(a) = \sum_{z \notin S(a)} \overline\Phi(H_t(z, p_z)) \le \delta$, Theorem E.1) with homogeneous-QP witness mixtures (plus online **LOO-Spike** calibration) accelerates stopping by $6\times$–$160\times$ under well-specified models, while **DF-LCV-SE** (Theorem 2.4) and variance-sensitive exact certification (Theorem F.23) decouple GP-guided design from statistical validity by validating frozen contrasts on fresh bounded $[0,1]$ observations with zero outsider Bonferroni penalty.

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/dag-cert/main/figures/fig2_unified_results.png" width="98%" alt="Unified experimental results across synthetic graphs, proteins, agentic workflows, and SameGame"/>
</p>

---

## Installation & Python Library Quickstart (`dagcert` v2.0.0)

Requires Python 3.10+. The core library depends only on **NumPy** and **SciPy**.

### 1. Install

```bash
pip install dagcert
```

Optional extras:

```bash
pip install "dagcert[audit]"         # CVXPY/Clarabel reference solvers (solver="cvxpy_socp") and oracle audits
pip install "dagcert[experiments]"   # matplotlib, pandas, requests, networkx: paper experiments and figures
pip install "dagcert[llm]"           # PyTorch / Transformers for live Qwen3-0.6B workflow suites
pip install "dagcert[all]"           # everything, plus pytest, build, and twine
```

To reproduce the paper from source:

```bash
git clone https://github.com/AI-MathPhys/dag-cert.git
cd dag-cert
python -m venv .venv && source .venv/bin/activate
python -m pip install -e ".[dev,audit,experiments]"
```

> **Native C++17 accelerators (optional):** when `$CXX`, `g++`, or `clang++` is available, `dagcert` automatically compiles and caches six `-O3` C++17 kernels (exact correlated KG, margin-aware & smooth/linearized Gauss–Hermite quadrature, outward-certified branch-and-bound for unknown-variance tracking, graph-maintenance micro-kernels, and SameGame playouts). Pure-Python fallbacks provide bit-exact parity where applicable.

### 2. Minimal Library Usage

```python
import numpy as np
from dagcert import (
    SearchDAG,
    SharedPlateauSeparationDAG,
    certify_root_action,
    exact_rectangular_regret,
    run_growing_campaign,
)

# 1. Exact shared-support cancellation (Figure 1a)
# Action 0 reaches {0, 1}; action 1 reaches {1, 2}. Shared terminal 1 cancels!
best_a, min_reg, regrets = exact_rectangular_regret(
    supports=[[0, 1], [1, 2]],
    lower=[0.72, 0.40, 0.30],
    upper=[0.80, 0.95, 0.55],
)
print(f"Best action: {best_a}, exact regrets: {regrets.tolist()}")  # -> 0, [0.0, 0.4]

# 2. Decision-directed Bayesian experimental design & localized / DF certification
dag = SearchDAG.from_supports([[0, 1, 2, 3], [1, 2, 4, 5], [2, 3, 5, 6], [3, 4, 6, 7]])
true_means = np.array([0.84, 0.68, 0.64, 0.60, 0.56, 0.52, 0.48, 0.44])
idx = np.arange(8, dtype=float)
kernel = 0.04 * np.exp(-np.abs(idx[:, None] - idx[None, :]) / 2.5) + 0.005 * np.eye(8)

for policy, stopping in (
    ("adaptive_lma_cd", "credible_ellipsoid"),         # Rank-corrected sqrt(chi2_{r, 1-delta})
    ("tail_coupled_lma_cd", "summed_tails"),           # Decision-local summed tails (Thm. E.1)
    ("tail_coupled_lma_cd", "loo_calibrated_summed_tails"),  # Online LOO-Spike calibration
    ("tail_coupled_lma_cd", "df_lcv_se"),              # Model-independent fresh [0,1] validation (Thm. 2.4)
):
    rng = np.random.default_rng(2026)
    obs = (
        (lambda z, r=rng: float(np.clip(true_means[z] + 0.12 * r.uniform(-1, 1), 0.0, 1.0)))
        if stopping == "df_lcv_se"
        else (lambda z, r=rng: float(true_means[z] + 0.08 * r.standard_normal()))
    )
    res = certify_root_action(
        dag=dag, observe_fn=obs, kernel=kernel, prior_mean=0.55, obs_std=0.08,
        policy=policy, stopping=stopping, epsilon=0.03, delta=0.05, max_evals=2000,
    )
    print(f"{stopping:28s} | cert={res.certified} | action={res.action} | evals={res.steps}")

# 3. Implicit growing DAG discovery with shared-frontier cancellation (Theorem 2.3)
implicit = SharedPlateauSeparationDAG(depth=10)
res_grow = run_growing_campaign(implicit, policy="growing_cd_joint", epsilon=0.05, delta=0.05, seed=7)
print(f"Growing CD-Joint: action={res_grow.recommended_root}, expansions={res_grow.n_expansions} / {implicit.total_leaf_count} hidden leaves")
```

Runnable examples in [`examples/`](https://github.com/AI-MathPhys/dag-cert/tree/main/examples/):
- [`examples/quickstart_cd_joint.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/examples/quickstart_cd_joint.py) — Shared-support cancellation, 5-policy ellipsoid comparison, Summed Tails + LOO calibration, and `DF-LCV-SE` vs. `DF-OS`
- [`examples/protein_dag_demo.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/examples/protein_dag_demo.py) — Measured GB1 canonical 3-edit mutagenesis DAG (`summed_tails`, `loo_calibrated_summed_tails`, and `df_lcv_se`)
- [`examples/growing_implicit_dag.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/examples/growing_implicit_dag.py) — Exponential $O(D)$ vs. $\Omega(2^D)$ discovery separation (`growing_cd_joint` vs. `growing_marginal` & `growing_best_leaf`)
- [`examples/correlated_proxy.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/examples/correlated_proxy.py) — Off-witness low-valued proxy querying
- [`examples/certify.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/examples/certify.py) — Trajectory-coupled passive UCT monitors

### 3. Library Architecture (`dagcert/`)

| Module | Paper Section / Appendix | Key Public Exports |
|---|---|---|
| [`dagcert/graph.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/graph.py) | §2.1, App. A | `SearchDAG`, `DAG`, `Problem`, `SupportStructure`, `LeafOracle` |
| [`dagcert/certificates.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/certificates.py) | §2.1, Apps. A, R | `exact_rectangular_regret`, `JointEllipsoidCertifier`, `check_ellipsoid_stopping`, `DualWitnessCovers`, `RobustAwareJointCertifier`, `ScheduledConicCertifier`, `caratheodory_prune` |
| [`dagcert/posteriors.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/posteriors.py) | §2.1, §2.4, App. E | `SharedGaussianPosterior`, `contrast_rank_of_kernel`, `chi2_credible_beta`, `contrast_ellipsoid_coverage`, `eval_direct_posterior_risk_valid`, `CalibratedGPPosteriorModel` |
| [`dagcert/acquisition.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/acquisition.py) | §2.2, Alg. 1 (App. B.1), Apps. B–C | `certify_root_action`, `make_policy`, `AdaptiveLMACDJointPolicy`, `AdaptiveSmoothMAPolicy`, `TailCoupledLMACDJointPolicy`, `CDJointPolicy`, `GPRootInfoPolicy`, `GPOSPolicy`, `CorrelatedKGPolicy`, `BayesianVOIPolicy`, `GPUCBPolicy`, `GPTSPolicy`, `NoisyGPEIPolicy` |
| [`dagcert/margin_aware.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/margin_aware.py) & [`adaptive_ma.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/adaptive_ma.py) | §2.2, Apps. B.4–B.8, H.6–H.7 | `select_adaptive_ma_query`, `AdaptiveProgressState`, `select_linearized_margin_aware_query`, `select_margin_aware_query`, `smooth_logsumexp_margin`, `compute_exact_standardized_margin` |
| [`dagcert/mixture_sparsity.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/mixture_sparsity.py) | Apps. C.1, H.8 | `solve_k_sparse_challenger`, `select_k_sparse_cd_joint_arm`, `compute_maurey_witness_variance` |
| [`dagcert/localized_cert.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/localized_cert.py) | §2.4, Apps. E.3, E.5, I, L.5 | `SummedTailCertifier`, `solve_margin_optimal_qp`, `check_summed_tail_stopping`, `compute_gp_loo_diagnostics`, `select_eb_kernel_and_loo_posterior`, `check_calibrated_summed_tail_stopping`, `select_tail_coupled_adaptive_lma_query`, `check_action_local_iut`, `DecisionNuisanceState`, `select_nuisance_aware_query` |
| [`dagcert/df_localized_validation.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/df_localized_validation.py) | §2.4, Apps. E.9, F, L.3–L.4, N.2 | `run_df_lcv_campaign`, `plan_validation_block`, `weighted_hoeffding_upper`, `weighted_emp_bernstein_upper`, `linear_tilt_kl_evalue`, `dual_bernoulli_psi_upper`, `kl_inf_nonparam_up`, `kl_inf_nonparam_down`, `compute_exact_df_lower_bounds`, `solve_df_characteristic_time` |
| [`dagcert/growing.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/growing.py) & [`joint_cost_growing.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/joint_cost_growing.py) | §2.3, Apps. D, M.1–M.5 | `ImplicitDAG`, `GrowingPrefixDAG`, `SubtreeEnvelope`, `GrowingLinearPosterior`, `GrowingEllipsoidCertifier`, `run_growing_campaign`, `run_joint_cost_growing_campaign`, `run_hybrid_growing_campaign`, `SharedPlateauSeparationDAG`, `CommutingUpgradeGrowingDAG` |
| [`dagcert/lipschitz_growing.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/lipschitz_growing.py) | Apps. P.1, M.6–M.7 | `ImplicitSpatialGridDAG`, `run_lipschitz_growing_campaign`, `solve_exact_finite_catalog_discovery_lp` |
| [`dagcert/symbolic_exchange.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/symbolic_exchange.py) | Apps. P.2, M.8–M.9 | `ResourceConstrainedCommutingDAG`, `compute_observable_info_floor`, `solve_fractional_capacity_envelope_lp`, `solve_joint_residual_flow_lp`, `run_v12_exact_rational_checkpoint` |
| [`dagcert/intrinsic_contrast.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/intrinsic_contrast.py) | Apps. P.3–P.5, M.10 | `RevealedContrastSubspace`, `compute_contrast_space_info_floor`, `run_intrinsic_contrast_campaign` |
| [`dagcert/structural_intersection.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/structural_intersection.py) | Apps. P.6–P.8, M.11 | `verified_mvn_orthant_upper`, `certify_commuting_cell_posterior_risk`, `run_structural_intersection_growing_campaign`, `run_matched_growing_certificates_campaign` |
| [`dagcert/tracking.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/tracking.py) | Apps. N, S.5 | `run_v34_tracker`, `run_known_sigma_info_tracker`, `compute_characteristic_rate`, `solve_profiled_loss_certified`, `CppV34BnBRunner` |
| [`dagcert/search.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/search.py) | Apps. O, R.3–R.4, S.2–S.4 | `TrajectoryCoupledUCT`, `RootPUCT`, `RecursivePUCT`, `CppKernelRunner`, `CppSameGameRunner` |
| [`dagcert/minmax_cert.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/minmax_cert.py) | App. Q.2 | `MinMaxDAG`, `solve_opposing_mixture_conic`, `solve_exact_planar_minmax_ellipsoid`, `certify_minmax_action`, `QuadSurd` |
| [`dagcert/benchmarks/`](https://github.com/AI-MathPhys/dag-cert/tree/main/dagcert/benchmarks/) | §3, Apps. G–M | Bundled GB1 (Wu et al. 2016), TmTrpB (Johnston et al. 2024), WorFBench Qwen3-0.6B, 20-board SameGame, and synthetic DAG generators |

---

## Key Headline Results

| Manuscript Evidence | Headline Result | Suite Key(s) |
|---|---|---|
| §3.1, Fig. 2a/d/e; App. H | **Matched ellipsoidal BED (`n=1,000`):** `Adaptive LMA-CD` (**2,018** evals, 100%) and `CD-Joint` (**2,336**, 100%) beat `Correlated KG` (**4,953**, 97.5%) and generic BO (`GP-UCB/TS/EI`, 0%); `18.4×` Bernoulli overlap reduction on identical TA-UCT traces; **293×** terminal-only mixture separation over singletons at fixed $\varepsilon=0.25$ | `v15_synth`, `v18_adapt`, `exp1`, `v35_psep` |
| §3.2, Fig. 2b/e; Apps. H.7, J | **Measured GB1 (50 templates, `n=1,000`) & TmTrpB (21 templates, `n=1,050`):** under full $\sqrt{\chi^2_{r,0.95}}$ ellipsoid (`0` false certs), TmTrpB `Adaptive LMA-CD` **3,318** & `CD-Joint` **3,631** (100%) vs. `KG` **9,375** (85.7%), while restricting acquisition to singleton witnesses raises TmTrpB cost by **3.42×**; GB1 `CD-Joint` **23,314** (19.4%) & fresh-dual `Adaptive LMA-CD` **23,902** (13.2%) vs. `KG` 0%. Under `Summed Tails` on GB1 (`100%` cert), fresh `Adaptive LMA-CD` stops in **931** assays (`4.0%` err, **2.42×** vs. `CD-Joint`) | `v15_prot`, `v18_adapt`, `v39_gb1lma`, `v24_protloc` |
| §3.3, Fig. 2c; App. K | **Agentic Workflows (WorFBench `n=1,000`):** `GP-OS/GP-Root-Info` (**1,012/1,014**), `Adaptive LMA-CD` (**1,181**, 655k tok), `CD-Joint` (**1,754**) vs. `KG` (**3,564**); live uncached Qwen3-0.6B certifies **36/36** campaigns in median **24** evals | `v15_worf`, `v18_adapt`, `v11_2` |
| §3.4, Fig. 2a–c/f–g; Apps. I, L (Table 63) | **Localized & Distribution-Free Certification:** `Summed Tails` cuts cost **6×–160×** under matched GP (`0–2%` conditional error); model-independent **`DF-LCV-SE`** achieves **0 observed false certificates** across all measured cohorts while cutting restricted mean cost vs. `DF-OS` (**1.49×** Synth, **1.65×** GB1, **3.33×** TmTrpB, **2.35×** WorFBench; **4.93×–8.14×** vs. **11.19×–19.10×** relative to the uncapped fixed-action KL verification reference, with `88.7%–97.4%` outsider share); online `LOO-Spike` calibration tames TmTrpB errors to $\le 4.8\%$ while exposing unvisited-peak limits | `v23_loc`, `v32_dflcv`, `v33_pareto`, `v37_dflb`, `v38_loocal` |
| §3.5, Fig. 2h–i; App. M | **Growing Implicit DAGs & Policy-Independent SameGame Certification:** **35 vs. 2,071** expansions at depth 12 ($O(1)$ vs. $\Omega(2^D)$) at identical mean measurement cost; **4.80×** fewer assays on a calibrated 10-site synthetic protein landscape ($|Z^*|=2.41\times 10^9$); **450-board matched-trajectory SameGame ablation (`v40`, `0/827,468` dominance violations, `1,033/1,033` BFS checks, `0/4,050` FC):** switching only the monitor (`Marg.-DAG -> Joint-DAG`) raises root certification from **36.4%–43.6%** to **76.2%–76.7%** pooled (`2.40×–2.61×`) across `PW-UCT`, `Best-First B&B`, and `Growing CD-Joint`, and by **+34.0 to +42.3 pp (2.47×–2.72×)** on the 300 disjoint held-out boards | `v16_*`, `v19_jcost`, `v20_real`, `v40_sgcert`, `v34_icomp`, `v36_sinter` |
| Apps. Q–S | **Compute & Scope Boundaries:** Native C++17 B&B gives **31×–82×** end-to-end speedup; zero-shared-code oracle audit passes **5/5** checks; adversarial MIN–MAX opposing-mixture certification yields up to **169×** speedup (`0/18,795` FC) | `v10_1`, `v11_3`, `v28_minmax` |

---

## Repository Structure & Reproducing the Paper

```text
dag-cert/
├── dagcert/                     # Installable Python library (v2.0.0) + bundled benchmarks + C++17 kernels
├── examples/                    # 5 fast standalone tutorials covering all 4 pillars
├── experiment/
│   ├── run_all.py               # Unified CLI: list | verify | test | summaries | figures | benchmark
│   ├── cross_domain/            # 8 cross-domain suites (v17, v17b, v18, v23, v32, v33, v37, v38)
│   ├── simulated/               # 41 simulated, growing-DAG, SameGame & passive-UCT v1 suites
│   ├── protein_engineering/     # 14 measured GB1 & TmTrpB suites + dataset builders
│   ├── agentic_workflows/       # 6 WorFBench & live Qwen3-0.6B suites + dataset builders
│   └── plots/                   # Unified ICLR figure generator (plot_manuscript_figures.py + paper_style.py)
├── figures/                     # All 34 finalized manuscript PDFs (+ PNG previews of main Figs. 1–2)
├── results/                     # SHA-256-verified experimental archives (passive-UCT v1 + 76 suites)
├── reference/tables/            # Frozen passive-UCT v1 reference tables (SHA-256 verified)
├── manuscript/                  # Finalized 257-page PDF & LaTeX source (dag_cert_manuscript.{pdf,tex})
├── lean/                        # Lean 4 formalization of the manuscript theorems (see lean/README.md)
├── scripts/fetch_data.py        # Offline dataset checker / upstream fetcher (FLIP GB1, Zenodo TrpB, WorFBench)
└── tests/                       # 147 automated unit, API, C++17 parity, and CVXPY/Clarabel oracle tests
```

### Fast Offline Verification (~3 minutes, CPU only)

```bash
# 1. Check bundled datasets, optional Hugging Face cache, and C++17 compiler
python scripts/fetch_data.py --check

# 2. Cryptographically verify SHA-256 manifests and scripts for ALL 76 suites + passive-UCT v1
python experiment/run_all.py verify

# 3. Run all 147 unit, API, C++17 parity, and CVXPY/Clarabel oracle tests
python experiment/run_all.py test

# 4. Regenerate all 31 data-driven manuscript figures directly from verified results/
python experiment/run_all.py figures
```

### Running Individual Suites

```bash
# List all 76 suites grouped across cross_domain, simulated, protein_engineering, agentic_workflows
python experiment/run_all.py list

# Non-destructive smoke tests (writes strictly to OS tempdir, never modifies results/)
python experiment/run_all.py benchmark --only v40_sgcert --smoke
python experiment/run_all.py benchmark --only v39_gb1lma --smoke
python experiment/run_all.py benchmark --only v32_dflcv  --smoke

# Re-run any suite in full or regenerate its summary tables
python experiment/run_all.py summaries --only v14
python experiment/run_all.py benchmark --domain cross_domain --only v37_dflb
```

- **Reproducing Manuscript Results:** See [`REPRODUCIBILITY.md`](https://github.com/AI-MathPhys/dag-cert/blob/main/REPRODUCIBILITY.md) for the complete figure-by-figure and suite-by-suite mapping across all 34 figures, 108 tables, and Appendices A–S.
- **Lean 4 Formalization:** Complete machine-checked proofs and standalone Mathlib extensions live in [`lean/`](https://github.com/AI-MathPhys/dag-cert/blob/main/lean/README.md).

---

## Citation

If you use `dagcert` or reproduce results from this repository, please cite the preprint (and optionally the archived software release):

```bibtex
@misc{pelissier2026dagcert,
  title     = {Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs},
  author    = {P{\'e}lissier, Aur{\'e}lien},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24672266},
  url       = {https://doi.org/10.5281/zenodo.24672266}
}

@software{pelissier2026dagcert_software,
  title     = {Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs (dagcert v2.0.0)},
  author    = {P{\'e}lissier, Aur{\'e}lien},
  version   = {v2.0.0},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24672341},
  url       = {https://doi.org/10.5281/zenodo.24672341}
}
```

## License

Released under the [MIT License](LICENSE).
