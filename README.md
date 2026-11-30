# Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs (`dagcert`)

[![PyPI](https://img.shields.io/pypi/v/dagcert.svg)](https://pypi.org/project/dagcert/)
[![CI](https://github.com/AI-MathPhys/dag-cert/actions/workflows/ci.yml/badge.svg)](https://github.com/AI-MathPhys/dag-cert/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/AI-MathPhys/dag-cert/blob/main/LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://github.com/AI-MathPhys/dag-cert/blob/main/pyproject.toml)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF-red.svg)](https://github.com/AI-MathPhys/dag-cert/blob/main/manuscript/dag_cert_manuscript.pdf)
[![Lean 4](https://img.shields.io/badge/Formalization-Lean%204-purple.svg)](https://github.com/AI-MathPhys/dag-cert/tree/main/lean/)

Installable Python library (`dagcert`), full experimental suite (`experiment/`), bundled benchmark datasets, SHA-256-verified run archives (`results/`), Lean 4 formalizations (`lean/`), and complete reproduction scripts for **Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs**.

- **Manuscript:** [`manuscript/dag_cert_manuscript.pdf`](https://github.com/AI-MathPhys/dag-cert/blob/main/manuscript/dag_cert_manuscript.pdf) (LaTeX source: [`manuscript/dag_cert_manuscript.tex`](https://github.com/AI-MathPhys/dag-cert/blob/main/manuscript/dag_cert_manuscript.tex))
- **Artifact-to-paper map:** [`REPRODUCIBILITY.md`](https://github.com/AI-MathPhys/dag-cert/blob/main/REPRODUCIBILITY.md) maps every table and figure (including the expanded 1,000-campaign seven-method cross-domain benchmarks) to its archived logs and reproduction command — **100% coverage with zero missing experiments**.
- **Formal mathematics:** [`lean/`](https://github.com/AI-MathPhys/dag-cert/tree/main/lean/) contains a Lean 4 formalization of all 149 numbered results of the paper (130 proved as written, 11 proved in corrected form, 7 partial, 0 open; see [`lean/README.md`](https://github.com/AI-MathPhys/dag-cert/blob/main/lean/README.md)). Supplementary extensions (`MA-CD-Joint`, Terminal-Only Production Mixture Separation, Growing Implicit Search DAGs, Intrinsic Contrast-Space Completeness, Symbolic Exchange & Structural Intersections, Decision-Local Bayesian/LOO-Calibrated & Distribution-Free Certification + Exact Nonparametric Lower Bounds, Search-Policy-Independent Implicit SameGame Certification & Expanded GB1 Fresh-Dual Adaptive LMA-CD, Nuisance-Aware Inference & Adversarial MIN–MAX Search) are formalized as well (audit in [`lean/AUDIT_ROUND3.md`](https://github.com/AI-MathPhys/dag-cert/blob/main/lean/AUDIT_ROUND3.md)) and are also covered by automated numerical-oracle/unit tests (`tests/test_v17_margin_aware_cd_joint.py`, `tests/test_v16_growing_dag.py`, `tests/test_v23_to_v29_final_cycle.py`, `tests/test_v30_v31_completeness_and_symbolic.py`, `tests/test_v32_to_v36_final_strengthening.py`, `tests/test_v37_v38_surgical_strengthening.py`, `tests/test_v39_v40_gb1_and_samegame_ablation.py`).

<p align="center">
  <img src="https://raw.githubusercontent.com/AI-MathPhys/dag-cert/main/figures/fig1_concept_overview.png" width="94%" alt="Shared outcomes change what can invalidate a root decision"/>
</p>

*Shared outcomes change what can invalidate a root decision: a terminal that the chosen action can still reach cannot count against it, so only excluded outcomes matter.*

---

## Overview

In sequential decision-making, an initial commitment can be certified as $\varepsilon$-optimal long before its best full continuation is known. Many real search spaces — combinatorial protein design, agentic workflow configuration, routing, and puzzle lookahead — are **directed acyclic graphs (DAGs)** in which different action sequences reach overlapping terminal sets, and evidence about terminal outcomes is **statistically correlated**.

**Joint Root Certification** directly certifies that a root action $a$ retains access to an $\varepsilon$-optimal terminal outcome:

> A commitment can be invalidated only by an *excluded* terminal $z \notin S(a)$ that beats *every retained continuation* $y \in S(a)$ by more than $\varepsilon$ under the *same* plausible environment.

Key methodological contributions implemented in `dagcert`:

1. **Structural sharing (exact outside-support regret):** Evaluating all outcomes under a single common environment cancels shared continuations, replacing loose marginal action-value bounds with exact outside-vs-inside certificates.
2. **Statistical sharing (sparse ellipsoidal dual & CD-Joint):** Under correlated Gaussian or fixed-feature uncertainty sets, worst-case decision regret admits an exact sparse conic dual (supported on at most $d+1$ inside witnesses). **CD-Joint** (Contrast-Directed Joint acquisition) targets the variance of the active outside–inside contrast, exploiting even low-valued but informative off-witness proxies while safeguarding against inside-witness stalling.
3. **Stopping-regime awareness:** The library supports matched Bayesian joint credible ellipsoids (with exact contrast rank $r = \operatorname{rank}(\text{contrast } \Sigma)$ and radius $\sqrt{\chi^2_{r,1-\delta}}$), direct posterior-risk stopping, anytime-valid fixed-feature ellipsoids, unknown-variance sparse-refresh tracking (V34) with native C++17 outward-certified branch-and-bound, calibrated EB+LOO GP stopping, and formal distribution-free (Hoeffding / Empirical Bernstein) confidence boxes.

---

## Installation & Python Library Quickstart

Requires Python 3.10 or newer. The core library depends only on NumPy and SciPy.

### 1. Install `dagcert`

```bash
pip install dagcert
```

Optional extras:

```bash
pip install "dagcert[audit]"         # CVXPY/Clarabel reference solvers (solver="cvxpy_socp") and oracle audits
pip install "dagcert[experiments]"   # matplotlib, pandas, requests, networkx: paper experiments and figures
pip install "dagcert[llm]"           # PyTorch / Transformers for the live Qwen3-0.6B workflow suites
pip install "dagcert[all]"           # everything, plus pytest, build and twine
```

To reproduce the paper, install from source instead:

```bash
git clone https://github.com/AI-MathPhys/dag-cert.git
cd dag-cert
python -m venv .venv
source .venv/bin/activate            # Windows PowerShell: .\.venv\Scripts\Activate.ps1
python -m pip install -e ".[dev,audit,experiments]"
```

> **Native C++17 accelerators (optional):** when `$CXX`, `g++` or `clang++` is available, `dagcert` compiles its four `-O3` C++17 kernels on first use and caches the shared libraries in the system temporary directory (exact correlated KG, outward-certified branch-and-bound for unknown-variance tracking, graph-maintenance kernels, and SameGame playouts). Exact correlated KG falls back to a pure-Python implementation with identical results; the other three are research accelerators that require a compiler, and their tests are skipped when none is found.

### 2. Minimal Library Usage

```python
import numpy as np
from dagcert import (
    SearchDAG,
    certify_root_action,
    exact_rectangular_regret,
)

# 1. Exact shared-support rectangular certificate (Figure 1b)
# Root action 0 reaches {0, 1}; root action 1 reaches {1, 2}. Shared terminal 1 cancels!
dag = SearchDAG.from_supports([{0, 1}, {1, 2}])
lo = np.array([0.72, 0.40, 0.30])
hi = np.array([0.80, 0.95, 0.55])
best_a, min_reg, regrets = exact_rectangular_regret(dag, lo, hi)
print(f"Best root action: {best_a}, exact regrets: {regrets.tolist()}")
# -> Best root action: 0, exact regrets: [0.0, 0.4]

# 2. Decision-aware Bayesian experimental design (CD-Joint vs. GP-OS vs. Correlated KG)
rng = np.random.default_rng(7)
dag = SearchDAG.from_supports([{0, 1, 2, 3}, {2, 3, 4, 5}, {4, 5, 6, 7}])
features = rng.normal(size=(8, 4))
kernel = features @ features.T + 0.05 * np.eye(8)
true_means = np.array([0.78, 0.72, 0.55, 0.50, 0.48, 0.42, 0.40, 0.35])

for policy in ("cd_joint", "gp_os", "kg"):
    noise = np.random.default_rng(123)
    res = certify_root_action(
        dag=dag,
        observe_fn=lambda z, r=noise: float(true_means[z] + r.normal(0.0, 0.15)),
        kernel=kernel,
        prior_mean=0.5,
        obs_std=0.15,
        policy=policy,
        stopping="credible_ellipsoid",   # rank-corrected sqrt(chi2_{r, 1-delta})
        epsilon=0.03,
        delta=0.05,
        max_evals=500,
    )
    print(f"{policy:9s} | certified={res.certified} | action={res.action} | evals={res.steps}")
```

### 3. Library Architecture (`dagcert/`)

| Module | Paper Concepts | Key Public Exports |
|---|---|---|
| [`dagcert/graph.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/graph.py) | Finite all-MAX search DAG, shared root supports, support overlap | `SearchDAG` (`.from_supports`, `.root_supports`, `.root_regrets`, `.support_overlap_matrix`), `DAG`, `Problem`, `SupportStructure` |
| [`dagcert/certificates.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/certificates.py) | Exact rectangular regret, conic ellipsoidal dual, dual witness covers, bounded residuals | `exact_rectangular_regret`, `JointEllipsoidCertifier`, `check_ellipsoid_stopping`, `DualWitnessCovers`, `CanonicalIntervals`, `NestedIntervals`, `RobustAwareJointCertifier` |
| [`dagcert/posteriors.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/posteriors.py) | Conjugate Gaussian posterior, contrast rank $r$, $\sqrt{\chi^2_{r,1-\delta}}$, valid anytime posterior-risk MC | `SharedGaussianPosterior`, `contrast_rank_of_kernel`, `chi2_credible_beta`, `contrast_ellipsoid_coverage`, `eval_direct_posterior_risk_valid` |
| [`dagcert/acquisition.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/acquisition.py) | Decision-aware BED & BO baselines under matched posteriors | `certify_root_action`, `MatchedModelBEDSession`, `CDJointPolicy`, `CorrelatedKGPolicy`, `GPOSPolicy`, `BayesianVOIPolicy`, `GPUCBPolicy`, `GPTSPolicy`, `NoisyGPEIPolicy` |
| [`dagcert/margin_aware.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/margin_aware.py) | Margin-Aware & Linearized Margin-Aware CD-Joint (`MA-CD-Joint`, `LMA-CD-Joint`; App. M) | `select_margin_aware_query`, `select_linearized_margin_aware_query`, `compute_exact_standardized_margin` |
| [`dagcert/adaptive_ma.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/adaptive_ma.py) | Smooth Log-Sum-Exp margin & accumulated-progress $\gamma$-credit gate (`Adaptive LMA-CD`, `Adaptive Smooth MA`; App. M) | `AdaptiveProgressState`, `select_adaptive_ma_query`, `smooth_logsumexp_margin`, `smooth_ma_quadrature_expected` |
| [`dagcert/mixture_sparsity.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/mixture_sparsity.py) | $k$-sparse conic witness mixtures, `Adaptive-k` CD-Joint & Maurey bound audit (App. M) | `solve_k_sparse_challenger`, `compute_maurey_witness_variance`, `select_k_sparse_cd_joint_arm` |
| [`dagcert/growing.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/growing.py) | Growing Implicit Search DAGs: canonical prefix-DAGs, sound box/group-sparse envelopes, split-envelope conic dual & *Growing CD-Joint* (App. N) | `ImplicitDAG`, `GrowingPrefixDAG`, `SubtreeEnvelope`, `GrowingEllipsoidCertifier`, `run_growing_campaign` |
| [`dagcert/joint_cost_growing.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/joint_cost_growing.py) | Zero-peek unified `Joint-Cost CD-Joint` (no fixed $\eta$) & hybrid Empirical-Bernstein / martingale safeguarded growing certifier (App. N) | `JointCostGrowingResult`, `run_joint_cost_growing_campaign`, `run_hybrid_growing_campaign` |
| [`dagcert/lipschitz_growing.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/lipschitz_growing.py) | Local Lipschitz residual propagation on implicit growing DAGs & exact finite-catalog occupation-flow LP oracle (App. N) | `ImplicitSpatialGridDAG`, `run_lipschitz_growing_campaign`, `FiniteCatalogProblem`, `solve_exact_finite_catalog_discovery_lp`, `build_address_box_catalog` |
| [`dagcert/symbolic_exchange.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/symbolic_exchange.py) | Observable information-floor completeness guard, exact `Fraction` V12 reserve verifier, joint $(\theta,b)$ residual-flow LP & dual-certified fractional capacity exchange (App. N.13) | `compute_observable_info_floor`, `run_v12_exact_rational_checkpoint`, `BV10AbsorbingTreeDAG`, `BV11RetentionStallTreeDAG`, `check_partial_identification`, `solve_joint_residual_flow_lp`, `ResourceConstrainedCommutingDAG`, `solve_fractional_capacity_envelope_lp`, `certify_commuting_cell_exchange` |
| [`dagcert/localized_cert.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/localized_cert.py) | Decision-local Gaussian summed-tail stopping, online LOO / EB+LOO & positive-spike-guarded calibration (`v38`), homogeneous-QP witness solver, tail-coupled LMA-CD, action-local IUT & projected-score/Schur nuisance inference | `SummedTailCertifier`, `solve_margin_optimal_qp`, `check_summed_tail_stopping`, `compute_gp_loo_diagnostics`, `select_eb_kernel_and_loo_posterior`, `check_calibrated_summed_tail_stopping`, `select_tail_coupled_adaptive_lma_query`, `check_action_local_iut`, `DecisionNuisanceState`, `select_nuisance_aware_query` |
| [`dagcert/df_localized_validation.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/df_localized_validation.py) | Distribution-Free Localized Contrast Validation (`DF-LCV` & Multi-Epoch Survivor-Elimination `DF-LCV-SE`) & exact nonparametric $[0,1]$ Honda–Takemura $\mathrm{KL}_{\inf}$ / Bernoulli lower bounds (`v37`) | `DFLCVResult`, `DFLowerBoundResult`, `dual_bernoulli_psi_upper`, `weighted_hoeffding_upper`, `weighted_emp_bernstein_upper`, `linear_tilt_kl_evalue`, `plan_validation_block`, `run_df_lcv_campaign`, `kl_inf_nonparam_up`, `solve_df_characteristic_time`, `compute_exact_df_lower_bounds` |
| [`dagcert/intrinsic_contrast.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/intrinsic_contrast.py) | Unified Program B + Program E revealed contrast-space information floor, residual nuisance leverage & ambient-dimension-free complexity (App. N.14) | `RevealedContrastSubspace`, `compute_contrast_space_info_floor`, `IntrinsicContrastInstance`, `build_intrinsic_contrast_instance`, `run_intrinsic_contrast_campaign` |
| [`dagcert/structural_intersection.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/structural_intersection.py) | Verified outward-safe MVN orthant upper bounds & matched growing-DAG structural intersection posterior-risk certificates (App. N.15) | `verified_mvn_orthant_upper`, `certify_commuting_cell_posterior_risk`, `exact_enumerated_posterior_risk`, `run_structural_intersection_growing_campaign`, `run_matched_growing_certificates_campaign` |
| [`dagcert/minmax_cert.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/minmax_cert.py) | Adversarial alternating MIN–MAX DAG certification: winning–blocking cancellation, opposing-mixture conic dual ($r+2$ sparsity), exact planar $1+2M(M-1)$ surd oracle & sound poly-time relaxation (App. O) | `MinMaxDAG`, `certify_minmax_action`, `solve_opposing_mixture_conic`, `prune_opposing_mixture_fiber`, `solve_exact_planar_minmax_ellipsoid`, `select_minmax_arm` |
| [`dagcert/tracking.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/tracking.py) | Optimal information tracking ($T_*^\varepsilon$), unknown-variance sparse V34 tracker | `RegularizedInfoTrackerSession`, `run_v34_tracker`, `CppV34BnBRunner`, `compute_characteristic_rate`, `solve_action_design_certified` |
| [`dagcert/search.py`](https://github.com/AI-MathPhys/dag-cert/blob/main/dagcert/search.py) | Passive trajectory-coupled UCT/PUCT certification monitors | `TrajectoryCoupledUCT`, `RootPUCT`, `RecursivePUCT`, `CertifiedSearchSession`, `CppKernelRunner` |
| [`dagcert/benchmarks/`](https://github.com/AI-MathPhys/dag-cert/tree/main/dagcert/benchmarks/) | Bundled synthetic, GB1/TmTrpB protein, WorFBench workflow & SameGame DAG loaders | `OverlapCorrelationDAGProblem`, `OffWitnessProxyDAGProblem`, `GB1MutationCampaignProblem`, `TrpBMutationCampaignProblem`, `WorFBenchWorkflowProblem`, `load_standard_samegame_boards` |
| [`dagcert/_native/`](https://github.com/AI-MathPhys/dag-cert/tree/main/dagcert/_native/) | Optional auto-compiled `-O3` C++17 accelerators | `_cpp_v12_kg.cpp`, `_cpp_v17_ma.cpp`, `_cpp_v34_bnb.cpp`, `_cpp_kernels.cpp`, `_cpp_samegame.cpp` |

Standalone runnable library examples live in [`examples/`](https://github.com/AI-MathPhys/dag-cert/tree/main/examples/):

```bash
python examples/quickstart_cd_joint.py   # Fig. 1b + CD-Joint vs. GP-OS vs. KG + distribution-free
python examples/correlated_proxy.py      # Low-valued off-witness proxy allocation (Fig. 2e)
python examples/protein_dag_demo.py      # GB1 combinatorial mutation DAG certification
python examples/certify.py               # Trajectory-coupled passive UCT monitor parity
```

---

## Headline Paper Results (Complete Coverage)

Every main-paper and appendix result is backed by executable code in `experiment/` and SHA-256-verified logs in `results/`.

| Paper Location | Finding | Domain & Suite |
|---|---|---|
| §2.3, Table 1 | Lazy conic certificate updates scale from $0.70\text{ ms}$ ($M=64$) to $25.7\text{ ms}$ ($M=4{,}096$) | `simulated` (`e6`) |
| §3.1, Table 3; App. G.1 | Matched-model $M=64, K=8$ factorial: CD-Joint needs **$2{,}358$** vs. Correlated KG **$5{,}056$** ($2.14\times$; expanded 1,000-run 7-method cohort: **$2{,}336$** vs. **$4{,}953$**, $2.12\times$, and **$1.18\times$** vs. GP-Root-Info in Cond. D; omitting the $\varepsilon/2$ safeguard drops cert. **$100\%\to 45.7\%$**); **$1.85\times$** vs. KG & **$1.16\times$** vs. GP-Root-Info under $d=8$ anytime-valid frequentist stopping | `simulated` (`v12`, `v15_synth`) |
| §3.1, Fig. 2d, Table 10 | Exact outside-support stopping needs **$0.054\times$** the queries of marginal stopping at $M=256$, overlap $.88$ (**$18.4\times$**) | `simulated` (`exp1`) |
| §3.1, Fig. 2e, Tables 11 & 13 | CD-Joint routes **$76.8\%$** of queries to a low-valued proxy vs. **$0.6\%$** for direct-witness sampling; up to **$48.5\times$** lower median cost | `simulated` (`e0`, `v8_3`) |
| §3.2, Fig. 2f–h, Table 4; App. H | Paired GB1 & TmTrpB campaigns under rank-corrected $\sqrt{\chi^2_{r,.95}}$ ellipsoid: original 410-campaign cohort CD-Joint **$17{,}678$** [70%] / **$3{,}629$** [100%] vs. KG **$25{,}000^*$** [0%] / **$9{,}337$** [85.7%]; expanded 2,050-campaign 7-method cohort (50 GB1 templates $\times 20$; 21 TmTrpB $\times 50$) confirms GP-UCB/TS/EI at **0%** and CD-Joint beating KG (**$2.58\times$** on TmTrpB), GP-OS, and GP-Root-Info under both paired and hierarchical CIs | `protein_engineering` (`v14`, `v13`, `v15_prot`) |
| §3.2, Table 27 | Empirical-Bayes protein audit: simultaneous terminal coverage $91.5\%$ / $82.9\%$, yet **$100\%$** root-regret-bound coverage across 410 campaigns | `protein_engineering` (`v11_1`) |
| §3.3, Table 5 (offline); App. I | WorFBench offline ($3^4=81$ workflows): DF-OS certifies **$100\%$** in **$1{,}937$** median evals ($0.95\text{ M}$ tokens) vs. Flat-LUCB **$8{,}486$** ($4.78\text{ M}$ tokens) at $F_1=0.529$; 1,000-campaign 7-method matched Gaussian benchmark cuts evals vs. KG (**$3{,}564$**, $1.86\text{ M}$ tok) to **$1{,}754$** (CD-Joint, **$2.03\times$**) and **$1{,}012$/$1{,}014$** (GP-OS/GP-Root-Info, **$3.52\times$**, $0.57\text{ M}$ tok) at $F_1=0.5287$ | `agentic_workflows` (`exp12`, `v15_worf`) |
| §3.3, Table 5 (live), Table 37, Fig. 9 | 36 fresh uncached Qwen3-0.6B campaigns across 4 domains: formal DF stops **$0/36$** by 60 evals; model-based EB+LOO certifies **$36/36$** in median **$24$** evals (**$14{,}291$** tokens, held-out $F_1 = 0.4717$) | `agentic_workflows` (`v11_2`) |
| App. J.3, Table 43, Fig. 13a | Unknown-variance sparse-refresh + action-local IUT tracker (V34): **$50.4\times$** speedup at $K=64$, rank 2 ($34.0\text{ s} \to 0.675\text{ s}$) | `simulated` (`v9_1`) |
| App. L.5–L.6, Tables 68–69, Fig. 14 | Native C++17 outward-certified B&B achieves **$31$–$82\times$** end-to-end speedup; zero-shared-code independent numerical-oracle audit passes **$5/5$** checks | `simulated` (`v10_1`, `v11_3`) |
| App. M, `supp_margin_aware_cd_joint.pdf`, `supp_adaptive_and_mixtures.pdf`, `supp_nuisance_and_mixture_separation.pdf`, `supp_intrinsic_contrast_and_prod_sep.pdf` | Margin-Aware, Linearized (`v17`/`v17b`), Adaptive Progress-Gated (`v18`, $24{,}210$ runs), Conic Mixture-Sparsity (`v21`, $4{,}320$ runs), Proxy-Enabled Separation (`v29`, $6{,}600$ runs) & **Terminal-Only Production Safeguarded Separation (`v35`, $6{,}240$ runs, `0` FC)**: unmodified production safeguarded `CD-Joint` achieves **$201\times$** (Family 1, $R{=}128$) and **$293\times$** (fixed-$\varepsilon{=}0.25$ Family 2, $m{=}256$) separation with zero proxies, and a 1-line confidence-gated safeguard eliminates the Gaussian sticky-safeguard trap (**$133\times$** mean separation while preserving `98.3%` wrong-root rescue) | `simulated` (`v17_*`, `v17b_*`, `v18_adapt`, `v21_mix`, `v29_mixsep`, `v35_prodsep`) |
| App. N, `supp_growing_dag_benchmarks.pdf`, `supp_growing_real_and_stress.pdf`, `supp_joint_cost_and_robustness.pdf`, `supp_real_implicit_search.pdf`, `supp_lipschitz_and_discovery_oracle.pdf`, `supp_completeness_and_symbolic_exchange.pdf`, `supp_intrinsic_contrast_and_prod_sep.pdf` | Growing Implicit Search DAGs (`v16`–`v36`, $>95{,}000$ runs): $O(D)$ vs. $\Omega(2^D)$ separation (**$57.6\times$**), 10-site proteins to **$|Z^*|=2.41\times 10^9$** (**$4.80\times$** vs. Best-Leaf), zero-peek **`Joint-Cost CD-Joint`** (**$3.32$–$4.19\times$**), **150 SameGame endgames** (`0/750` FC), full **GB1/TmTrpB** lazy audit (`0/660` FC), Local Lipschitz (`v25`), Exact LP Discovery Oracle (`v26`, **$1.287\times C_{\mathrm{LP}}^*$**), Observable Info-Floor Guard (`v30`, `0` FC), Dual-Certified Fractional Capacity Exchange (`v31`, **$5.41\times$** / **$10.07\times$** joint LP), **Unified Intrinsic Contrast-Space Complexity (`v34`, $10{,}880$ runs, `0` FC: strictly $d$-invariant across $d=8\to 512$ vs. `0%` full-$d$ cert; direct contrast guard isolation **$2.19\times$/$1.97\times$** under identical $\beta_t^{\mathrm{loc}}$)**, and **Structural Intersection Growing-DAG Certificates (`v36`, $5{,}900$ rows, `0/2,500` conservative FC, `100.0%` verified soundness: `Scalar ST` cuts evals **$2.02$–$4.26\times$**, fast $M{=}2$ Gauss–Legendre shaves another `5%–7.5%` in `<0.03s`, while $M\ge 4$ reaches **$99.5\times$** isolated cell tightness)** | `simulated` (`v16_scale`, `v16_fs`, `v19_jcost`, `v22_rob`, `v25_lip`, `v26_lp`, `v30_guard`, `v31_symex`, `v34_intrinsic`, `v36_structint`), `protein_engineering` (`v16_prot`, `v16_real_prot`, `v20_real`), `agentic_workflows` (`v16_mve`) |
| App. D–E, L, O; `supp_localized_stopping_and_proteins.pdf`, `supp_nuisance_and_mixture_separation.pdf`, `supp_minmax_certification.pdf`, `supp_df_localized_validation.pdf`, `supp_unified_pareto_reliability.pdf`, `supp_df_lower_bound_and_loo_calib.pdf` | Decision-Local Bayesian, LOO-Calibrated & Distribution-Free Certification, Exact Nonparametric Lower Bounds, Unified Pareto Comparison, Nuisance-Aware Inference & Adversarial MIN–MAX (`v23`, `v24`, `v27`, `v28`, `v32`, `v33`, `v37`, `v38`; $>150{,}000$ rows): **`Summed Tails`** (`6`–$160\times$, `v23`/`v24`); **`Schur-Hybrid CD`** (`v27`, `0/14,400` FC); **`Exact Opposing-Mixture`** MIN–MAX (**$169\times$**, `v28`, `0/18,795` FC); **`DF-LCV-SE`** (`v32`, $9{,}500$ runs, `0/6,800` real FC, **$1.37$–$3.36\times$** vs. `DF-OS`); **Exact Nonparametric $[0,1]$ Honda–Takemura Lower Bounds (`v37`, all 71 unique templates, duality gap $\le 0.048\%$**: $T_{\mathrm{ver,NP}}^* = 159$–$1{,}801$, $89\%$–$97\%$ outsider-only, proving `DF-LCV-SE` sits within **$4.9\times$–$8.1\times$** vs. `DF-OS` $11.2\times$–$19.1\times$); **Unified Accuracy–Cost–Reliability (`v33`, $42{,}218$ rows)**; and **Online LOO-Calibrated `Summed Tails` (`v38`, $13{,}904$ rows**: `LOO-Spike` brings all 4 TmTrpB acquisitions $\le 4.8\%$ error with $3\times$ fewer FCs and $<1.2\%$ WorFBench overhead, while exposing unvisited spikes & GB1 $\varepsilon{=}0.010$ peak-shrinkage bias) | `simulated` (`v23_loc`, `v27_nuis`, `v28_minmax`), `protein_engineering` (`v24_protloc`, `v32_dflcv`, `v33_pareto`, `v37_dflb`, `v38_loocal`) |

| App. C.8, G.11, J.3; `supp_gb1_adaptive_lma_and_8method_curves.pdf`, `supp_samegame_policy_indep_cert.pdf` | **50-Template GB1 Fresh-Dual `Adaptive LMA-CD` (`v39`, $1{,}000$ campaigns / $3{,}000$ rows, `0/1,000` ellipsoid FC):** reconciles `v24` cached duals and completes the 8-method ellipsoidal $F_{\mathrm{cert}}(b)$ curves across all 4 domains (`Summed Tails`: **$930.7$** assays / `4.00%` error, **$1.33\times$** vs. `v24` cached and **$2.42\times$** vs. `CD-Joint`; Full Ellipsoid: `23,902` vs. `24,073` cached, `CD-Joint` leads at `23,314` / `19.4%`); and **Search-Policy-Independent Matched-Trajectory SameGame Ablation (`v40`, $450$ boards = $150$ `v20` + $300$ strictly disjoint confirmation, $4{,}050$ runs, `0/827,468` dominance violations, `1,033/1,033` BFS checks, `0/4,050` FC, `0/4,050` unsound bounds):** switching only the monitor (`Marg.-DAG -> Joint-DAG`) on identical trajectories lifts held-out certification by **+37.3 pp / $2.59\times$** (`PW-UCT`), **+34.0 pp / $2.47\times$** (`B&B`), and **+42.3 pp / $2.72\times$** (`Growing CD-Joint`), reaching **$6.34\times$–$10.66\times$** in overlap quartile $Q_4$ while canonical merging alone contributes only `+1.3`–`+2.3 pp` | `protein_engineering` (`v39_gb1lma`), `simulated` (`v40_sgcert`) |

---

## Reproducing the Paper (`experiment/`)

All experiments rely directly on the installed `dagcert` package and are organized into three domain folders mirroring Section 3 of the paper, plus cross-domain `exp_v17_margin_aware.py`, unified plotting (`experiment/plots/`), and CLI (`experiment/run_all.py`):

- [`experiment/simulated/`](https://github.com/AI-MathPhys/dag-cert/tree/main/experiment/simulated/) — Section 3.1 + Appendices G, J, L, M, N, O (41 suites + `passive_uct/` v1 archive)
- [`experiment/protein_engineering/`](https://github.com/AI-MathPhys/dag-cert/tree/main/experiment/protein_engineering/) — Section 3.2 + Appendices H, N, O (14 GB1 & TmTrpB suites)
- [`experiment/agentic_workflows/`](https://github.com/AI-MathPhys/dag-cert/tree/main/experiment/agentic_workflows/) — Section 3.3 + Appendices I, N (6 WorFBench, live Qwen3-0.6B & 8-stage growing suites)
- [`experiment/plots/`](https://github.com/AI-MathPhys/dag-cert/tree/main/experiment/plots/) — All manuscript data figures (`figures/fig*.pdf`, `figures/supp_*.pdf`) in one shared style, plus detailed suite figures

### Fast Verification (~2 minutes, CPU only, offline)

```bash
# 1. Check bundled datasets, optional Hugging Face cache, and C++17 compiler
python scripts/fetch_data.py --check

# 2. Cryptographically verify SHA-256 manifests for ALL archived suites (v1--v40, zero gaps)
python experiment/run_all.py verify

# 3. Run all unit, parity, library-API, and independent-oracle tests
python experiment/run_all.py test

# 4. Regenerate all 32 manuscript data figures (`figures/fig*.pdf`, `figures/supp_*.pdf`)
python experiment/run_all.py figures
```

### Running Individual Domains or Suites

```bash
# List all 76 suites grouped by domain
python experiment/run_all.py list

# Fast non-destructive smoke tests (writes only to OS tempdir, never modifies results/)
python experiment/run_all.py benchmark --only v12 --smoke
python experiment/run_all.py benchmark --only v14 --smoke
python experiment/run_all.py benchmark --only e4  --smoke

# Re-run a full suite (or regenerate its CSV summaries from archived JSONL logs)
python experiment/run_all.py summaries --only v14
python experiment/run_all.py benchmark --domain protein_engineering --only v14
```

### Paper Section to Suite Key Map

See [`REPRODUCIBILITY.md`](https://github.com/AI-MathPhys/dag-cert/blob/main/REPRODUCIBILITY.md) for the complete table-by-table mapping across Tables 1–69 and Figures 1–14.

| Paper Section | Tables / Figures | Domain | Suite Keys |
|---|---|---|---|
| §2.3, App. L.1 (conic update scaling & break-even) | Tables 1, 57, 58 | `simulated` | `e6`, `v8_4` |
| §3.1, App. G.1, App. L.1 (matched BED vs. KG/VOI/BO & $d=8$ anytime) | Table 3, Tables 7–9, 14, 59; Fig. 3 | `simulated` | `v12` |
| §3.1, App. G.2–G.3 (structural overlap & correlated proxy mechanisms) | Fig. 2d–e, Tables 10–13, 15; Figs. 4–5 | `simulated` | `exp1`, `e0`, `e1`, `e2`, `v8_3` |
| App. G.4–G.5 (DF baselines, witness ablations, SameGame & routing) | Tables 16–23; Figs. 6–7 | `simulated` | `exp5`, `exp6`, `exp8`–`exp11`, `v8_6` |
| §3.2, App. H.1–H.4 (matched GB1 & TmTrpB BED vs. KG & $\chi^2_{r,.95}$ audit) | Fig. 2f–h, Table 4, Tables 24–26; Fig. 8 | `protein_engineering` | `v14`, `v13` |
| §3.2, App. H.5–H.6 (calibration, validity ablation, extended GB1/TmTrpB) | Tables 27–34; Fig. 11 | `protein_engineering` | `v11_1`, `v8_1`, `exp12`–`exp14`, `e3` |
| §3.3, App. I (WorFBench offline & live uncached Qwen3-0.6B workflows) | Table 5, Tables 35–39; Figs. 9, 14c | `agentic_workflows` | `exp12`, `exp13`, `v11_2`, `v10_3`, `v8_5` |
| App. J.1–J.4 (info tracking, unknown variance V34, heteroscedastic bridge) | Tables 40–50; Figs. 10–13, 14b | `simulated` / `protein_engineering` | `v8_2`, `e5`, `v8_1`, `v9_1`–`v9_4`, `v10_2`, `v11_1` |
| App. J.5, L.2–L.4 (passive UCT/PUCT, C++ maintenance kernels, memory) | Tables 51–56, 60–67 | `simulated` | `passive_uct/`, `exp2`–`exp4`, `exp7` |
| App. L.5–L.6 (native C++17 B&B scaling, independent oracle audit) | Tables 68–69; Fig. 14a | `simulated` | `v10_1`, `v11_3` |

---

## External Data & Models (`scripts/fetch_data.py`)

Four compact preprocessed `.npz` archives (`dagcert/benchmarks/data/`, 1.7 MB) and the 20-board SameGame set are bundled in Git so installation, verification, unit tests, and all CPU experiments run offline. Every upstream source can also be downloaded and rebuilt from scratch:

| Dataset / Asset | Upstream Source | Bundled File | Rebuild Command |
|---|---|---|---|
| GB1 (149,361 four-site variants; Wu et al. 2016) | [FLIP](https://github.com/J-SNACKKB/FLIP) | `dagcert/benchmarks/data/gb1_wu2016_measured.npz` | `python scripts/fetch_data.py --proteins` |
| TmTrpB (159,129 four-site variants; Johnston et al. 2024) | [Zenodo 15203754](https://zenodo.org/records/15203754) | `dagcert/benchmarks/data/trpb_johnston2024_measured.npz` | `python scripts/fetch_data.py --proteins` |
| WorFBench raw trajectories (4 domains) | [zjunlp/WorfBench](https://github.com/zjunlp/WorfBench) | cached in `dagcert/benchmarks/data/worfbench_raw/` | `python scripts/fetch_data.py --worfbench-tasks` |
| `Qwen/Qwen3-0.6B` & `Qwen/Qwen3-Embedding-0.6B` | Hugging Face Hub | local Hugging Face cache | `python scripts/fetch_data.py --models` |
| WorFBench $81\times 64$ & $81\times 32$ score matrices | generated from above | `dagcert/benchmarks/data/worfbench_qwen3_*.npz` | `python scripts/fetch_data.py --rebuild-worfbench` |

Pass `--out-dir build/rebuilt_data` to rebuild alongside the bundled files for comparison, or `--all` to fetch everything. After caching models and trajectories, set `HF_HUB_OFFLINE=1` to run live LLM suites offline.

---

## Lean 4 Formalizations (`lean/`)

The [`lean/`](lean/) directory holds a Lean 4 + Mathlib formalization of the paper's numbered results, with no `sorry` and no added axioms. Of the 149 results, 130 are proved as written up to harmless differences, 12 are proved in a corrected form because the printed statement is false or underspecified, 7 are partial (their mathematical content is proved; the remaining clauses are running-time or complexity claims, numerical quadrature, or statements about code), and 0 are open. [`lean/README.md`](lean/README.md) gives, for every result, the Lean theorem names and exactly how the formal statement relates to the manuscript; [`lean/AUDIT_ROUND3.md`](lean/AUDIT_ROUND3.md) records the audit of the 87 results added on 2026-11-29, including the issues found in the manuscript, which has not yet been revised for them. A reviewer index ([`lean/JointRootCert/Manuscript.lean`](lean/JointRootCert/Manuscript.lean) and `Manuscript2`–`Manuscript4`) restates every result under its LaTeX label.

Build with `cd lean && lake exe cache get && lake build` (Lean toolchain pinned in [`lean/lean-toolchain`](lean/lean-toolchain)); `bash lean/scripts/check_axioms.sh` checks the axioms of every indexed theorem.

---

## Repository Structure

```text
dag-cert/
├── dagcert/                         # Installable Python library (`pip install dagcert` / `-e .`)
│   ├── graph.py                     # SearchDAG, SupportStructure, regret & overlap utilities
│   ├── certificates.py              # Rectangular, conic ellipsoidal, witness-cover & DF bounds
│   ├── posteriors.py                # SharedGaussianPosterior, contrast rank, chi2 beta, post.-risk MC
│   ├── acquisition.py               # certify_root_action, CD-Joint, Correlated KG, GP-OS, VOI, BO
│   ├── tracking.py                  # Info-tracking (T_*^eps) & V34 unknown-variance sparse tracker
│   ├── search.py                    # Trajectory-coupled passive UCT & PUCT certification
│   ├── benchmarks/                  # Synthetic, GB1/TmTrpB, WorFBench & SameGame loaders + data/
│   ├── _native/                     # Optional auto-compiled -O3 C++17 accelerators
│   └── _core/                       # Verified low-level numerical engines
├── experiment/                      # Complete paper experiments organized by domain
│   ├── run_all.py                   # Unified CLI: list, verify, test, summaries, figures, benchmark
│   ├── simulated/                   # §3.1 + App. G, J, L (27 suites + passive_uct/ v1 archive)
│   ├── protein_engineering/         # §3.2 + App. H (10 GB1 & TmTrpB suites)
│   ├── agentic_workflows/           # §3.3 + App. I (WorFBench offline & live Qwen3-0.6B suites)
│   └── plots/                       # Generates manuscript Figures 2–14 + detailed suite plots
├── examples/                        # Standalone library quickstart & domain demos
├── tests/                           # 88 unit, parity, library-API & oracle tests (v1--v14)
├── results/                         # SHA-256-verified run archives, CSV summaries & manifests
├── figures/                         # README overview PNG + manuscript Figures 2–14 (vector PDF)
├── scripts/fetch_data.py            # Offline verifier & upstream data/model rebuild utility
├── lean/                            # Lean 4 + Mathlib formal proofs (status in lean/README.md)
├── manuscript/                      # Paper PDF & LaTeX source
├── reference/tables/                # Reference LaTeX tables for passive UCT archive
├── .github/workflows/               # CI (Linux and macOS) and PyPI release on version tags
├── pyproject.toml                   # Package metadata and optional extras
├── CITATION.cff                     # Machine-readable citation metadata
└── REPRODUCIBILITY.md               # Complete Table 1--69 & Figure 1--14 artifact map
```

---

## Statistical Scope & Notes

- **Validity depends on the stopping model.** Bounded-observation Hoeffding and Empirical Bernstein boxes are distribution-free; fixed-feature ellipsoids and unknown-variance nuisance-KL e-processes provide anytime frequentist coverage under their respective parametric assumptions; bounded-residual ellipsoids require a misspecification bound $|b|\le\xi$; Bayesian credible ellipsoids, direct posterior risk, and EB+LOO stopping are model-based and do not inherit distribution-free validity (Table 2 and Appendix C).
- **Protein & live-LLM experiments.** Protein benchmarks simulate noisy assays against published measured GB1 and TmTrpB landscapes (no new wet-lab experiments). Live workflow suites execute fresh, uncached `Qwen3-0.6B` inference on task pools strictly disjoint from calibration.
- **Determinism vs. timing.** Statistical trajectories, operation counts, and SHA-256 manifests are deterministic; wall-clock times and wall-capped rates depend on host hardware.

---

## Citation

If you use `dagcert` or this codebase in your research, please cite the accompanying manuscript (see also [`CITATION.cff`](https://github.com/AI-MathPhys/dag-cert/blob/main/CITATION.cff)):

```bibtex
@misc{pelissier2026dagcert,
  title  = {Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs},
  author = {P{\'e}lissier, Aur{\'e}lien},
  year   = {2026},
  url    = {https://github.com/AI-MathPhys/dag-cert}
}
```
