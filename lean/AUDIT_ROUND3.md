# Audit round 3 (2026-11-29): the 87 new manuscript results

> **Note (2026-11-30):** This file preserves the historical Round-3 audit log against the 2026-11-29 working draft. All mathematical corrections and implicit hypotheses catalogued in Sections 3, 5.3, and 6.3 were incorporated into the finalized 257-page manuscript (`manuscript/dag_cert_manuscript.{tex,pdf}`, Appendices A–S) on 2026-11-30. For the current synchronized status of all 149 results, see [`README.md`](README.md) and [`RESULTS_INDEX.md`](RESULTS_INDEX.md).

Audited against the working copy of `manuscript/dag_cert_manuscript.tex` of 2026-11-29 (149 numbered
results: the 62 indexed in `JointRootCert/Manuscript.lean` plus 87 new ones, one of them an unlabeled
corollary). Ten agents formalised one block each in `JointRootCert/New*.lean`; five independent reviewers
then compared every Lean statement with the manuscript. All eleven new modules build with the library, with
no `sorry`, and every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.

**Old results.** 60 of the 62 statements are unchanged. `thm:bay-main-dual` was reworded only and is still
proved by the existing theorems. `thm:t4-finite-sample` was reworded; its main bound is still
`LiteralF1.t4_finite_sample`, and its new closing clause (a policy retaining a fraction γ of the progress
gets the bound times 1/γ) is proved as `NewMain.t4_gate`.

**Tally for the 87 new results after the first pass** (section 5 gives the current state): 51 as written, 2 as written apart from a remark or a
corner case, 8 conditional, 24 partly, 2 not proved.

Status words: **as written** = every clause, hypotheses no stronger than the text (up to the harmless
differences noted); **partly** = the listed clauses are proved, the rest is in the to-do list below;
**conditional** = proved from hypotheses that are themselves manuscript results not yet proved or not yet
wired in.

## 1. Status of each new result

### Main text (file `NewMain.lean`; each restates appendix results)
| Result | Status | Lean / note |
|---|---|---|
| `prop:main-mixture-separation` | as written | restates `thm:unbounded-mixture-separation` → `NewF4.unbounded_mixture_separation` |
| `prop:main-summed-tails` | as written | restates `thm:summed-tail-qp`(a) → `NewST.summed_tail_posterior`, `summed_tail_stopping`, `summed_tail_stopping_cond` |
| `thm:main-df-lcv` | as written | restates `thm:df-lcv-se-safety` → `NewDF.df_lcv_se_safety` (test validity is a hypothesis in the main text too) |
| `thm:main-gap-exact` | conditional | restates `thm:c13-safe`, `thm:c13-complete`, `thm:c13-total` → `NewC12.c13_safe`, `c13_as_return`, `c13_total_order`, `c13_exact`; the coordinate routine's coverage and cost are hypotheses and the cost has no proved source |
| `prop:main-frontier-soundness` | as written except one corner | restates `thm:growing-cancellation` → `NewGrow.growing_cancellation_sound`, `growing_cancellation_mono`; the case "no discovered terminal and empty outside boundary" is defined differently in main text (0) and appendix (+∞) |
| `thm:main-growing` | (a) as written, (b) partly | restates `thm:discovery-lower-bound` → `NewGrow.discovery_lower_bound`, `discovery_expected`; (b)'s pieces are proved but not assembled into a policy |

The new 1/γ clause of the old `thm:t4-finite-sample` is proved as written: `NewMain.t4_gate`,
`retains_of_credit_gate`, `retains_of_hard_gate`.

### Exact regret geometry and adversarial scope (`NewMain.lean`)
| Result | Status | Lean / note |
|---|---|---|
| `prop:directed-containment` | as written | `directed_containment` |
| `thm:minmax-complete` | as written, (a)–(d) | `minmax_wb`, `minmax_opposing_duality`, `minmax_regret_value`, `minmax_planar`, `minmax_relaxation`; the prose claims "NP-hard", "polynomial-time", "decidable in exact surd arithmetic" are not formalised |

### Adaptive contrast acquisition (`NewMA.lean`, `NewF4.lean`)
| Result | Status | Lean / note |
|---|---|---|
| `lem:ma-equivalence` | as written | `ma_equivalence`, `ma_equivalence_regret` (regret form for nonsingular Σ only) |
| `prop:ma-jensen-drag` | partly | (a) `jensen_drag_tied`, `jensen_drag_expansion`; (b) `neg_margin_repulsion`, `option_value_nonneg` (≥ only; strictness is false as written) |
| `thm:ma-safe-termination` | as written | `ma_safe_termination`, `ma_safe_unit_cost` (holds for q ≥ 1) |
| `thm:lma-properties` | as written except a remark and the last chain of (c) | `cap_drag_single`, `cap_drag_negative`, `lma_tied`, `lma_decomposition`, `lma_pos`, `lma_cd_reduction`, `lma_nonstall`, `logdet_gain` |
| `thm:adaptive-smooth-cd` | partly: (b) as written, (a) without the Taylor expansion | (b) `credit_gate_termination`, `hard_gate_termination`, `retained_progress_termination`; (a) `lse_bracket`, `lse_hasDerivAt`, `lse_contDiff` |
| `thm:mixture-sparsity` | partly: (a) as written, (b) for a corrected instance | `mixture_sparsity_upper`, `mixture_sparsity_tight`, `tight_means` |
| `prop:f4-valid` | as written | `f4_valid_correct`, `f4_valid_finite_mean` |
| `lem:f4-single-counts` | as written | `f4_single_counts` |
| `lem:f4-mixture-counts` | as written | `f4_mixture_counts_pathwise`, `f4_mixture_B_mean` |
| `prop:f4-mixture-mean` | as written | `f4_mixture_mean`, `Cmix_lt_top` |
| `thm:unbounded-mixture-separation` | as written | `unbounded_mixture_separation` (stop rule defined by the manuscript's formulas; policies on the two coordinate experiments) |
| Corollary at lines 2692–2701 (no label) | as written | `f4_cor_fixed_q`, `f4_cor_ratio_diverges`, `f4_cor_power` |
| `prop:f5-production-audit` | as written (mathematical content) | `f5_terminal_lower`, `f5_terminal_lower_e0B`, `f5_audit_b`; statements about the code file are not formalisable |

### Statistical validity (`NewDF.lean`, `NewDFb.lean`, `NewC10.lean`, `NewC12.lean`, `NewST.lean`)
| Result | Status | Lean / note |
|---|---|---|
| `thm:df-lcv-bounds` | partly: (a), (b) as written; (c) without the closed form of ν*(τ) | `df_lcv_hoeffding`, `df_lcv_emp_bernstein`, `df_lcv_linear_kl`; (b) needs b_t > 0 |
| `thm:df-lcv-se-safety` | as written | `df_lcv_se_safety`, `valid_select` |
| `lem:df-log-enclosure` | partly | `atanh_enclosure`, `log_two_enclosure`, `log_scaled_enclosure`, `exists_log_enclosure`; no operation count |
| `lem:c9-hoeffding` | as written | `c9_hoeffding_mgf`, `c9_hoeffding_tail` |
| `thm:c9-safety` | as written | `c9_safety` |
| `lem:c9-margin` | as written | `c9_margin_true`, `c9_margin_variance` |
| `prop:c9-allocation` | as written | `c9_allocation_bound`, `c9_allocation_opt`, `c9_allocation_dyadic` |
| `prop:c9-common` | as written | `c9_common_isLeast` |
| `thm:c9-completion` | as written up to policy modelling | `c9_completion` (two deterministic policy properties are hypotheses) |
| `lem:c10-empirical` | as written | `c10_empirical_mgf`, `c10_empirical_tail` |
| `lem:c10-grid` | as written | `c10_grid` |
| `thm:c10-safety` | partly | `c10_safety` (probability step proved; the action layer is abstracted) |
| `lem:c10-bernstein` | **not proved** | — |
| `lem:c10-power` | partly | `c10_power_det` (deterministic half) |
| `thm:c10-completion` | partly | `reach_cost_bound`, `reach_tail_bound`, `dyadic_sums` (sums given a reach bound) |
| `thm:c10-lower` | as written | `c10_lower` (constant 1/(4ε), stronger) |
| `lem:c11-single-safety` | as written | `c11_single_safety`, `c11_interval`, `c11_termination` |
| `thm:c11-single-cost` | partly | `reach_cost_bound` only |
| `thm:c11-safety` | conditional | `c11_safety` (takes the coverage of `lem:c11-single-safety` as hypotheses; not wired) |
| `thm:c11-total` | **not proved** | — |
| `thm:c11-lower` | as written | `c11_lower` |
| `thm:c12-safe` | conditional | `c12_safe` (abstract coordinate routine) |
| `thm:c12-finite` | partly | `c12_finite` (without "every precision call terminates") |
| `lem:c12-stop-gaps` | as written | `c12_stop_gaps` |
| `thm:c12-cost` | conditional | `c12_cost`, `c12_cost_order` (cost of the coordinate routine assumed) |
| `thm:c13-safe` | partly | `c13_safe` (coverage assumed; without per-epoch termination) |
| `lem:c13-progress` | as written | `c13_progress` |
| `thm:c13-complete` | conditional | `c13_tail`, `c13_as_return`, `c13_epochs`, `c13_pathwise` |
| `lem:c13-epoch-cost` | conditional | `c13_epoch_cost` |
| `thm:c13-total` | conditional | `c13_total`, `c13_total_order` |
| `cor:c13-exact` | conditional | `c13_exact`, `c13_exact_zero` |
| `prop:c13-tie` | as written | `c13_tie` |
| `thm:summed-tail-qp` | as written | `summed_tail_posterior`, `summed_tail_stopping`, `summed_tail_weak_dominance`, `qp_attains`, `qp_minimizer_optimal` |
| `thm:projected-score-nuisance` | partly: (a) as written; (b) formal content only | `projected_score_coverage`, `projected_support_exact`, `nuisance_floor`, `schur_block_inverse`, `schur_hybrid_union` |
| `thm:v8-estimability` | as written | `estimable_iff`, `gls_min_variance`, `no_unbiased_estimator`, `no_finite_ucl` (any generalised inverse) |
| `prop:v8-schur` | as written | `schur_estimable_iff`, `schur_variance`, `schur_inv_order` |
| `prop:df-lower-bound` | partly; false as written in (b) | `df_outsider_bound` (algebra only, under max_S μ + ε ≤ 1) |

### Growing implicit search DAGs (`NewGrow.lean`, `NewST.lean`, `NewV13b.lean`, `NewV13e.lean`)
| Result | Status | Lean / note |
|---|---|---|
| `thm:growing-cancellation` | as written | `growing_cancellation_sound`, `growing_cancellation_mono` |
| `thm:growing-conic-duality` | as written | `conic_dual_bound`, `split_socp`, `box_slack_sound`; the group-sparse "analogous closed form" has no formula in the text |
| `thm:growing-separation` | as written | `growing_anytime_sound` (for every adaptive algorithm), `growing_pruning_rule` |
| `thm:growing-finite-sample` | as written up to algorithm modelling | `growing_cost`, `growing_prune_gap` (the algorithm enters through its per-step rule conditions) |
| `thm:joint-cost-complexity` | as written | `width_decrease_le`, `single_challenger`, `multi_challenger_counterexample` |
| `thm:discovery-lower-bound` | partly: (a) as written, (b) not assembled | `discovery_lower_bound`, `discovery_expected`, `planted_two_arm`, `planted_sample_size` |
| `thm:joint-lower-bound` | partly | `structural_boundary_hit`, `censored_hybrid_kl` (Bernoulli), `address_box_discovery_first` |
| `prop:hybrid-growing-safety` | partly | `hybrid_fallback_valid` (b); (a) is only the union bound `hybrid_valid` |
| `prop:growing-scope` | partly: (b) as written; (a) under an extra hypothesis | `scope_scalar_interval`, `scope_scalar_envelope`, `minmax_counterexample` |
| `thm:lipschitz-impossibility` | partly | `lipschitz_propagation`, `lipschitz_error_budget`, `spike_discovery_lower_bound` (coupling assumed) |
| `thm:observable-completeness-v12` | partly | `info_floor_terminal`, `info_floor_logdet`, `info_floor_terminates`, `v12_reserve` |
| `thm:ev9-ev12-symbolic` | partly | `joint_residual_flow_bound`, `partial_identification`, `dual_capacity_envelope`, `capacity_swap_regret` |
| `prop:v12-composition` | as written | `composition_sound`, `composition_complete` |
| `v13-b-projector` | as written | `v13_b_projector` |
| `v13-b-floor` | as written | `v13_b_floor` |
| `v13-b-final-span` | as written | `v13_b_final_span` |
| `v13-b-termination` | partly | `v13_b_cost`, `v13_b_sample_bound`, `v13_b_terminates`, `contrast_gate` |
| `prop:panel-confidence` | partly | `panel_confidence_algebra`, `panel_score_proxy`, `panel_radius_reduction` (no probability bound) |
| `thm:panel-complete` | partly | `panel_fallback`, `panel_cost`, `panel_terminates`, `panel_sound` (no δ) |
| `thm:intrinsic-contrast-unified` | as written | `intrinsic_contrast_unified` |
| `v13-e-intersection` | as written | `structural_intersection_certificate`, `structural_mixture_bound` |
| `v13-e-stopping` | as written | `adaptive_selected_returns` |
| `v13-e-compression` | as written | `certified_implies`, `remove_implied_row`, `remove_dominated_cell` |
| `v13-e-boxes` | as written (analytic statement) | `certified_box_approximation`, `certified_box_width`; no cost count, no validated quadrature |
| `v13-e-separation` | as written | `v13e_separation` |
| `prop:factor-conditional` | as written | `factor_conditional`, `factorX_law` |
| `prop:factor-coupling` | as written | `factor_coupling`, `factor_coupling_gaussian` |
| `thm:factor-frontier` | as written (mathematical content) | `frontier_exact`, `factor_box_bracket`, `factor_box_width`; no cost count, no enclosure propagation |
| `prop:structural-intersection-risk` | as written | `exchange_intersection_bound`, `witness_intersection_bound`, `safe_numerical_direction` (the exchange contract is a hypothesis, as in the text) |

## 2. What is not proved, by difficulty

Difficulty is the effort to prove the item as written with Mathlib and this repository.

### Easy (each roughly up to 150 lines; ingredients all in place)
1. `thm:c10-safety`: wire the action layer (offending outsider selection, raw coefficients) as `c9_safety` does.
2. `thm:c11-safety`: instantiate its coverage hypotheses from `c11_single_safety`.
3. `thm:c12-finite`, `thm:c13-safe`: the "every precision call terminates" clause, from `c11_termination`.
4. `thm:df-lcv-se-safety`: instantiate the test-level hypothesis with the three tests of `thm:df-lcv-bounds`.
5. `thm:c9-completion`: wire "minimum over a menu containing the fallback meets the score cap" and the ceiling cost.
6. `lem:c10-power`: the probability clause, once `lem:c10-bernstein` exists.
7. `lem:df-log-enclosure`: an explicit bound on the number of series terms and halvings.
8. `lem:ma-equivalence`: the regret form for singular Σ.
9. `thm:lma-properties`(c): the final chain as one theorem, with the nonzero-projection hypothesis it needs.
10. `prop:main-frontier-soundness`: the empty-boundary corner, after the definition is made consistent.
11. `thm:observable-completeness-v12`(b): finite termination under the reserve rule, from `info_floor_terminates`.
12. `v13-b-termination`: "no query passes ⇒ no active terminal ⇒ legal next step", and correctness of the returned action on the confidence event.
13. `prop:structural-intersection-risk`: instantiate the exchange contract from the commuting-DAG swap (`NewST.capacity_swap_legal`, `capacity_swap_regret`).
14. `thm:unbounded-mixture-separation`: the four-element dictionary argmax as part of the formal policy; measurability of the stopping time.
15. `thm:panel-complete`: the δ in (ε,δ)-correctness, once the panel radius exists; and the panel radius in the special case of independent assays with diagonal proxy.

### Medium (a real model or a multi-step argument; ingredients exist)
1. `lem:c10-bernstein`: conditional Bernstein bound and its residual-sum version (about 400–600 lines). **Bottleneck** for items 2–3 here and for the hard items on the C10–C13 chain.
2. `thm:c10-completion`, Hoeffding branch only: the epoch-failure bound via `c9_epoch_fail`.
3. `thm:c12-*` / `thm:c13-*`: discharge the coverage hypothesis from `NewC10` on a concrete policy probability space.
4. `thm:adaptive-smooth-cd`(a): the Taylor expansion `eq:smooth-lse-taylor` and positivity for κ > 1/(2h).
5. `prop:ma-jensen-drag`: (b) strict positivity under a non-degeneracy condition; (a) the "near-tied" sentence once made precise.
6. `thm:df-lcv-bounds`(c): the closed-form ν*(τ).
7. `thm:discovery-lower-bound`(b) and `thm:main-growing`(b): run the certification policy inside the oracle model.
8. `thm:joint-lower-bound`: convexity of L_δ, the sharpness example, the interleaved O(d log(d/δ)) upper bound.
9. `thm:growing-separation` / `thm:growing-finite-sample`: a formal object for Algorithm Growing CD-Joint (the pseudo-code must first define "cooldown", the safeguarded contrast and y^opt).
10. `thm:lipschitz-impossibility`(b): the literal version with a transcript model.
11. `thm:observable-completeness-v12`(a)(iii): validity of the returned certificate, with a model of the procedure.
12. `thm:ev9-ev12-symbolic`(b): the three-case assembly of U_E (needs a mathematical definition of U_E; the text defines it by code reference).
13. `v13-b-termination`: δ-correctness with a protocol model.
14. `thm:unbounded-mixture-separation`: the identity "formula = exact regret over the confidence set" (checked by hand and numerically; 150–250 lines).
15. `thm:intrinsic-contrast-unified` for a general V₀ ⪰ λI (true; the printed proof covers λI only).
16. `thm:factor-frontier`: the transition count as a cardinality; the Σ r_i total-variation bound for bin-mass enclosures.

### Hard (new mathematics for Mathlib, or a large development)
1. `thm:c11-single-cost` in full, then `thm:c11-total`, `thm:c10-completion` (variance-sensitive branch), and with them the unconditional `thm:c12-cost`, `thm:c13-total`, `cor:c13-exact` and main-text `thm:main-gap-exact`: Bernstein stage-failure bounds plus a model of the nested random-length policy (pilot, margin gate, design caps, fallback).
2. `prop:df-lower-bound`: stopped change of measure for arbitrary product laws on [0,1] (the repository has it for Bernoulli and Gaussian tapes only), semicontinuity of KL_inf, and the Honda–Takemura dual.
3. `thm:joint-lower-bound`(a) for general observation laws: a KL chain rule for adaptive censored transcripts.
4. `prop:panel-confidence`: the probability-(1−δ) panel radius in general (vector noise with a matrix proxy; needs the r-dimensional Gaussian mixture integral, about 350–500 lines).
5. `prop:hybrid-growing-safety`(a): real empirical-Bernstein and χ² coverage; blocked until `R^{EB+lin}` is defined.
6. `v13-e-boxes`, `thm:factor-frontier`: validated numerical quadrature enclosures.
7. Cost and complexity claims: operation counts (`O(MkN^k)`, `O(𝓛+m)`, `O(1+|log x|)`), finite-work and rational-arithmetic contracts in `v13-b-termination`, and "NP-hard" / "polynomial-time" / "decidable" in `thm:minmax-complete`. These need a cost or computation model; NP-hardness also needs a reduction, which the manuscript does not give.

### Not formalisable as stated
- `thm:lipschitz-impossibility`(a): the anchor-count claim O(N(Z_bad, cε/(L+S·L_φ))) (constant unspecified, no algorithm).
- `thm:growing-conic-duality`: the group-sparse "analogous closed form" (no formula).
- `prop:f5-production-audit`(b): the claims about `dagcert/acquisition.py`.
- Qualitative sentences in `thm:projected-score-nuisance`(b), `thm:summed-tail-qp`(c) ("strict improvement"), `thm:growing-finite-sample`(b) ("permanent pruning").

## 3. Issues found in the manuscript

### Statements that are false or inconsistent as written
1. **`prop:df-lower-bound`(b), outsider-only bound.** False when max_{y∈S} μ_y + ε > 1 and some outsider is the point mass δ₁ (then T_out = ∞ but T_DF < ∞); vacuous in the other capped cases. Fix: assume max_S μ_y + ε ≤ 1.
2. **`prop:df-lower-bound`(b), Bernoulli ordering.** The step KL_inf⁺(P, ν) ≥ kl(μ, ν) holds only for ν ≥ μ (the left side is 0 for ν < μ). The final ordering survives if the Bernoulli replacement is one-sided; that argument is not in the text.
3. **`thm:mixture-sparsity`(b).** The tightness instance is inconsistent: with φ_z = (1/d)Σe_i and all m_{y_i} = μ, linearity forces m_z = μ, so D = 0, not −Δ. Fix: add one zero-variance offset coordinate (then the stated values hold exactly).
4. **`prop:ma-jensen-drag`(b).** "Strictly positive option value" is false without non-degeneracy (a single witness, or equal slopes, gives equality). The printed proof gives only ≥ 0.
5. **`prop:growing-scope`(a).** Needs |μ*| ≤ U_det (for example μ* ≥ 0), not only μ* ≤ U_det. Counterexample: a₁→y with μ(y) = −1, a₂→z with μ(z) = −0.5, U_det ≡ 0.
6. **`thm:lma-properties`(c), final chain.** The "> 0" needs a nonzero projection on the pool maximiser of H_t(z_t, ·); the CD maximiser guarantees one only on the safeguarded contrast, and the two can differ.
7. **`thm:lma-properties`(a), remark.** The second term of `eq:lma-cap-drag` does not approach −r/(β√(2π)) as h↑β (only to leading order in r; at r = 0.5, β = 2 it is −0.209 against −0.100). The conclusion (negative near the boundary) is true.
8. **`R^grow` when an action has no discovered terminal and the outside boundary is empty.** Main text: 0. Appendix: +∞.
9. **`thm:minmax-complete`(d).** NP-hardness is asserted without proof or citation.

The counterexamples in items 1, 2 and 5 were argued on paper and checked by a second reviewer; they are
not formalised in Lean.

### Hypotheses the statements need but do not state
- `thm:t4-finite-sample`, 1/γ clause: retention must hold on every uncertified prefix; zero initial credit (otherwise the bound gains B₀/γ, as the appendix says).
- `thm:df-lcv-bounds`: (b) b_t > 0 on used observations (the text allows 0/0), π_k > 0; (c) ν*(τ) is undefined at τ = 0.
- `lem:c10-grid`: b ≤ 1 and 2^{-j} ≤ b (in the surrounding text, not the lemma).
- `thm:growing-finite-sample`(b), `thm:growing-separation`: ε ≥ 0.
- `thm:growing-cancellation`: every terminal is reachable from a root action.
- `thm:ev9-ev12-symbolic`(a): the "finite bound iff" needs a conserving flow to exist (connectivity); the zero-sum condition is redundant.
- `thm:projected-score-nuisance`(a): q in the range of A_t (the pseudoinverse solution), β, B ≥ 0.
- `thm:observable-completeness-v12`(a)(iii): bounded features, c_min > 0, β_t² ≤ C log(t+2).
- `thm:intrinsic-contrast-unified`: k_* > 0; the sample bound counts gate-selected measurements only.
- `thm:minmax-complete`(c): the parameter space is the plane (L is 2×2).
- `thm:c13-complete`, `thm:c13-total`, `prop:c13-tie`, `v13-e-intersection`, `thm:discovery-lower-bound`: measurability of the entry, return or wrong-action events.
- Corollary at 2692: Θ_δ should be Θ_{δ,α}.
- `eq:struct-inter-bound`: the min{q_QP, orthant} is redundant (the orthant probability is always the smaller).

## 5. Closing pass (second pass, same manuscript)

A second pass worked through every item of the easy and medium lists of section 2, plus three hard items.
Eight agents wrote `JointRootCert/Close*.lean` on top of the first-pass modules; `CloseGap.lean` composes two
of them; four independent reviewers then compared the new statements with the manuscript. All nine modules
build with the library, with no `sorry`, and every main theorem depends only on `propext`,
`Classical.choice`, `Quot.sound`. **Sections 1 and 2 above describe the state before this pass; this section
supersedes them where they differ, and section 6 supersedes this one.**

**Tally for the 87 new results after this pass:** 76 as written (8 of them in a corrected form, see 5.3),
8 as written apart from named clauses still open (`thm:c11-single-cost`, `thm:projected-score-nuisance`,
`thm:joint-lower-bound`, `thm:lipschitz-impossibility`, `thm:observable-completeness-v12`,
`v13-b-termination`, `prop:panel-confidence`, `thm:panel-complete`), and 3 not proved or mostly open
(`thm:c11-total`, `prop:df-lower-bound`, `prop:hybrid-growing-safety`). "As written" is up to the modelling
notes in the tables and the cost-count clauses listed under Hard.

### 5.1 What the closing pass proved

| Result | Now | New Lean (file) |
|---|---|---|
| `lem:c10-bernstein` | as written | `c10_bernstein`, `c10_bernstein_mean`, `c10_bernstein_resid`, `c10_Q_upper_second` (`CloseC10`) |
| `lem:c10-power` | as written | `c10_power`, `c10_power_accept` (`CloseC10`) |
| `thm:c10-safety` | as written | `c10_safety_policy` (`CloseC10`) |
| `thm:c10-completion` | as written, both branches; policy as a hypothesis bundle | `c10_completion`, `c10_completion_hoeffding`, `c10_epoch_fail_E` (`CloseC10`) |
| `thm:c11-single-cost` | closed bound as written | `c11_single_cost` (`CloseC10`) |
| `thm:c11-safety` | as written | `c11_safety_policy`, `c11_safety_policy_mixture` (`CloseC10`) |
| `thm:c12-safe`, `thm:c12-finite`, `lem:c12-stop-gaps` | as written, on a concrete observation model | `c12_safe_concrete`, `c12_finite_concrete`, `c12_stop_gaps_concrete` (`CloseC12`) |
| `thm:c13-safe`, `lem:c13-progress`, `thm:c13-complete` | as written, same model | `c13_safe_concrete`, `c13_progress_concrete`, `c13_complete_concrete` (`CloseC12`) |
| `thm:c12-cost`, `lem:c13-epoch-cost`, `thm:c13-total`, `cor:c13-exact` | as written, no cost hypothesis | `c12_cost`, `c12_cost_order`, `c13_epoch_cost`, `c13_total`, `c13_total_order`, `c13_exact` (`CloseGap`) |
| `thm:main-gap-exact` | as written (three theorems, not yet one statement) | `c13_safe_concrete`, `c13_complete_concrete`, `CloseGap.c13_total_order` |
| `thm:df-lcv-se-safety`, `thm:main-df-lcv` | as written with the three concrete tests | `df_lcv_se_safety_concrete` (`CloseDF`) |
| `thm:df-lcv-bounds`(c) | as written for τ > 0 | `nuStar_maximizes`, `dualPsi_isGreatest`, `linear_kl_dual_closed_form` (`CloseDF`) |
| `thm:c9-completion` | as written for the manuscript's planner | `c9_completion_planner`, `c9_completion_random_init` (`CloseDF`) |
| `lem:df-log-enclosure` | as written; operation count in a declared cost model | `log_enclosure_ops`, `log_enclosure_ops_unit` (`CloseDF`) |
| `lem:ma-equivalence` | as written, singular Σ included | `ma_equivalence_regret_singular` (`CloseMA`) |
| `thm:adaptive-smooth-cd` | as written | `smooth_lse_taylor`, `smooth_lse_pos`, `smooth_lse_pos_eventually` (`CloseMA`) |
| `prop:ma-jensen-drag` | as written in corrected form | `option_value_pos_iff`, `option_value_pos_of_perturbed`, `jensen_drag_near_tied` (`CloseMA`) |
| `thm:lma-properties` | as written in corrected form | `lma_final_chain`, `lma_final_chain_single`, `cd_maximiser_proj_ne_zero` (`CloseMA`) |
| `thm:unbounded-mixture-separation`, `prop:main-mixture-separation` | as written, nothing weakened | `regA_isGreatest`, `regB_isGreatest`, `dst_eq`, `measurable_tau`, `unbounded_mixture_separation_exact`, `main_mixture_separation_exact` (`CloseF4`) |
| `thm:discovery-lower-bound`(b), `thm:main-growing`(b) | as written | `certAlg`, `certAlg_schedule`, `planted_policy_whp`, `planted_root_certification`, `planted_budget` (`CloseGrow`) |
| `thm:joint-lower-bound` | all but (a) for general laws | `Ldelta_convexOn`, `sharp_policy`, `address_box_interleaved`, `address_budget` (`CloseGrow`) |
| `thm:growing-separation`, `thm:growing-finite-sample` | as written for a formal algorithm (see 5.3) | `GData`, `GStep`, `growingCDJoint_cost`, `growingCDJoint_anytime_sound`, `growingCDJoint_rule2_pruning`, `growingCDJoint_prune_gap` (`CloseGrow`) |
| `prop:main-frontier-soundness` | as written, main-text convention | `growRegretMain`, `main_frontier_sound`, `main_frontier_mono`, `growRegretMain_eq_iff` (`CloseGrow`) |
| `thm:joint-cost-complexity` | as written | `multi_challenger_argmax_counterexample` (`CloseGrow`) |
| `thm:observable-completeness-v12` | termination as written; validity conditional on node-bound soundness | `v12_reserve_terminates`, `InfoFloorRun.terminates`, `InfoFloorRun.certified_valid`, `info_floor_delta_correct` (`CloseST`) |
| `thm:lipschitz-impossibility` | (a) propagation and (b) as written with one added hypothesis | `lipschitz_propagation_whp`, `spike_coupling`, `spike_family_lower_bound` (`CloseST`) |
| `thm:ev9-ev12-symbolic` | as written, with `U_E` defined | `UE`, `UE_sound`, `UE_dual_sound` (`CloseST`) |
| `prop:structural-intersection-risk` | (1), (2) as written on the commuting DAG | `commuting_exchange_intersection`, `commuting_witness_intersection` (`CloseST`) |
| `v13-b-termination` | correctness, cost and measurement-termination as written; run-level termination open | `v13_b_legal_next_step`, `v13_b_sound`, `v13_b_delta_correct`, `v13_b_delta_complete` (`CloseV13`) |
| `prop:panel-confidence` | as written, general matrix proxy | `lintegral_gauss_quad`, `vector_self_normalized_bound`, `panel_radius_whp` (`CloseV13`) |
| `thm:panel-complete` | correctness as written; termination for gate radius β_n | `panel_complete`, `panel_complete_diag` (`CloseV13`) |
| `thm:intrinsic-contrast-unified` | as written, and for any V₀ ⪰ λI | `intrinsic_contrast_unified_general` (`CloseV13`) |
| `thm:factor-frontier` | transition count and Σ r_i bound as written | `transition_count_card`, `frontier_enclosure_bound` (`CloseV13`) |

### 5.2 What is still not proved

**Easy**
1. `thm:main-gap-exact`: one assembled statement (a conjunction of three proved theorems).
2. `thm:c11-single-cost`: export the intermediate display 4t_i + (8/γ_i)e_i and the reach-tail clause.
3. `thm:c10-completion`: drop ε ≤ 1; existence of j₀.
4. `prop:panel-confidence`: the bridge from the conditional-expectation form of the noise condition to the integrated form used (the scalar analogue exists); a Gaussian instance.
5. `thm:panel-complete`, `v13-b-termination`: a general verified gate radius b ≥ β with logarithmic growth; the contract form for general V₀ ⪰ λI.
6. `thm:observable-completeness-v12`(b): the pieces as one procedure.
7. `prop:structural-intersection-risk`(1): the case with a wrong variant already in the cell.
8. `thm:joint-lower-bound`: instantiate `address_box_discovery_first` on the interleaved oracle.
9. `thm:discovery-lower-bound`(b): soundness of the policy on other private means; one binary-tree object for (a) and (b).
10. `thm:adaptive-smooth-cd`: the κ → ∞ remark.

**Medium**
1. `thm:c11-total`: nothing formalised yet; composition only, all ingredients now exist (attempt loop, acceptance lemma, failure ≤ 1/8, cost sums, order form; about 600–1000 lines).
2. C12/C13 chain: the bridge from the manuscript's sequential adaptive experiment to the table of potential observations used in `CloseC12` (immediate for independent data; medium for a general martingale contract).
3. `thm:observable-completeness-v12`(a)(iii): derive node-bound soundness and the prefix cover from `NewGrow` (a run built from prefixes), with a non-trivial run instance.
4. `v13-b-termination`, `thm:panel-complete`: run-level termination as one statement (a protocol state machine with expansions and the fallback).
5. `thm:growing-finite-sample`: the printed Rule 1 (mean-threshold trigger, child-path expansion) as a second transition system, with the cost theorem transferred.
6. Compiled joint-satisfiability instances for the hypothesis bundles of `c10_completion`, `c10_safety_policy`, `c11_safety_policy`, `df_lcv_se_safety_concrete`, `PlannerPolicy`, `InfoFloorRun.Wrapper` and a Growing CD-Joint run with a measurement step (each checked satisfiable by hand by a reviewer).
7. `lem:df-log-enclosure`: the operation count for an executable, step-counted routine.
8. `prop:panel-confidence`: the recording-error allowance.

**Hard** (unchanged from section 2 except where struck by 5.1)
1. `prop:df-lower-bound`: change of measure for general laws on [0,1], semicontinuity of KL_inf, Honda–Takemura dual.
2. `thm:joint-lower-bound`(a) for general observation laws.
3. `prop:hybrid-growing-safety`(a): blocked until `R^{EB+lin}` is defined.
4. `v13-e-boxes`, `thm:factor-frontier`: validated quadrature enclosures.
5. Cost and complexity claims: operation counts `O(MkN^k)`, `O(𝓛+m)`; finite-work and rational-arithmetic contracts; "NP-hard", "polynomial-time", "decidable" in `thm:minmax-complete`.

**Not formalisable as stated** (unchanged): the covering-number clause of `thm:lipschitz-impossibility`(a); the
group-sparse "analogous closed form"; claims about code files; a few qualitative sentences.

### 5.3 Further manuscript issues found in this pass

10. **`thm:growing-finite-sample`(a) needs Rule 2 to have no expansion budget (or a budget not exhausted at measurement steps).** The printed proof step "Rule 2 did not trigger, so s_opt ≤ η·w_stat" fails once the budget is spent, and the bound itself fails: with budget 0 and d = 1, take a₁ with terminal y₁ (φ = 1) and an inside frontier node (anchor 1, slack 3ε), and a₂ with only a frontier node (anchor 1, slack 2ε); Rule 3 then measures a zero contrast forever. (Paper argument by a reviewer; Lean proves the theorem without a budget.)
11. **Algorithm Growing CD-Joint is underspecified.** "Cooldown" is never defined; y^opt and the safeguarded contrast are defined only inside the proof; the printed Rule 1 compares optimistic values with terminal means. Lean fixes: no cooldown, y^opt a sink maximising the optimistic value, one expansion per Rule 1 step.
12. **`thm:lipschitz-impossibility`(b) needs "a* is the unique ε-optimal action on the base instance".** Without it the claim is false (a second action owning all candidate leaves with Δ_lin = 0 is always ε-optimal, so a policy that always outputs it is correct with zero discoveries). The hypothesis is present only through the cited theorem.
13. **`thm:ev9-ev12-symbolic`(b): `U_E` has no mathematical definition in the text** (only a code reference). The definition formalised, read from `dagcert/symbolic_exchange.py`, in three cases for a cell P and action a: (i) a ∈ P: −∞; (ii) a wrong variant b of a's site is in P: −∞ if P cannot be completed, else h(g_b − g_a) + pen_b if the swap passes the capacity test with the validated envelope, else +∞; (iii) a's site absent from P: the maximum of (a) the mixture bound h(Σ_b w_b(g_b − g_a)) + Σ_b w_b pen_b over the eligible swaps (+∞ if none is eligible) and (b) for every feasible future wrong variant β, h(g_β − g_a) + pen_β if its swap test passes, else +∞; −∞ if no case applies.
14. **`thm:df-lcv-bounds`(c):** the closed form ν*(τ) needs τ > 0; the text says "any τ ≥ 0".
15. **`thm:c10-completion`:** the variance-sensitive branch uses ε ≤ 1, the variance contract on both pilot and validation blocks, the range cap and the count cap; all are in the surrounding text, none in the theorem.
16. **`thm:discovery-lower-bound`(b):** on the planted family r*(a₁) = 0 on every instance, so δ-soundness of the certificate is automatic there; only the cost of producing valid evidence is non-trivial.
17. **`prop:ma-jensen-drag`(a):** the text's near-tied threshold is sufficient, not sharp.

Results proved in corrected form: `prop:ma-jensen-drag` (issue 4), `thm:lma-properties` (issues 6, 7),
`thm:mixture-sparsity` (issue 3), `prop:growing-scope` (issue 5), `thm:growing-finite-sample` (issue 10),
`thm:growing-separation` (issue 11), `thm:lipschitz-impossibility` (issue 12), `thm:ev9-ev12-symbolic`
(issue 13), `thm:df-lcv-bounds` (issue 14).

## 6. Third and fourth passes: remaining easy/medium items, then the hard items

Two further passes on the same manuscript. The third (`Final*.lean`) worked through the lists of 5.2; the
fourth built shared machinery for general observation laws (`GenKL.lean`) and used it for the two open
lower bounds, proved `prop:hybrid-growing-safety`, and constructed the sequential execution of the
gap-exact policies (`SeqSched*.lean`). All modules build with the library, with no `sorry` and only the
three standard axioms. Every file was independently reviewed except `SeqSched11.lean`. **This section
supersedes 5.2 and the tallies above.**

**Tally for the 87 new results:** 84 as written (12 of them in a corrected form, see 6.3 and 5.3), and 3
as written apart from clauses that need a cost or computation model or are not formalisable
(`thm:lipschitz-impossibility`, `v13-b-termination`, `thm:projected-score-nuisance`). No result is left
with open mathematics. "As written" is up to the modelling notes below and in the tables, and excludes the
cost-count and complexity clauses listed in 6.2.

### 6.1 What these passes proved

| Result | Now | New Lean (file) |
|---|---|---|
| `thm:c11-total` | as written | `Pol.c11_total`, `Pol.c11_total_order`, `c11_total_bernoulli` (`FinalC11`) |
| `thm:main-gap-exact` | as written, one theorem; and for the sequential experiment | `main_gap_exact` (`FinalGap`); `main_gap_exact_sequential`, `main_gap_exact_driven` (`SeqSched`); `main_gap_exact_returned` (`SeqSched11`) |
| `thm:c11-single-cost` | as written in full | `c11_single_cost_full` (`FinalGap`) |
| `thm:c10-completion` | as written (no ε ≤ 1; first j₀ exists) | `c10_completion_all`, `c10_completion_first` (`FinalGap`) |
| `thm:c12-*`, `thm:c13-*`, `thm:c11-total` for the sequential experiment | cost bounds on the number of sequential observations, no schedule hypothesis | `runFacts`, `c13_total_driven`, `c12_sequential` (`SeqSched`); `main_gap_exact_streams_sequential` (`SeqSchedb`); `c12_sequential_full`, `c11_total_sequential` (`SeqSched11`) |
| `prop:df-lower-bound` | as written in corrected form | `df_core`, `df_fixed_action`, `df_verification`, `df_unique_answer`, `df_pac_multi`, `df_outsider`, `df_bern_ordering`, `df_bernoulli_hardest`; counterexamples `df_outsider_false`, `kinf_two_sided_false` (`FinalDFLB`) |
| `thm:joint-lower-bound` | as written, (a) for arbitrary observation laws | `censored_hybrid_kl_general`, `joint_lower_bound_a`, `joint_lower_bound_a_ennreal`, `censored_hybrid_kl_gaussian` (`FinalJLB`); `joint_lower_bound_addressBox` (`FinalGrow`) |
| `prop:hybrid-growing-safety` | (a), (b) as written in corrected form | `REBlin`, `hybrid_anytime_valid`, `hybrid_anytime_valid_explicit`, `three_events`, `fallback_anytime_valid` (`FinalHybrid`) |
| `thm:observable-completeness-v12` | as written | `GrowWrapper.soundAt`, `grow_wrapper_terminates_valid`, `grow_wrapper_delta_correct`, `v12_reserve_procedure` (`FinalST`) |
| `prop:structural-intersection-risk` | (1) for every cell | `commuting_exchange_intersection_all` (`FinalST`) |
| `thm:growing-separation`, `thm:growing-finite-sample` | as written for the algorithm as printed (no cooldown, no budget) | `PStep`, `printedCDJoint_cost`, `printedCDJoint_anytime_sound`, `printedCDJoint_prune_gap`; run `exRun_cost_printed` (`FinalGrow`) |
| `thm:discovery-lower-bound`, `thm:main-growing` | as written, one binary-tree family for (a) and (b) | `main_growing_tree`, `certAlg_sound_regret` (`FinalGrow`) |
| `prop:panel-confidence` | as written, conditional noise form, recording errors | `panel_radius_whp_condExp`, `gauss_panel_radius_whp`, `panel_radius_recording_whp` (`FinalV13`) |
| `thm:panel-complete` | as written at run level | `panel_complete_gate`, `panel_run_complete`, `panel_run_model` (`FinalV13`) |
| `v13-b-termination` | as written in contract form, apart from the finite-work clause | `v13_b_contract`, `v13_b_delta_complete_gate`, `v13_b_run_complete`, `v13_b_run_ridge` (`FinalV13`) |
| `thm:df-lcv-se-safety`, `thm:c9-completion` | worked instances; conditional form of the C9 bounds | `df_lcv_se_instance`, `planner_instance`, `c9_completion_conditional` (`FinalDF`) |
| `lem:df-log-enclosure` | as written, executable step-counted routine | `logEncl`, `logEncl_spec`, `logEncl_unit` (`FinalDF`) |
| `thm:adaptive-smooth-cd` | κ → ∞ remark | `smooth_lse_tendsto`, `smooth_lse_recovers_lma` (`FinalDF`) |

Shared machinery (`GenKL.lean`): an adaptive sampling-and-stopping procedure against arbitrary arm laws
(`Proc`, `law`, `expObs`, `probStop`); the chain rule `klDiv_law_le` and the transport inequalities
`transport_finite`, `transport_stopped`, `transport_stopped_delta` (no absolute continuity or integrability
assumed; only uncensored pulls count); `bklE`; for laws on [0,1], `bklE_mean_le_klDiv` and the quantities
`KinfUp`, `KinfUpS`, `KinfDown`, `KinfDownS` with their one-sided comparison to kl and the limit lemmas.

### 6.2 What is still not proved

**Small items (easy or medium; none changes a result)**
1. `thm:c13-complete` for the sequential run: export the epoch tail, the bound on the expected number of epochs and the pathwise return clause (they hold at table level).
2. Random initial cost N_init in the sequential theorems; `eq:c12-work`, `eq:c13-work`.
3. `prop:df-lower-bound`: the outsider-only bound in the clipped case when no outsider is δ₁ (then trivially true); a PAC procedure that actually samples, as a non-degenerate instance (medium).
4. `thm:joint-lower-bound`(a): a boundary that may depend on the history (the Lean boundary must contain every node whose reply differs); a δ-correct instance with measurements.
5. `prop:hybrid-growing-safety`: a width lemma for the proved interval (the corrected rate); validity with the code's interval (medium); a non-degenerate adaptive instance.
6. `v13-b-termination`: the run-level sample bound with the realised rank; `thm:panel-complete` and `v13-b-termination`: an instance with real noise and a legal adaptive run (medium).
7. `thm:observable-completeness-v12`: instances for the reserve rule and with noise; `thm:c11-total`: an explicit returned-action output and a planner lemma for planners that use earlier validation data.
8. Independent review of `SeqSched11.lean`.

**Needs a cost or computation model** (unchanged): operation counts `O(MkN^k)` and `O(𝓛+m)`; validated
quadrature enclosures; the finite-work and rational-arithmetic contracts of `v13-b-termination`; "NP-hard",
"polynomial-time", "decidable" in `thm:minmax-complete`.

**Not formalisable as stated** (unchanged): the covering-number clause of `thm:lipschitz-impossibility`(a);
the group-sparse "analogous closed form"; claims about code files; a few qualitative sentences.

### 6.3 Further manuscript issues found in these passes

18. **`eq:c11-order` is false as printed at K = 1** (δ = ε = 1: the bracket is 0, a pilot call costs at least 2 observations). Needs K ≥ 2 or "1 +". `thm:c11-total` also needs ε ≤ 1 and a bound on δ (the cost bound is false for large δ).
19. **`prop:df-lower-bound` needs 0 < ε < 1.** At ε = 1 the lower bounds are false (T_DF = ∞ on an instance where stopping at once is PAC). It also relies on every terminal lying in some support.
20. **`prop:df-lower-bound`(b), refinements of issues 1–2.** The outsider-only bound fails exactly when max_S μ_y + ε > 1 and some outsider is δ₁ (now a Lean counterexample, `df_outsider_false`). The final Bernoulli ordering is true as printed; only the proof step KL_inf⁺ ≥ kl is false (`kinf_two_sided_false`) and needs the monotonicity argument instead.
21. **`prop:hybrid-growing-safety`: `R^{EB+lin}` is undefined.** Definition formalised (`REBlin`), read from `run_hybrid_growing_campaign`: for outside sinks v, ū(v) = min(per-terminal upper limit, linear upper limit) for terminals and min(U_max, linear upper limit) for frontier nodes; for inside terminals y, l̲(y) = max(per-terminal lower limit, linear lower limit); R^{EB+lin}(a) = [max_v ū(v) − max_y l̲(y)]₊; R^hyb = min(R̂^grow, R^{EB+lin}).
22. **`prop:hybrid-growing-safety`: the per-terminal intervals cannot be empirical-Bernstein under Gaussian noise** (that bound needs bounded observations). Lean proves validity with an anytime sub-Gaussian mixture interval. The code's interval, the minimum of a sub-Gaussian and an empirical-Bernstein radius, is not the one proved; a reviewer judged it practically harmless but unjustified at exactly level δ/4, and noted that the code's union bound uses an arm count that is not a proved bound.
23. **`prop:hybrid-growing-safety`: the rate claim O(1/√N_z) is false** for any anytime-valid interval; the correct order is √(log N_z / N_z).
24. **`thm:joint-lower-bound`: "cuts" are used without definition.** Definition formalised (`RespectsCuts`): for a pair (v, C), almost surely v expanded implies some u ∈ C expanded.
25. **`thm:growing-finite-sample`: the pseudo-code does not say which terminal the safeguarded contrast uses**; Lean takes the terminal of T_t(b_t) with the largest optimistic value and proves it is a global optimistic maximiser at measurement steps.
26. **`thm:observable-completeness-v12`, `prop:hybrid-growing-safety`: terminals are assumed to have no outgoing edges**, which the graph definition does not impose.
27. **`thm:c11-total`, sequential form: the planner's proposal must depend only on observations already made** (earlier attempts and the current pilots); "all available history" should be stated as such.
28. **`prop:panel-confidence`: integrability of e^{uᵀη_t} is used** (a technicality; under the manuscript's reading the bound implies it).

Results proved in corrected form after these passes, in addition to the list at the end of 5.3:
`prop:df-lower-bound` (issues 1, 2, 19, 20), `prop:hybrid-growing-safety` (issues 21–23), `thm:c11-total`
(issue 18), `thm:joint-lower-bound` (issue 24).

## 4. Housekeeping
- The reviewer index now covers all 149 results: `JointRootCert/Manuscript.lean` (the 62 earlier results) and
  `Manuscript2.lean`, `Manuscript3.lean`, `Manuscript4.lean` (the 87 added ones), 459 index theorems in all;
  `scripts/check_axioms.sh` checks every one of them. `lean/README.md` has a status row for every result:
  130 proved, 12 proved in corrected form, 7 partial, 0 open. (The README counts `v13-e-boxes`,
  `thm:factor-frontier`, `thm:minmax-complete` and `prop:f5-production-audit` as partial because their
  cost, complexity or code clauses are part of the statements; section 6 counted them as written for their
  mathematical content.)
- The audit used the manuscript of 2026-11-29. The manuscript was renamed to
  `manuscript/dag_cert_manuscript.tex` on 2026-11-30 with further edits; all 149 numbered statements are
  unchanged by those edits. The issues of sections 3, 5.3 and 6.3 have not been applied to the manuscript.
