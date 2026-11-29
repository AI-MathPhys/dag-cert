# Audit round 3 (2026-11-29): the 87 new manuscript results

Audited against the working copy of `manuscript/joint_cert_manuscript.tex` of 2026-11-29 (149 numbered
results: the 62 indexed in `JointRootCert/Manuscript.lean` plus 87 new ones, one of them an unlabeled
corollary). Ten agents formalised one block each in `JointRootCert/New*.lean`; five independent reviewers
then compared every Lean statement with the manuscript. All eleven new modules build with the library, with
no `sorry`, and every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.

**Old results.** 60 of the 62 statements are unchanged. `thm:bay-main-dual` was reworded only and is still
proved by the existing theorems. `thm:t4-finite-sample` was reworded; its main bound is still
`LiteralF1.t4_finite_sample`, and its new closing clause (a policy retaining a fraction γ of the progress
gets the bound times 1/γ) is proved as `NewMain.t4_gate`.

**Tally for the 87 new results** (after review): 51 as written, 2 as written apart from a remark or a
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

## 4. Not done yet
- `JointRootCert/Manuscript.lean` and `lean/README.md` still index the 62 old results; the new ones are listed only here.
- The audit used the working copy of the manuscript, which has uncommitted edits newer than `origin/main`.
