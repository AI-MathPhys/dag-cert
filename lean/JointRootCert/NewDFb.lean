/-
Theorem `thm:c9-completion` ("Safety, almost-sure completion, and explicit total cost")
of Appendix `app:df-completion-complexity`, continuing `JointRootCert/NewDF.lean`.

* `c9_T_bound`, `c9_j0_exists`, `c9_j0_persist`, `dyadic_sum_le`: the analytic facts used
  in the proof (`T_j ≤ A_0 + 2 j log 2`, finiteness and persistence of `j_0`,
  `eq:c9-dyadic-sums`).
* `c9_fallback_gate`, `c9_score_cap`: the fallback portfolio passes the gate with margin
  `≥ ε` and, with the uniform allocation, has score at most `2K/ε²` (`eq:c9-score-cap`).
* `c9_epoch_fail`: the epoch-failure bound `eq:c9-fail`,
  `P(epoch fails | history, reached) ≤ 3K e^{-n_j/D}` when `n_j ≥ D T_j`.
* `c9_cost_of_reach`: from the reach probabilities to almost-sure return, the bounds
  `eq:c9-total-cost`, `eq:c9-epochs` and the tail bound `eq:c9-cost-tail`.
* `c9_completion`: the assembled theorem.

Modelling of the policy.  Epoch `j` consists of a pilot block (filtration `Pf j`) and a
validation block (filtration `ℱ j`), each satisfying the observation contract of
`NewDF.lean`.  The pilot samples every terminal at least `n_j/K` times (`⌈n_j/K⌉` in the
text).  The planner is arbitrary: the frozen candidate `(act j, p j, w j)` is any
function of the history before the validation block that passes the deterministic checks
of step 2 (mixtures on the retained set, the pilot-margin gate `m_z ≥ ε/2`, positive
weights and counts `≥ n_j w` on used coordinates) and whose score is at most the cap
`2K/ε²`; the cap holds for the smallest score among any candidate set containing the
fallback (`c9_score_cap`).  `reach j` is the event that epoch `j` is reached;
`reach (j+1) ⊆ reach j ∩ {epoch j fails}`.  Conditioning on the initial history is
modelled by a deterministic `N_init` and the probability measure `μ`.
-/
import JointRootCert.NewDF

namespace JointRootCert.NewDF

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

set_option linter.unusedSectionVars false

/-! ### Analytic facts -/

section Analytic

lemma succ_mul_le_two_pow (j : ℕ) : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 2 ^ (2 * j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : (2 : ℝ) ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add]; ring
    rw [e]
    push_cast
    have h1 : ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2) ≤ 4 * (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
      nlinarith
    linarith

/-- `log (1/α_j) + 1 ≤ A_0 + 2 j log 2` with `A_0 = log (2/δ) + 1`, hence
`T_j ≤ A_0 + 2 j log 2`. -/
lemma c9_T_bound {δ : ℝ} (hδ0 : 0 < δ) (j : ℕ) :
    Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ) + 1
      ≤ Real.log (2 / δ) + 1 + 2 * j * Real.log 2 := by
  have hpos : 0 < ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
  rw [Real.log_div hpos.ne' hδ0.ne', Real.log_div two_ne_zero hδ0.ne']
  have h1 : Real.log (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ Real.log ((2 : ℝ) ^ (2 * j + 1)) :=
    Real.log_le_log hpos (succ_mul_le_two_pow j)
  rw [Real.log_pow] at h1
  push_cast at h1
  have e : (2 * (j : ℝ) + 1) * Real.log 2 = 2 * j * Real.log 2 + Real.log 2 := by ring
  rw [e] at h1
  linarith

/-- `j_0` of `eq:c9-j0` is finite: some `j_0 ≥ 1` satisfies
`2^{j_0} ≥ D max {A_0 + 2 j_0 log 2, L}`. -/
lemma c9_j0_exists (D A0 L : ℝ) :
    ∃ j0 : ℕ, 1 ≤ j0 ∧ D * max (A0 + 2 * j0 * Real.log 2) L ≤ 2 ^ j0 := by
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have h1 : Tendsto (fun n : ℕ => D * A0 * (1 / 2 : ℝ) ^ n
      + 2 * D * Real.log 2 * ((n : ℝ) ^ 1 / (2 : ℝ) ^ n)) atTop
      (𝓝 (D * A0 * 0 + 2 * D * Real.log 2 * 0)) :=
    (hhalf.const_mul _).add (hlin.const_mul _)
  have h2 : Tendsto (fun n : ℕ => D * L * (1 / 2 : ℝ) ^ n) atTop (𝓝 (D * L * 0)) :=
    hhalf.const_mul _
  have e1 := h1.eventually_lt_const (u := 1) (by simp)
  have e2 := h2.eventually_lt_const (u := 1) (by simp)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((e1.and e2).and (eventually_ge_atTop 1)).exists
  refine ⟨n, hn3, ?_⟩
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hinv : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have hdiv : (n : ℝ) ^ 1 / (2 : ℝ) ^ n * 2 ^ n = n := by
    rw [div_mul_cancel₀ _ h2n.ne', pow_one]
  have ha : D * (A0 + 2 * n * Real.log 2) ≤ 2 ^ n := by
    have := mul_le_mul_of_nonneg_right hn1.le h2n.le
    have e : (D * A0 * (1 / 2 : ℝ) ^ n + 2 * D * Real.log 2 * ((n : ℝ) ^ 1 / (2 : ℝ) ^ n)) * 2 ^ n
        = D * A0 * ((1 / 2 : ℝ) ^ n * 2 ^ n)
          + 2 * D * Real.log 2 * ((n : ℝ) ^ 1 / (2 : ℝ) ^ n * 2 ^ n) := by ring
    rw [e, hinv, hdiv] at this
    linarith
  have hb : D * L ≤ 2 ^ n := by
    have := mul_le_mul_of_nonneg_right hn2.le h2n.le
    have e : D * L * (1 / 2 : ℝ) ^ n * 2 ^ n = D * L * ((1 / 2 : ℝ) ^ n * 2 ^ n) := by ring
    rw [e, hinv] at this
    linarith
  rcases le_total (A0 + 2 * n * Real.log 2) L with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

/-- Both conditions of `eq:c9-j0` persist after `j_0`. -/
lemma c9_j0_persist {D A0 L : ℝ} (hD : 0 ≤ D) (hA0 : 0 ≤ A0) {j0 : ℕ} (h1 : 1 ≤ j0)
    (h : D * max (A0 + 2 * j0 * Real.log 2) L ≤ 2 ^ j0) :
    ∀ j, j0 ≤ j → D * max (A0 + 2 * j * Real.log 2) L ≤ 2 ^ j := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1.trans hj
    have hmax0 : 0 ≤ max (A0 + 2 * j * Real.log 2) L :=
      le_trans (by nlinarith) (le_max_left _ _)
    have hstep : max (A0 + 2 * ((j + 1 : ℕ) : ℝ) * Real.log 2) L
        ≤ 2 * max (A0 + 2 * j * Real.log 2) L := by
      refine max_le ?_ ?_
      · have := le_max_left (A0 + 2 * j * Real.log 2) L
        push_cast
        nlinarith
      · have := le_max_right (A0 + 2 * j * Real.log 2) L
        linarith
    calc D * max (A0 + 2 * ((j + 1 : ℕ) : ℝ) * Real.log 2) L
        ≤ D * (2 * max (A0 + 2 * j * Real.log 2) L) := mul_le_mul_of_nonneg_left hstep hD
      _ = 2 * (D * max (A0 + 2 * j * Real.log 2) L) := by ring
      _ ≤ 2 * 2 ^ j := by linarith
      _ = 2 ^ (j + 1) := by rw [pow_succ]; ring

/-- One dyadic term: `2^r e^{-v 2^r} ≤ (2/v)(e^{-v 2^r / 2} - e^{-v 2^r})`. -/
lemma dyadic_term {v : ℝ} (hv : 0 < v) (r : ℕ) :
    (2 : ℝ) ^ r * Real.exp (-(v * 2 ^ r))
      ≤ 2 / v * (Real.exp (-(v * 2 ^ r / 2)) - Real.exp (-(v * 2 ^ r))) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = v * 2 ^ r / 2 := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have e1 : v * 2 ^ r = 2 * x := by rw [hx]; ring
  have e2 : (2 : ℝ) ^ r = 2 * x / v := by rw [hx]; field_simp
  rw [← hx, e1, e2]
  have h1 : Real.exp (-x) = Real.exp (-(2 * x)) * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h3 : 0 < Real.exp (-(2 * x)) := Real.exp_pos _
  have h4 : x * Real.exp (-(2 * x)) ≤ Real.exp (-x) - Real.exp (-(2 * x)) := by
    rw [h1]; nlinarith
  calc 2 * x / v * Real.exp (-(2 * x)) = 2 / v * (x * Real.exp (-(2 * x))) := by ring
    _ ≤ 2 / v * (Real.exp (-x) - Real.exp (-(2 * x))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Dyadic sums `eq:c9-dyadic-sums`** (partial sums):
`∑_{r<R} 2^r e^{-v 2^r} ≤ (2/v) e^{-v/2}` and `∑_{r<R} e^{-v 2^r} ≤ (2/v) e^{-v/2}`. -/
lemma dyadic_sum_le {v : ℝ} (hv : 0 < v) (R : ℕ) :
    ∑ r ∈ range R, (2 : ℝ) ^ r * Real.exp (-(v * 2 ^ r)) ≤ 2 / v * Real.exp (-(v / 2)) ∧
    ∑ r ∈ range R, Real.exp (-(v * 2 ^ r)) ≤ 2 / v * Real.exp (-(v / 2)) := by
  have hmain : ∑ r ∈ range R, (2 : ℝ) ^ r * Real.exp (-(v * 2 ^ r))
      ≤ 2 / v * (Real.exp (-(v / 2)) - Real.exp (-(v * 2 ^ R / 2))) := by
    induction R with
    | zero => simp
    | succ R ih =>
      rw [sum_range_succ]
      have h := dyadic_term hv R
      have e : v * 2 ^ (R + 1) / 2 = v * 2 ^ R := by rw [pow_succ]; ring
      rw [e]
      have hd : 2 / v * (Real.exp (-(v / 2)) - Real.exp (-(v * 2 ^ R)))
          = 2 / v * (Real.exp (-(v / 2)) - Real.exp (-(v * 2 ^ R / 2)))
            + 2 / v * (Real.exp (-(v * 2 ^ R / 2)) - Real.exp (-(v * 2 ^ R))) := by ring
      rw [hd]
      linarith
  have hfin : ∑ r ∈ range R, (2 : ℝ) ^ r * Real.exp (-(v * 2 ^ r))
      ≤ 2 / v * Real.exp (-(v / 2)) := by
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [Real.exp_pos (-(v * 2 ^ R / 2))]
  refine ⟨hfin, le_trans (sum_le_sum fun r _ => ?_) hfin⟩
  have h1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2 := Real.exp_pos (-(v * 2 ^ r))
  nlinarith

lemma tsum_dyadic {v : ℝ} (hv : 0 < v) :
    ∑' r : ℕ, ENNReal.ofReal ((2 : ℝ) ^ r * Real.exp (-(v * 2 ^ r)))
        ≤ ENNReal.ofReal (2 / v * Real.exp (-(v / 2))) ∧
    ∑' r : ℕ, ENNReal.ofReal (Real.exp (-(v * 2 ^ r)))
        ≤ ENNReal.ofReal (2 / v * Real.exp (-(v / 2))) := by
  constructor
  · refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
    exact ENNReal.ofReal_le_ofReal (dyadic_sum_le hv n).1
  · refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
    exact ENNReal.ofReal_le_ofReal (dyadic_sum_le hv n).2

end Analytic

/-! ### From reach probabilities to completion and cost -/

section Cost

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Split a weighted series at `k`: the first `k` terms are bounded using `a ≤ 1`, the
rest using `a (r + k) ≤ b r`. -/
lemma tsum_split_le (c a b : ℕ → ℝ≥0∞) (k : ℕ) (ha : ∀ j, a j ≤ 1)
    (hb : ∀ r, a (r + k) ≤ b r) :
    ∑' j, c j * a j ≤ ∑ j ∈ range k, c j + ∑' r, c (r + k) * b r := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  calc ∑ j ∈ range n, c j * a j ≤ ∑ j ∈ range (k + n), c j * a j :=
        sum_le_sum_of_subset (range_mono (Nat.le_add_left n k))
    _ = ∑ j ∈ range k, c j * a j + ∑ x ∈ range n, c (k + x) * a (k + x) :=
        sum_range_add _ k n
    _ ≤ ∑ j ∈ range k, c j + ∑ x ∈ range n, c (x + k) * b x :=
        add_le_add (sum_le_sum fun j _ => mul_le_of_le_one_right zero_le (ha j))
          (sum_le_sum fun x _ => by rw [add_comm k x]; exact mul_le_mul' le_rfl (hb x))
    _ ≤ ∑ j ∈ range k, c j + ∑' r, c (r + k) * b r :=
        add_le_add le_rfl (sum_le_tsum _)

/-- **Completion and cost from the reach probabilities** (the summation part of the proof
of `thm:c9-completion`).  Suppose the reach events are nested and
`P(reach (j+1)) ≤ e^{-γ 2^j}` for `j ≥ j_0`, and an epoch costs at most `2·2^j + 2K`
observations.  With `t_0 = 2^{j_0}`, `u = γ t_0`, `e_0 = e^{-u/2}`:

* the procedure returns almost surely (`P(⋂_j reach j) = 0`);
* `E[H] ≤ j_0 + 1 + 2 e_0/(γ t_0)` for the number `H` of reached epochs (`eq:c9-epochs`);
* `E[τ] ≤ N_init + 4 t_0 + 2K(j_0+1) + (8/γ + 4K/(γ t_0)) e_0` (`eq:c9-total-cost`);
* `P(τ > N_init + 4·2^j + 2K(j+1)) ≤ e^{-γ 2^j}` for `j ≥ j_0` (`eq:c9-cost-tail`). -/
theorem c9_cost_of_reach [IsProbabilityMeasure μ] {reach : ℕ → Set Ω}
    (hrm : ∀ j, MeasurableSet[m0] (reach j)) (hanti : ∀ j, reach (j + 1) ⊆ reach j)
    {γ K Ninit : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hN : 0 ≤ Ninit) {j0 : ℕ}
    (hq : ∀ j, j0 ≤ j → μ (reach (j + 1)) ≤ ENNReal.ofReal (Real.exp (-(γ * 2 ^ j))))
    {τ : Ω → ℝ≥0∞}
    (hτ : ∀ ω, τ ω ≤ ENNReal.ofReal Ninit +
      ∑' j, (reach j).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ j + 2 * K)) ω) :
    μ (⋂ j, reach j) = 0 ∧
    ∫⁻ ω, ∑' j, (reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(γ * 2 ^ j0 / 2)) / (γ * 2 ^ j0)) ∧
    ∫⁻ ω, τ ω ∂μ ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * K * (j0 + 1)
      + (8 / γ + 4 * K / (γ * 2 ^ j0)) * Real.exp (-(γ * 2 ^ j0 / 2))) ∧
    ∀ j, j0 ≤ j →
      μ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * K * (j + 1)) < τ ω}
        ≤ ENNReal.ofReal (Real.exp (-(γ * 2 ^ j))) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = γ * 2 ^ j0 := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  -- reach probabilities beyond `j0`
  have hqr : ∀ r : ℕ, μ (reach (r + (j0 + 1))) ≤ ENNReal.ofReal (Real.exp (-(u * 2 ^ r))) := by
    intro r
    have h := hq (j0 + r) (Nat.le_add_right _ _)
    have e : γ * 2 ^ (j0 + r) = u * 2 ^ r := by rw [hu, pow_add]; ring
    rw [e] at h
    have e2 : r + (j0 + 1) = j0 + r + 1 := by ring
    rw [e2]; exact h
  obtain ⟨hd1, hd0⟩ := tsum_dyadic hu0
  -- generic weighted sum of reach probabilities
  have hsplit : ∀ c : ℕ → ℝ≥0∞, ∑' j, c j * μ (reach j)
      ≤ ∑ j ∈ range (j0 + 1), c j
        + ∑' r, c (r + (j0 + 1)) * ENNReal.ofReal (Real.exp (-(u * 2 ^ r))) := by
    intro c
    exact tsum_split_le c (fun j => μ (reach j)) (fun r => ENNReal.ofReal (Real.exp (-(u * 2 ^ r))))
      (j0 + 1) (fun j => prob_le_one) hqr
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- almost-sure return
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(γ * 2 ^ j)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      refine Real.tendsto_exp_atBot.comp ?_
      refine tendsto_neg_atTop_atBot.comp ?_
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hγ
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop j0] with j hj
    exact (measure_mono (Set.iInter_subset _ (j + 1))).trans (hq j hj)
  · -- expected number of epochs
    have hind : ∀ j, Measurable[m0] ((reach j).indicator fun _ : Ω => (1 : ℝ≥0∞)) := fun j =>
      measurable_const.indicator (hrm j)
    rw [lintegral_tsum fun j => (hind j).aemeasurable]
    have e : ∀ j, ∫⁻ ω, (reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ = 1 * μ (reach j) := by
      intro j
      rw [lintegral_indicator (hrm j), setLIntegral_const]
    simp_rw [e]
    refine (hsplit fun _ => 1).trans ?_
    simp only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hj0 : ((j0 + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((j0 : ℝ) + 1) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [hj0]
    have e3 : 2 * Real.exp (-(γ * 2 ^ j0 / 2)) / (γ * 2 ^ j0) = 2 / u * Real.exp (-(u / 2)) := by
      rw [hu]; ring
    rw [e3]
    calc ENNReal.ofReal ((j0 : ℝ) + 1) + ∑' r : ℕ, ENNReal.ofReal (Real.exp (-(u * 2 ^ r)))
        ≤ ENNReal.ofReal ((j0 : ℝ) + 1) + ENNReal.ofReal (2 / u * Real.exp (-(u / 2))) :=
          add_le_add le_rfl hd0
      _ = ENNReal.ofReal ((j0 : ℝ) + 1 + 2 / u * Real.exp (-(u / 2))) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  · -- expected cost
    have hind : ∀ j, Measurable[m0] ((reach j).indicator
        fun _ : Ω => ENNReal.ofReal (2 * 2 ^ j + 2 * K)) := fun j =>
      measurable_const.indicator (hrm j)
    calc ∫⁻ ω, τ ω ∂μ ≤ ∫⁻ ω, (ENNReal.ofReal Ninit +
          ∑' j, (reach j).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ j + 2 * K)) ω) ∂μ :=
          lintegral_mono hτ
      _ = ENNReal.ofReal Ninit + ∑' j, ENNReal.ofReal (2 * 2 ^ j + 2 * K) * μ (reach j) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun j => (hind j).aemeasurable]
          congr 1
          refine tsum_congr fun j => ?_
          rw [lintegral_indicator (hrm j), setLIntegral_const]
      _ ≤ ENNReal.ofReal Ninit + (∑ j ∈ range (j0 + 1), ENNReal.ofReal (2 * 2 ^ j + 2 * K)
            + ∑' r, ENNReal.ofReal (2 * 2 ^ (r + (j0 + 1)) + 2 * K)
                * ENNReal.ofReal (Real.exp (-(u * 2 ^ r)))) :=
          add_le_add le_rfl (hsplit fun j => ENNReal.ofReal (2 * 2 ^ j + 2 * K))
      _ ≤ ENNReal.ofReal Ninit + (ENNReal.ofReal (4 * 2 ^ j0 + 2 * K * (j0 + 1))
            + ENNReal.ofReal ((8 / γ + 4 * K / (γ * 2 ^ j0)) * Real.exp (-(γ * 2 ^ j0 / 2)))) := by
          refine add_le_add le_rfl (add_le_add ?_ ?_)
          · rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
            have hgeo : ∀ n : ℕ, ∑ j ∈ range n, (2 : ℝ) ^ j = 2 ^ n - 1 := by
              intro n
              induction n with
              | zero => simp
              | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
            rw [hgeo, pow_succ]
            push_cast
            have : (0 : ℝ) < 2 ^ j0 := by positivity
            nlinarith
          · have e : ∀ r : ℕ, ENNReal.ofReal (2 * 2 ^ (r + (j0 + 1)) + 2 * K)
                * ENNReal.ofReal (Real.exp (-(u * 2 ^ r)))
                = ENNReal.ofReal (4 * 2 ^ j0) * ENNReal.ofReal (2 ^ r * Real.exp (-(u * 2 ^ r)))
                  + ENNReal.ofReal (2 * K) * ENNReal.ofReal (Real.exp (-(u * 2 ^ r))) := by
              intro r
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
                  (by positivity)]
              congr 1
              rw [pow_add, pow_succ]
              ring
            simp_rw [e]
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
            have e4 : (8 / γ + 4 * K / (γ * 2 ^ j0)) * Real.exp (-(γ * 2 ^ j0 / 2))
                = 4 * 2 ^ j0 * (2 / u * Real.exp (-(u / 2)))
                  + 2 * K * (2 / u * Real.exp (-(u / 2))) := by
              rw [hu]
              have : (0 : ℝ) < 2 ^ j0 := by positivity
              field_simp
              ring
            rw [e4]
            have hc0 : (0 : ℝ) ≤ 2 / u * Real.exp (-(u / 2)) := by positivity
            have h40 : (0 : ℝ) ≤ 4 * 2 ^ j0 := by positivity
            have h2K : (0 : ℝ) ≤ 2 * K := by positivity
            refine (add_le_add (mul_le_mul' le_rfl hd1) (mul_le_mul' le_rfl hd0)).trans
              (le_of_eq ?_)
            rw [ENNReal.ofReal_add (mul_nonneg h40 hc0) (mul_nonneg h2K hc0),
              ENNReal.ofReal_mul h40, ENNReal.ofReal_mul h2K]
      _ = ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * K * (j0 + 1)
            + (8 / γ + 4 * K / (γ * 2 ^ j0)) * Real.exp (-(γ * 2 ^ j0 / 2))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add hN (by positivity)]
          congr 1
          ring
  · -- tail bound: exceeding the cost through epoch `j` requires reaching epoch `j+1`
    intro j hj
    refine (measure_mono ?_).trans (hq j hj)
    intro ω hω
    by_contra hnot
    have hω' : ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * K * (j + 1)) < τ ω := hω
    have hzero : ∀ i, j + 1 ≤ i → ω ∉ reach i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hnot
      | succ i _ ih => exact fun h => ih (hanti i h)
    have hsum : ∑' i, (reach i).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ i + 2 * K)) ω
        ≤ ∑ i ∈ range (j + 1), ENNReal.ofReal (2 * 2 ^ i + 2 * K) := by
      rw [tsum_eq_sum (s := range (j + 1)) fun i hi => by
        rw [Set.indicator_of_notMem (hzero i (by
          rw [mem_range, not_lt] at hi; exact hi))]]
      refine sum_le_sum fun i _ => ?_
      exact Set.indicator_le_self' (fun _ _ => zero_le) ω
    have hbound : τ ω ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * K * (j + 1)) := by
      refine (hτ ω).trans ?_
      refine (add_le_add le_rfl hsum).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity,
        ← ENNReal.ofReal_add hN (sum_nonneg fun i _ => by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      have hgeo : ∀ n : ℕ, ∑ j ∈ range n, (2 : ℝ) ^ j = 2 ^ n - 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
      rw [hgeo, pow_succ]
      push_cast
      have : (0 : ℝ) < 2 ^ j := by positivity
      nlinarith
    exact absurd hω' (not_lt.mpr hbound)

end Cost

/-! ### The fallback portfolio and the score cap `eq:c9-score-cap` -/

section Fallback

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Fallback portfolio.**  Let `y_*` be a global maximizer of the pilot `c`, retained by
`S`, and `p_z = e_{y_*}` for every outsider.  Then `p_z ∈ Δ(S)`, the pilot margin is at
least `ε`, and with the uniform allocation the contrast score is at most `2K/ε²`
(`eq:c9-score-cap`). -/
theorem c9_score_cap [Nonempty ι] {S : Finset ι} {ystar z : ι} (hy : ystar ∈ S) (hz : z ∉ S)
    {c : ι → ℝ} (hmax : ∀ i, c i ≤ c ystar) {ε : ℝ} (hε : 0 < ε) :
    IsMix S (fun i => if i = ystar then 1 else 0) ∧
    ε ≤ ε - ∑ i, contrast (fun i => if i = ystar then 1 else 0) z i * c i ∧
    cscore (contrast (fun i => if i = ystar then 1 else 0) z)
        (fun _ => 1 / (Fintype.card ι : ℝ))
        (ε - ∑ i, contrast (fun i => if i = ystar then 1 else 0) z i * c i)
      ≤ 2 * (Fintype.card ι : ℝ) / ε ^ 2 := by
  have hmix : IsMix S (fun i => if i = ystar then (1 : ℝ) else 0) := by
    refine ⟨fun i => by split_ifs <;> norm_num, fun i hi => ?_, ?_⟩
    · have : i ≠ ystar := fun h => hi (h ▸ hy)
      simp [this]
    · rw [sum_ite_eq' S ystar]; simp [hy]
  have hdot : ∑ i, contrast (fun i => if i = ystar then 1 else 0) z i * c i = c z - c ystar := by
    rw [contrast_dot hmix]
    congr 1
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' S ystar]; simp [hy]
  have hmarg : ε ≤ ε - ∑ i, contrast (fun i => if i = ystar then 1 else 0) z i * c i := by
    rw [hdot]; linarith [hmax z]
  refine ⟨hmix, hmarg, ?_⟩
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hzy : z ≠ ystar := fun h => hz (h ▸ hy)
  have hsq : ∀ i, contrast (fun i => if i = ystar then (1 : ℝ) else 0) z i ^ 2
      = (if i = z then 1 else 0) + (if i = ystar then 1 else 0) := by
    intro i
    unfold contrast
    by_cases h1 : i = z
    · have h2 : i ≠ ystar := fun h => hzy (h1.symm.trans h)
      simp [h1, hzy]
    · by_cases h2 : i = ystar
      · simp [h2, Ne.symm hzy]
      · simp [h1, h2]
  have hnum : ∑ i, contrast (fun i => if i = ystar then (1 : ℝ) else 0) z i ^ 2
      / (1 / (Fintype.card ι : ℝ)) = 2 * (Fintype.card ι : ℝ) := by
    rw [← sum_div, sum_congr rfl fun i _ => hsq i, sum_add_distrib, sum_ite_eq' univ z,
      sum_ite_eq' univ ystar]
    simp only [mem_univ, ite_true]
    rw [div_div_eq_mul_div, div_one]; ring
  unfold cscore
  rw [hnum]
  have hm0 : 0 < ε - ∑ i, contrast (fun i => if i = ystar then 1 else 0) z i * c i :=
    lt_of_lt_of_le hε hmarg
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hε.le hmarg 2)

end Fallback

/-! ### The epoch-failure bound `eq:c9-fail` -/

section Epoch

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma muhat_single (i : ι) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) :
    muhat (fun x => if x = i then 1 else 0) I N y = ybar I N y i := by
  unfold muhat
  simp

lemma vproxy_single (i : ι) (n : ι → ℕ) :
    vproxy (fun x => if x = i then (1 : ℝ) else 0) n = 1 / (n i : ℝ) := by
  unfold vproxy
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (mem_univ i) h

/-- The validation test `eq:c9-test` of a frozen portfolio at threshold `T`. -/
def Accept {A : Type*} (supp : A → Finset ι) (ε T : ℝ) (a : A) (p : ι → ι → ℝ)
    (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ z, z ∉ supp a →
    muhat (contrast (p z) z) I N y + Real.sqrt (vproxy (contrast (p z) z) (cnt I N) * T / 2) ≤ ε

/-- Pilot deviation (`eq:c9-pilot-failure`, one coordinate, each side): if the pilot
samples terminal `i` at least `n/K` times, then on any history event `R`,
`P(R ∩ {c_i - θ_i ≥ ε/8})` and `P(R ∩ {c_i - θ_i ≤ -ε/8})` are at most
`exp (-n ε² / (32 K)) P(R)`. -/
lemma pilot_dev [IsFiniteMeasure μ] {Pf : Filtration ℕ m0} {Yp : ℕ → Ω → ℝ} {θ : ι → ℝ}
    {Ip : Ω → ℕ → ι} {Np : Ω → ℕ} (hCp : Contract μ Pf Yp θ Ip Np)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {n K ε : ℝ} (hn : 0 < n) (hK : 0 < K) (hε : 0 ≤ ε)
    (hNp : ∀ ω i, n / K ≤ (cnt (Ip ω) (Np ω) i : ℝ)) {R : Set Ω}
    (hR : MeasurableSet[Pf 0] R) (i : ι) :
    μ (R ∩ {ω | ε / 8 ≤ ybar (Ip ω) (Np ω) (fun t => Yp t ω) i - θ i})
        ≤ ENNReal.ofReal (Real.exp (-(n * ε ^ 2 / (32 * K)))) * μ R ∧
    μ (R ∩ {ω | ybar (Ip ω) (Np ω) (fun t => Yp t ω) i - θ i ≤ -(ε / 8)})
        ≤ ENNReal.ofReal (Real.exp (-(n * ε ^ 2 / (32 * K)))) * μ R := by
  have hcpos : ∀ ω, (0 : ℝ) < (cnt (Ip ω) (Np ω) i : ℝ) := fun ω =>
    lt_of_lt_of_le (div_pos hn hK) (hNp ω i)
  have hpos : ∀ ω x, (fun (_ : Ω) (x : ι) => if x = i then (1 : ℝ) else 0) ω x ≠ 0 →
      0 < cnt (Ip ω) (Np ω) x := by
    intro ω x hx
    by_cases hxi : x = i
    · rw [hxi]; exact_mod_cast hcpos ω
    · exact absurd (by simp [hxi]) hx
  have hs : ∀ f : ι → ℝ, ∑ x, (if x = i then (1 : ℝ) else 0) * f x = f i := by
    intro f; simp
  have hR0 : MeasurableSet[m0] R := Pf.le 0 _ hR
  have hbound : ∫⁻ ω in R, ENNReal.ofReal (Real.exp (-2 * (ε / 8) ^ 2
        / vproxy (fun x => if x = i then (1 : ℝ) else 0) (cnt (Ip ω) (Np ω)))) ∂μ
      ≤ ENNReal.ofReal (Real.exp (-(n * ε ^ 2 / (32 * K)))) * μ R := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hR0 fun ω _ => ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [vproxy_single, div_div_eq_mul_div, div_one]
    have h1 := hNp ω i
    have h2 : n * ε ^ 2 / (32 * K) = ε ^ 2 / 32 * (n / K) := by ring
    have h3 : ε ^ 2 / 32 * (n / K) ≤ ε ^ 2 / 32 * (cnt (Ip ω) (Np ω) i : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [h2]
    nlinarith
  have hu : Measurable[Pf 0] fun _ : Ω => ε / 8 := measurable_const
  have h1 := c9_hoeffding_tail hCp hθ (g := fun _ x => if x = i then (1 : ℝ) else 0)
    (fun _ => measurable_const) hpos hu (fun _ => by positivity) hR
  have h2 := c9_hoeffding_tail_neg hCp hθ (g := fun _ x => if x = i then (1 : ℝ) else 0)
    (fun _ => measurable_const) hpos hu (fun _ => by positivity) hR
  simp only [muhat_single, hs] at h1 h2
  exact ⟨h1.trans hbound, h2.trans hbound⟩

/-- Variance proxy under the score cap: with counts `≥ n w` on the used coordinates and
contrast score at most `cap`, `v ≤ cap · m² / n`. -/
lemma vproxy_le_cap {g w : ι → ℝ} {cntv : ι → ℕ} {n m cap : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hw : ∀ i, g i ≠ 0 → 0 < w i ∧ n * w i ≤ (cntv i : ℝ)) (hs : cscore g w m ≤ cap) :
    vproxy g cntv ≤ cap * m ^ 2 / n := by
  have h1 : vproxy g cntv ≤ (∑ i, g i ^ 2 / w i) / n := by
    unfold vproxy
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    by_cases hg : g i = 0
    · simp [hg]
    · obtain ⟨hwi, hci⟩ := hw i hg
      rw [div_div, mul_comm (w i) n]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hn hwi) hci
  have hm2 : 0 < m ^ 2 := by positivity
  have h2 : ∑ i, g i ^ 2 / w i = cscore g w m * m ^ 2 := by
    unfold cscore
    rw [div_mul_cancel₀ _ hm2.ne']
  rw [h2] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ hn.le)
  exact mul_le_mul_of_nonneg_right hs hm2.le

/-- On a good pilot with no validation deviation the test accepts (deterministic core of
`eq:c9-fail`): if `‖c - θ‖_∞ ≤ ε/8`, the gate `m ≥ ε/2` holds, `v ≤ (2K/ε²) m²/n`,
`n ≥ D T` with `D = 32K/ε²`, and `\hat μ - g^⊤ θ < m/4`, then
`\hat μ + √(v T / 2) ≤ ε`. -/
lemma accept_of_good {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) {z : ι} (hz : z ∉ S)
    {c θ : ι → ℝ} {ε n T K v mh : ℝ} (hε : 0 < ε) (hn : 0 < n) (hT : 0 ≤ T) (hK : 0 < K)
    (hc : ∀ i, |c i - θ i| ≤ ε / 8)
    (hgate : ε / 2 ≤ ε - ∑ i, contrast p z i * c i)
    (hv0 : 0 ≤ v)
    (hv : v ≤ 2 * K / ε ^ 2 * (ε - ∑ i, contrast p z i * c i) ^ 2 / n)
    (hnT : 32 * K / ε ^ 2 * T ≤ n)
    (hdev : mh - ∑ i, contrast p z i * θ i < (ε - ∑ i, contrast p z i * c i) / 4) :
    mh + Real.sqrt (v * T / 2) ≤ ε := by
  have hmarg := c9_margin_true hp hz hc hgate
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ε - ∑ i, contrast p z i * c i := ⟨_, rfl⟩
  rw [← hm] at hgate hv hdev hmarg
  have hm0 : 0 < m := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  -- the radius is at most m/4
  have hrad : v * T / 2 ≤ (m / 4) ^ 2 := by
    have h1 : v * T ≤ 2 * K / ε ^ 2 * m ^ 2 / n * T := mul_le_mul_of_nonneg_right hv hT
    have h2 : 2 * K / ε ^ 2 * m ^ 2 / n * T = m ^ 2 / 16 * (32 * K / ε ^ 2 * T / n) := by
      field_simp
      ring
    have h3 : 32 * K / ε ^ 2 * T / n ≤ 1 := by
      rw [div_le_one hn]; exact hnT
    have h4 : m ^ 2 / 16 * (32 * K / ε ^ 2 * T / n) ≤ m ^ 2 / 16 * 1 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (m / 4) ^ 2 = m ^ 2 / 16 := by ring
    have h6 : 0 ≤ v * T := mul_nonneg hv0 hT
    rw [h5]
    linarith
  have hsqrt : Real.sqrt (v * T / 2) ≤ m / 4 := by
    calc Real.sqrt (v * T / 2) ≤ Real.sqrt ((m / 4) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = m / 4 := Real.sqrt_sq (by positivity)
  linarith

/-- **The epoch-failure bound `eq:c9-fail`.**  One epoch with a pilot block (`Pf`) sampling
every terminal at least `n/K` times and a validation block (`ℱ`) whose frozen candidate
passes the gate, has counts `≥ n w` on its used coordinates and score at most `2K/ε²`.
If `n ≥ D T` with `D = 32K/ε²`, then on every event `R` in the history of both blocks,
`P(R ∩ {the test fails}) ≤ 3K exp (-n/D) P(R)`. -/
theorem c9_epoch_fail [IsFiniteMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε n T : ℝ} (hε : 0 < ε) (hn : 0 < n) (hT : 0 ≤ T)
    (hnT : 32 * (Fintype.card ι : ℝ) / ε ^ 2 * T ≤ n)
    {Pf : Filtration ℕ m0} {Yp : ℕ → Ω → ℝ} {Ip : Ω → ℕ → ι} {Np : Ω → ℕ}
    (hCp : Contract μ Pf Yp θ Ip Np)
    (hNp : ∀ ω i, n / (Fintype.card ι : ℝ) ≤ (cnt (Ip ω) (Np ω) i : ℝ))
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {I : Ω → ℕ → ι} {N : Ω → ℕ}
    (hC : Contract μ ℱ Y θ I N)
    (hpil : ∀ i, Measurable[ℱ 0] fun ω => ybar (Ip ω) (Np ω) (fun t => Yp t ω) i)
    {act : Ω → A} (hact : ∀ a, MeasurableSet[ℱ 0] {ω | act ω = a})
    {p : Ω → ι → ι → ℝ} (hp : ∀ z y, Measurable[ℱ 0] fun ω => p ω z y)
    (hmix : ∀ ω z, z ∉ supp (act ω) → IsMix (supp (act ω)) (p ω z))
    {w : Ω → ι → ℝ}
    (hgate : ∀ ω z, z ∉ supp (act ω) → ε / 2 ≤ ε - ∑ i, contrast (p ω z) z i
      * ybar (Ip ω) (Np ω) (fun t => Yp t ω) i)
    (hw : ∀ ω z, z ∉ supp (act ω) → ∀ i, contrast (p ω z) z i ≠ 0 →
      0 < w ω i ∧ n * w ω i ≤ (cnt (I ω) (N ω) i : ℝ))
    (hscore : ∀ ω z, z ∉ supp (act ω) → cscore (contrast (p ω z) z) (w ω)
      (ε - ∑ i, contrast (p ω z) z i * ybar (Ip ω) (Np ω) (fun t => Yp t ω) i)
        ≤ 2 * (Fintype.card ι : ℝ) / ε ^ 2)
    {R : Set Ω} (hRp : MeasurableSet[Pf 0] R) (hRv : MeasurableSet[ℱ 0] R) :
    μ (R ∩ {ω | ¬ Accept supp ε T (act ω) (p ω) (I ω) (N ω) (fun t => Y t ω)})
      ≤ ENNReal.ofReal (3 * (Fintype.card ι : ℝ)
          * Real.exp (-(n * ε ^ 2 / (32 * (Fintype.card ι : ℝ))))) * μ R := by
  classical
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  rw [← hKdef] at hnT hNp hscore ⊢
  have hK : 0 < K := by rw [hKdef]; exact_mod_cast Fintype.card_pos
  obtain ⟨c, hcdef⟩ : ∃ c : Ω → ι → ℝ,
      c = fun ω i => ybar (Ip ω) (Np ω) (fun t => Yp t ω) i := ⟨_, rfl⟩
  have hcm : ∀ i, Measurable[ℱ 0] fun ω => c ω i := fun i => by rw [hcdef]; exact hpil i
  have hgate' : ∀ ω z, z ∉ supp (act ω) → ε / 2 ≤ ε - ∑ i, contrast (p ω z) z i * c ω i := by
    rw [hcdef]; exact hgate
  have hscore' : ∀ ω z, z ∉ supp (act ω) → cscore (contrast (p ω z) z) (w ω)
      (ε - ∑ i, contrast (p ω z) z i * c ω i) ≤ 2 * K / ε ^ 2 := by
    rw [hcdef]; exact hscore
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = Real.exp (-(n * ε ^ 2 / (32 * K))) := ⟨_, rfl⟩
  have he10 : 0 < e1 := by rw [he1]; exact Real.exp_pos _
  rw [← he1]
  -- pilot deviations
  have hpd := fun i => pilot_dev hCp hθ hn hK hε.le hNp hRp i
  rw [← he1] at hpd
  -- validation deviations, one frozen contrast per terminal `z`
  obtain ⟨g, hgdef⟩ : ∃ g : ι → Ω → ι → ℝ, g = fun z ω x =>
      if z ∈ supp (act ω) then 0 else contrast (p ω z) z x := ⟨_, rfl⟩
  have hgm : ∀ z x, Measurable[ℱ 0] fun ω => g z ω x := by
    intro z x
    rw [hgdef]
    refine measurable_dep (J := act) (f := fun a ω =>
      if z ∈ supp a then 0 else contrast (p ω z) z x) hact fun a => ?_
    by_cases h : z ∈ supp a
    · simp only [ite_eq_left h]; exact measurable_const
    · simp only [ite_eq_right h]
      unfold contrast
      exact measurable_const.sub (hp z x)
  have hgω : ∀ z ω, z ∉ supp (act ω) → g z ω = contrast (p ω z) z := by
    intro z ω h
    rw [hgdef]
    funext x
    simp only [ite_eq_right h]
  have hgpos : ∀ z ω x, g z ω x ≠ 0 → 0 < cnt (I ω) (N ω) x := by
    intro z ω x hx
    by_cases h : z ∈ supp (act ω)
    · exfalso; apply hx; rw [hgdef]; simp only [ite_eq_left h]
    · rw [hgω z ω h] at hx
      obtain ⟨h1, h2⟩ := hw ω z h x hx
      have : (0 : ℝ) < (cnt (I ω) (N ω) x : ℝ) := lt_of_lt_of_le (mul_pos hn h1) h2
      exact_mod_cast this
  obtain ⟨u, hudef⟩ : ∃ u : ι → Ω → ℝ, u = fun z ω =>
      max ((ε - ∑ x, g z ω x * c ω x) / 4) 0 := ⟨_, rfl⟩
  have hum : ∀ z, Measurable[ℱ 0] (u z) := fun z => by
    rw [hudef]
    exact ((measurable_const.sub (Finset.measurable_sum _ fun x _ =>
      (hgm z x).mul (hcm x))).div_const 4).max measurable_const
  have hu0 : ∀ z ω, 0 ≤ u z ω := fun z ω => by rw [hudef]; exact le_max_right _ _
  obtain ⟨Az, hAz⟩ : ∃ Az : ι → Set Ω, Az = fun z =>
      (R ∩ {ω | ∀ i, |c ω i - θ i| ≤ ε / 8}) ∩ {ω | z ∉ supp (act ω)} := ⟨_, rfl⟩
  have hGm : MeasurableSet[ℱ 0] {ω | ∀ i, |c ω i - θ i| ≤ ε / 8} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (continuous_abs.measurable.comp ((hcm i).sub_const (θ i))) measurable_const
  have hAzm : ∀ z, MeasurableSet[ℱ 0] (Az z) := fun z => by
    rw [hAz]
    exact (hRv.inter hGm).inter (measurableSet_dep hact fun a => z ∉ supp a)
  -- facts on `Az z`
  have hfacts : ∀ z ω, ω ∈ Az z →
      u z ω = (ε - ∑ x, contrast (p ω z) z x * c ω x) / 4 ∧
      0 < vproxy (g z ω) (cnt (I ω) (N ω)) ∧
      vproxy (g z ω) (cnt (I ω) (N ω))
        ≤ 2 * K / ε ^ 2 * (ε - ∑ x, contrast (p ω z) z x * c ω x) ^ 2 / n := by
    intro z ω hω
    rw [hAz] at hω
    have hz : z ∉ supp (act ω) := hω.2
    have hg := hgate' ω z hz
    have hm0 : 0 < ε - ∑ x, contrast (p ω z) z x * c ω x := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hudef]
      simp only [hgω z ω hz]
      exact max_eq_left (by positivity)
    · have h1 : g z ω z = 1 := by rw [hgω z ω hz]; exact contrast_self (hmix ω z hz) hz
      exact vproxy_pos (z := z) (by rw [h1]; exact one_ne_zero)
        (hgpos z ω z (by rw [h1]; exact one_ne_zero))
    · rw [hgω z ω hz]
      exact vproxy_le_cap hn hm0 (hw ω z hz) (hscore' ω z hz)
  have hvd : ∀ z, μ (Az z ∩ {ω | u z ω ≤ muhat (g z ω) (I ω) (N ω) (fun t => Y t ω)
        - ∑ x, g z ω x * θ x}) ≤ ENNReal.ofReal e1 * μ R := by
    intro z
    have h := c9_hoeffding_tail hC hθ (hgm z) (hgpos z) (hum z) (hu0 z) (hAzm z)
    refine h.trans ?_
    calc ∫⁻ ω in Az z, ENNReal.ofReal (Real.exp (-2 * u z ω ^ 2
            / vproxy (g z ω) (cnt (I ω) (N ω)))) ∂μ
        ≤ ∫⁻ _ω in Az z, ENNReal.ofReal e1 ∂μ := by
          refine setLIntegral_mono' (ℱ.le 0 _ (hAzm z)) fun ω hω => ?_
          obtain ⟨hu', hv0, hv⟩ := hfacts z ω hω
          rw [hAz] at hω
          have hg := hgate' ω z hω.2
          refine ENNReal.ofReal_le_ofReal ?_
          rw [he1]
          refine Real.exp_le_exp.mpr ?_
          rw [hu']
          obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ε - ∑ x, contrast (p ω z) z x * c ω x := ⟨_, rfl⟩
          rw [← hm] at hv hg ⊢
          generalize vproxy (g z ω) (cnt (I ω) (N ω)) = v at hv0 hv
          have hm0 : 0 < m := by linarith
          -- n ε² / (16 K) ≤ 2 (m/4)² / v
          have h1 : n * ε ^ 2 / (16 * K) * v ≤ 2 * (m / 4) ^ 2 := by
            have h2 : n * ε ^ 2 / (16 * K) * v
                ≤ n * ε ^ 2 / (16 * K) * (2 * K / ε ^ 2 * m ^ 2 / n) :=
              mul_le_mul_of_nonneg_left hv (by positivity)
            have h3 : n * ε ^ 2 / (16 * K) * (2 * K / ε ^ 2 * m ^ 2 / n) = 2 * (m / 4) ^ 2 := by
              field_simp
              ring
            linarith
          have h4 : n * ε ^ 2 / (16 * K) ≤ 2 * (m / 4) ^ 2 / v := by
            rw [le_div_iff₀ hv0]; exact h1
          have h5 : n * ε ^ 2 / (32 * K) ≤ n * ε ^ 2 / (16 * K) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            linarith
          have h6 : -2 * (m / 4) ^ 2 / v = -(2 * (m / 4) ^ 2 / v) := by ring
          rw [h6]
          linarith
      _ = ENNReal.ofReal e1 * μ (Az z) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal e1 * μ R := by
          refine mul_le_mul' le_rfl (measure_mono ?_)
          rw [hAz]
          exact fun ω hω => hω.1.1
  -- the failure event is covered by the deviation events
  have hcover : R ∩ {ω | ¬ Accept supp ε T (act ω) (p ω) (I ω) (N ω) (fun t => Y t ω)}
      ⊆ (⋃ i ∈ (univ : Finset ι), (R ∩ {ω | ε / 8 ≤ c ω i - θ i})
            ∪ (R ∩ {ω | c ω i - θ i ≤ -(ε / 8)}))
        ∪ ⋃ z ∈ (univ : Finset ι), Az z ∩ {ω | u z ω ≤
            muhat (g z ω) (I ω) (N ω) (fun t => Y t ω) - ∑ x, g z ω x * θ x} := by
    rintro ω ⟨hωR, hfail⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hn1, hn2⟩ := hnot
    have hG : ∀ i, |c ω i - θ i| ≤ ε / 8 := by
      intro i
      rw [abs_le]
      constructor
      · by_contra h
        rw [not_le] at h
        exact hn1 (Set.mem_biUnion (mem_univ i) (Or.inr ⟨hωR, h.le⟩))
      · by_contra h
        rw [not_le] at h
        exact hn1 (Set.mem_biUnion (mem_univ i) (Or.inl ⟨hωR, h.le⟩))
    apply hfail
    intro z hz
    have hωA : ω ∈ Az z := by rw [hAz]; exact ⟨⟨hωR, hG⟩, hz⟩
    obtain ⟨hu', hv0, hv⟩ := hfacts z ω hωA
    have hdev : ¬ u z ω ≤ muhat (g z ω) (I ω) (N ω) (fun t => Y t ω) - ∑ x, g z ω x * θ x :=
      fun h => hn2 (Set.mem_biUnion (mem_univ z) ⟨hωA, h⟩)
    rw [not_le, hu'] at hdev
    rw [hgω z ω hz] at hdev hv0 hv
    exact accept_of_good (hmix ω z hz) hz hε hn hT hK hG (hgate' ω z hz) hv0.le hv hnT hdev
  have hpd' : ∀ i, μ ((R ∩ {ω | ε / 8 ≤ c ω i - θ i}) ∪ (R ∩ {ω | c ω i - θ i ≤ -(ε / 8)}))
      ≤ ENNReal.ofReal e1 * μ R + ENNReal.ofReal e1 * μ R := by
    intro i
    have h := hpd i
    rw [hcdef]
    exact (measure_union_le _ _).trans (add_le_add h.1 h.2)
  calc μ (R ∩ {ω | ¬ Accept supp ε T (act ω) (p ω) (I ω) (N ω) (fun t => Y t ω)})
      ≤ μ ((⋃ i ∈ (univ : Finset ι), (R ∩ {ω | ε / 8 ≤ c ω i - θ i})
            ∪ (R ∩ {ω | c ω i - θ i ≤ -(ε / 8)}))
        ∪ ⋃ z ∈ (univ : Finset ι), Az z ∩ {ω | u z ω ≤
            muhat (g z ω) (I ω) (N ω) (fun t => Y t ω) - ∑ x, g z ω x * θ x}) :=
        measure_mono hcover
    _ ≤ ∑ _i ∈ (univ : Finset ι), (ENNReal.ofReal e1 * μ R + ENNReal.ofReal e1 * μ R)
          + ∑ _z ∈ (univ : Finset ι), ENNReal.ofReal e1 * μ R := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · exact (measure_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => hpd' i)
        · exact (measure_biUnion_finset_le _ _).trans (sum_le_sum fun z _ => hvd z)
    _ = ENNReal.ofReal (3 * K * e1) * μ R := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), hKdef,
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        ring

end Epoch

/-! ### Theorem `thm:c9-completion` -/

section Completion

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem `thm:c9-completion` (safety, almost-sure completion, explicit total cost).**

Policy model (see the file header): epoch `j` has `n_j = 2^j`, a pilot block
`(Pf j, Yp j, Ip j, Np j)` sampling each terminal at least `n_j/K` times, pilot means
`c_j = ybar …`, and a validation block `(ℱ j, Y j, I j, N j)` whose history contains the
pilot, with frozen candidate `(act j, p j, w j)` passing the gate, with counts `≥ n_j w`
on used coordinates and score `≤ 2K/ε²` (true for the smallest score among candidates
containing the fallback).  `T_j ∈ [log (1/α_j), log (1/α_j) + 1]`,
`α_j = δ/((j+1)(j+2))`; the epoch returns iff the test `Accept` passes, otherwise the next
epoch is reached.  One epoch costs `Np j + N j ≤ 2·2^j + 2K` observations.

With `D = 32K/ε²`, `γ = 1/(2D)`, `A_0 = log (2/δ) + 1` and any `j_0 ≥ 1` satisfying
`eq:c9-j0` (it exists: `c9_j0_exists`; in particular the first one), `t_0 = 2^{j_0}`,
`e_0 = e^{-γ t_0/2}`:

1. the returned action is incorrect with probability at most `δ`;
2. the policy returns almost surely;
3. `E[H] ≤ j_0 + 1 + 2 e_0/(γ t_0)` (`eq:c9-epochs`);
4. `E[τ] ≤ N_init + 4 t_0 + 2K(j_0+1) + (8/γ + 4K/(γ t_0)) e_0` (`eq:c9-total-cost`);
5. `P(τ > N_init + 4·2^j + 2K(j+1)) ≤ e^{-γ 2^j}` for `j ≥ j_0` (`eq:c9-cost-tail`).

The bounds are uniform in `θ`, the support family and the planner. -/
theorem c9_completion [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (Pf : ℕ → Filtration ℕ m0) (Yp : ℕ → ℕ → Ω → ℝ) (Ip : ℕ → Ω → ℕ → ι) (Np : ℕ → Ω → ℕ)
    (hCp : ∀ j, Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hNp : ∀ j ω i, (2 : ℝ) ^ j / (Fintype.card ι : ℝ) ≤ (cnt (Ip j ω) (Np j ω) i : ℝ))
    (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι) (N : ℕ → Ω → ℕ)
    (hC : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (hpil : ∀ j i, Measurable[ℱ j 0] fun ω => ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[ℱ j 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ) (hp : ∀ j z y, Measurable[ℱ j 0] fun ω => p j ω z y)
    (hmix : ∀ j ω z, z ∉ supp (act j ω) → IsMix (supp (act j ω)) (p j ω z))
    (w : ℕ → Ω → ι → ℝ)
    (hgate : ∀ j ω z, z ∉ supp (act j ω) → ε / 2 ≤ ε - ∑ i, contrast (p j ω z) z i
      * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (hw : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, contrast (p j ω z) z i ≠ 0 →
      0 < w j ω i ∧ (2 : ℝ) ^ j * w j ω i ≤ (cnt (I j ω) (N j ω) i : ℝ))
    (hscore : ∀ j ω z, z ∉ supp (act j ω) → cscore (contrast (p j ω z) z) (w j ω)
      (ε - ∑ i, contrast (p j ω z) z i * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
        ≤ 2 * (Fintype.card ι : ℝ) / ε ^ 2)
    (reach : ℕ → Set Ω) (hreachp : ∀ j, MeasurableSet[Pf j 0] (reach j))
    (hreachv : ∀ j, MeasurableSet[ℱ j 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ j : ℕ, Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ) ≤ T j)
    (hT2 : ∀ j : ℕ, T j ≤ Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ) + 1)
    (hfail : ∀ j, reach (j + 1) ⊆ reach j ∩
      {ω | ¬ Accept supp ε (T j) (act j ω) (p j ω) (I j ω) (N j ω) (fun t => Y j t ω)})
    (hcost : ∀ j ω, ((Np j ω : ℝ) + (N j ω : ℝ)) ≤ 2 * 2 ^ j + 2 * (Fintype.card ι : ℝ))
    {Ninit : ℝ} (hNinit : 0 ≤ Ninit) {j0 : ℕ} (hj0 : 1 ≤ j0)
    (hj0' : 32 * (Fintype.card ι : ℝ) / ε ^ 2 *
        max (Real.log (2 / δ) + 1 + 2 * j0 * Real.log 2)
          (2 * Real.log (3 * (Fintype.card ι : ℝ))) ≤ 2 ^ j0) :
    -- 1. safety
    μ (⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        Accept supp ε (T j) (act j ω) (p j ω) (I j ω) (N j ω) (fun t => Y j t ω)})
      ≤ ENNReal.ofReal δ ∧
    -- 2. almost-sure return
    μ (⋂ j, reach j) = 0 ∧
    -- 3. expected number of reached epochs
    ∫⁻ ω, ∑' j, (reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0 / 2))
          / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0)) ∧
    -- 4. expected total cost
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω) ∂μ
      ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * (Fintype.card ι : ℝ) * (j0 + 1)
          + (8 / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)))
              + 4 * (Fintype.card ι : ℝ) / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0))
            * Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0 / 2))) ∧
    -- 5. cost tail
    ∀ j, j0 ≤ j →
      μ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (Fintype.card ι : ℝ) * (j + 1))
          < ENNReal.ofReal Ninit + ∑' i, (reach i).indicator
              (fun ω => ENNReal.ofReal ((Np i ω : ℝ) + (N i ω : ℝ))) ω}
        ≤ ENNReal.ofReal (Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j))) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  rw [← hKdef] at hNp hscore hcost hj0' ⊢
  have hK1 : 1 ≤ K := by rw [hKdef]; exact_mod_cast Fintype.card_pos
  have hK : 0 < K := by linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 32 * K / ε ^ 2 := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDdef]; positivity
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = ε ^ 2 / (64 * K) := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; positivity
  have hγD : γ = 1 / (2 * D) := by rw [hγdef, hDdef]; field_simp; ring
  rw [← hDdef] at hj0'
  rw [← hγdef]
  have hA0 : 0 ≤ Real.log (2 / δ) + 1 := by
    have : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    linarith
  have hT0 : ∀ j : ℕ, 0 ≤ T j := by
    intro j
    refine le_trans (Real.log_nonneg ?_) (hT1 j)
    rw [le_div_iff₀ hδ0]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  -- safety
  have hsafe := c9_safety (μ := μ) supp hθ hε.le hδ0 hδ1 ℱ Y I N hC act hact p hp hmix
    (fun j ω z hz i hi => by
      obtain ⟨h1, h2⟩ := hw j ω z hz i hi
      have : (0 : ℝ) < (cnt (I j ω) (N j ω) i : ℝ) :=
        lt_of_lt_of_le (mul_pos (by positivity) h1) h2
      exact_mod_cast this) reach hreachv T hT1
  -- reach probabilities
  have hpersist := c9_j0_persist hD.le hA0 hj0 hj0'
  have hq : ∀ j, j0 ≤ j → μ (reach (j + 1)) ≤ ENNReal.ofReal (Real.exp (-(γ * 2 ^ j))) := by
    intro j hj
    have hper := hpersist j hj
    have h1 : D * (Real.log (2 / δ) + 1 + 2 * j * Real.log 2) ≤ 2 ^ j :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le).trans hper
    have h2 : D * (2 * Real.log (3 * K)) ≤ 2 ^ j :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hD.le).trans hper
    have hTj : T j ≤ Real.log (2 / δ) + 1 + 2 * j * Real.log 2 :=
      (hT2 j).trans (c9_T_bound hδ0 j)
    have hnT : 32 * K / ε ^ 2 * T j ≤ 2 ^ j := by
      rw [← hDdef]
      exact (mul_le_mul_of_nonneg_left hTj hD.le).trans h1
    have hep := c9_epoch_fail (μ := μ) supp hθ hε (n := 2 ^ j) (by positivity) (hT0 j)
      (by rw [← hKdef]; exact hnT) (hCp j) (by rw [← hKdef]; exact hNp j) (hC j) (hpil j)
      (hact j) (hp j) (hmix j) (hgate j) (hw j) (by rw [← hKdef]; exact hscore j)
      (hreachp j) (hreachv j)
    rw [← hKdef] at hep
    calc μ (reach (j + 1)) ≤ μ (reach j ∩ {ω | ¬ Accept supp ε (T j) (act j ω) (p j ω)
          (I j ω) (N j ω) (fun t => Y j t ω)}) := measure_mono (hfail j)
      _ ≤ ENNReal.ofReal (3 * K * Real.exp (-(2 ^ j * ε ^ 2 / (32 * K)))) * μ (reach j) := hep
      _ ≤ ENNReal.ofReal (3 * K * Real.exp (-(2 ^ j * ε ^ 2 / (32 * K)))) * 1 :=
          mul_le_mul' le_rfl prob_le_one
      _ = ENNReal.ofReal (3 * K * Real.exp (-(2 ^ j * ε ^ 2 / (32 * K)))) := mul_one _
      _ ≤ ENNReal.ofReal (Real.exp (-(γ * 2 ^ j))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h3K : 0 < 3 * K := by positivity
          have e1 : (2 : ℝ) ^ j * ε ^ 2 / (32 * K) = 2 ^ j / D := by
            rw [hDdef]; field_simp
          have e2 : γ * 2 ^ j = 2 ^ j / (2 * D) := by rw [hγD]; ring
          rw [e1, e2]
          have h4 : Real.log (3 * K) ≤ 2 ^ j / (2 * D) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          calc 3 * K * Real.exp (-(2 ^ j / D))
              = Real.exp (Real.log (3 * K)) * Real.exp (-(2 ^ j / D)) := by
                rw [Real.exp_log h3K]
            _ = Real.exp (Real.log (3 * K) - 2 ^ j / D) := by
                rw [← Real.exp_add]; congr 1
            _ ≤ Real.exp (-(2 ^ j / (2 * D))) := by
                refine Real.exp_le_exp.mpr ?_
                have e3 : (2 : ℝ) ^ j / D = 2 * (2 ^ j / (2 * D)) := by field_simp
                rw [e3]
                linarith
  -- cost
  have hrm : ∀ j, MeasurableSet[m0] (reach j) := fun j => (ℱ j).le 0 _ (hreachv j)
  have hanti : ∀ j, reach (j + 1) ⊆ reach j := fun j ω hω => (hfail j hω).1
  have hτ : ∀ ω, ENNReal.ofReal Ninit + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω
      ≤ ENNReal.ofReal Ninit +
        ∑' j, (reach j).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ j + 2 * K)) ω := by
    intro ω
    refine add_le_add le_rfl (tsum_le_tsum fun j => ?_)
    by_cases hω : ω ∈ reach j
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact ENNReal.ofReal_le_ofReal (hcost j ω)
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  obtain ⟨hret, hH, hcostb, htail⟩ :=
    c9_cost_of_reach (μ := μ) hrm hanti hγ hK.le hNinit hq hτ
  exact ⟨hsafe, hret, hH, hcostb, htail⟩

end Completion

/-! ### Non-vacuity of the observation contract -/

section NonVacuous

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The observation contract is satisfiable on every finite measure space, for every
`θ ∈ [0,1]^K`, every terminal and every block length (noiseless observations, constant
filtration), so the hypotheses of the block theorems are jointly consistent. -/
theorem contract_nonvacuous {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) (i0 : ι) (n : ℕ) :
    Contract μ (Filtration.const ℕ m0 le_rfl)
      (fun _ _ => θ i0) θ (fun _ _ => i0) (fun _ => n) where
  meas := fun _ => measurable_const
  mem := fun _ _ => hθ i0
  mean := fun _ => by
    have h : μ[(fun _ : Ω => θ i0) | m0] = fun _ => θ i0 := condExp_const le_rfl (θ i0)
    exact Filter.EventuallyEq.of_eq h
  order := fun _ _ => MeasurableSet.const _
  len := fun _ => MeasurableSet.const _

end NonVacuous

/-! ### Proposition `prop:df-lower-bound` (b): the closed-form outsider-only bound

Only the algebraic part of the proposition is formalised here.  `kp z t` and `km y t`
stand for the boundary divergences `KL_inf^+(P_z, t)` and `KL_inf^-(P_y, t)` (finite,
nonnegative).  Evaluating the inner infimum of `eq:df-char-time` at
`t_0 = max_{y ∈ S} μ_y + ε` removes the retained terms, and
`sup_w min_z w_z a_z ≤ (∑_z 1/a_z)^{-1}`; hence
`T_DF^*(P; S, ε) ≥ T_out^* = ∑_{z ∉ S} KL_inf^+(P_z, t_0)^{-1}`.

The hypothesis `max_{y ∈ S} μ_y + ε ≤ 1` is needed: in the capped case
`t_0 = 1 < max_S μ + ε` the retained sum at `t_0` does not vanish and the manuscript's
claim fails (e.g. `P_z = δ_1` for the only outsider and `P_y = Bernoulli(1 - ε/2)`
retained: `T_out^* = ∞` while `T_DF^* = 1/kl(1-ε/2, 1-ε) < ∞`). -/

section LowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `min_{z ∉ S} w_z a_z · ∑_{z ∉ S} 1/a_z ≤ 1` for `w` in the simplex and `a > 0`. -/
theorem df_outsider_core {S : Finset ι} (hSc : Sᶜ.Nonempty) {w a : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1) (ha : ∀ z ∈ Sᶜ, 0 < a z) :
    Sᶜ.inf' hSc (fun z => w z * a z) * ∑ z ∈ Sᶜ, (a z)⁻¹ ≤ 1 := by
  have h1 : ∀ z ∈ Sᶜ, Sᶜ.inf' hSc (fun z => w z * a z) * (a z)⁻¹ ≤ w z := fun z hz => by
    have h2 : Sᶜ.inf' hSc (fun z => w z * a z) ≤ w z * a z := inf'_le (fun z => w z * a z) hz
    calc Sᶜ.inf' hSc (fun z => w z * a z) * (a z)⁻¹ ≤ w z * a z * (a z)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (ha z hz).le)
      _ = w z := by rw [mul_assoc, mul_inv_cancel₀ (ha z hz).ne', mul_one]
  calc Sᶜ.inf' hSc (fun z => w z * a z) * ∑ z ∈ Sᶜ, (a z)⁻¹
      = ∑ z ∈ Sᶜ, Sᶜ.inf' hSc (fun z => w z * a z) * (a z)⁻¹ := mul_sum _ _ _
    _ ≤ ∑ z ∈ Sᶜ, w z := sum_le_sum h1
    _ ≤ ∑ i, w i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hw0 i
    _ ≤ 1 := hw1

/-- **Proposition `prop:df-lower-bound` (b), outsider-only bound** (algebraic part, with
the hypothesis `max_S μ + ε ≤ 1`): for every `w` in the simplex, the inner value
`min_{z ∉ S} inf_{t ∈ [ε,1]} (w_z KL^+(P_z,t) + ∑_{y ∈ S : μ_y > t-ε} w_y KL^-(P_y,t-ε))`
of `eq:df-char-time` is at most `(∑_{z ∉ S} KL^+(P_z,t_0)^{-1})^{-1}`; taking the supremum
over `w` gives `T_DF^* ≥ T_out^*`. -/
theorem df_outsider_bound {S : Finset ι} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {μ : ι → ℝ}
    {ε : ℝ} (kp km : ι → ℝ → ℝ) (hkp : ∀ z t, 0 ≤ kp z t) (hkm : ∀ y t, 0 ≤ km y t)
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (hμ0 : 0 ≤ S.sup' hS μ) (ht0 : S.sup' hS μ + ε ≤ 1)
    (hpos : ∀ z ∈ Sᶜ, 0 < kp z (S.sup' hS μ + ε)) :
    Sᶜ.inf' hSc (fun z => sInf ((fun t => w z * kp z t
        + ∑ y ∈ S.filter (fun y => t - ε < μ y), w y * km y (t - ε)) '' Set.Icc ε 1))
      * ∑ z ∈ Sᶜ, (kp z (S.sup' hS μ + ε))⁻¹ ≤ 1 := by
  obtain ⟨t0, ht0def⟩ : ∃ t0 : ℝ, t0 = S.sup' hS μ + ε := ⟨_, rfl⟩
  rw [← ht0def] at ht0 hpos ⊢
  have hmem : t0 ∈ Set.Icc ε 1 := ⟨by rw [ht0def]; linarith, ht0⟩
  have hempty : S.filter (fun y => t0 - ε < μ y) = ∅ := by
    rw [filter_eq_empty_iff]
    intro y hy
    have : μ y ≤ S.sup' hS μ := le_sup' μ hy
    rw [ht0def]
    linarith
  have hle : ∀ z ∈ Sᶜ, sInf ((fun t => w z * kp z t
        + ∑ y ∈ S.filter (fun y => t - ε < μ y), w y * km y (t - ε)) '' Set.Icc ε 1)
      ≤ w z * kp z t0 := by
    intro z _
    have hbdd : BddBelow ((fun t => w z * kp z t
        + ∑ y ∈ S.filter (fun y => t - ε < μ y), w y * km y (t - ε)) '' Set.Icc ε 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, -, rfl⟩
      exact add_nonneg (mul_nonneg (hw0 z) (hkp z t))
        (sum_nonneg fun y _ => mul_nonneg (hw0 y) (hkm y _))
    have h := csInf_le hbdd (Set.mem_image_of_mem _ hmem)
    simp only [hempty, sum_empty, add_zero] at h
    exact h
  obtain ⟨z0, hz0, hz0min⟩ := exists_mem_eq_inf' hSc (fun z => w z * kp z t0)
  have hinf : Sᶜ.inf' hSc (fun z => sInf ((fun t => w z * kp z t
        + ∑ y ∈ S.filter (fun y => t - ε < μ y), w y * km y (t - ε)) '' Set.Icc ε 1))
      ≤ Sᶜ.inf' hSc (fun z => w z * kp z t0) := by
    rw [hz0min]
    exact (inf'_le _ hz0).trans (hle z0 hz0)
  have hsum0 : 0 ≤ ∑ z ∈ Sᶜ, (kp z t0)⁻¹ :=
    sum_nonneg fun z hz => inv_nonneg.mpr (hpos z hz).le
  exact (mul_le_mul_of_nonneg_right hinf hsum0).trans (df_outsider_core hSc hw0 hw1 hpos)

end LowerBound

end JointRootCert.NewDF
