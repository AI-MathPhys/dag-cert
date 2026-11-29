/-
Distribution-free localized contrast validation (Appendix
"Statistical Validity and Model Misspecification", subsections
`app:df-localized-validation` and `app:df-completion-complexity`), backing the main-text
Theorem `thm:main-df-lcv`.

Results covered here (manuscript labels):

* `lem:c9-margin`        : `c9_margin_true`, `c9_margin_variance`
* `prop:c9-allocation`   : `c9_envelope_B_bounds`, `c9_allocation_bound`, `c9_allocation_opt`,
                           `c9_allocation_dyadic`
* `prop:c9-common`       : `c9_common_isLeast`
* `lem:df-log-enclosure` : `atanh_enclosure`, `log_two_enclosure`, `log_scaled_enclosure`,
                           `exists_log_enclosure`
* `lem:c9-hoeffding`     : `c9_hoeffding_mgf`, `c9_hoeffding_tail`, `c9_hoeffding_tail_neg`
* `thm:df-lcv-bounds`    : `df_lcv_hoeffding`, `df_lcv_emp_bernstein`, `df_lcv_linear_kl`
* `thm:c9-safety`        : `c9_safety`
* `thm:df-lcv-se-safety` : `df_lcv_se_safety`, `valid_select`
* `thm:c9-completion`    : `c9_completion` (in `JointRootCert/NewDFb.lean`, which imports
                           this file; also `c9_epoch_fail`, `c9_cost_of_reach`,
                           `c9_score_cap`, `contract_nonvacuous`)
* `prop:df-lower-bound`  : only the algebraic outsider-only bound, `df_outsider_bound`
                           (in `NewDFb.lean`)

Modelling.  A validation block is a filtration `ℱ` over the raw observation index inside
the block: `ℱ 0` is the planning history (`\widetilde{\mathcal F}_j`, `\mathcal H`), and
`ℱ t` adds the first `t` raw observations `Y 0, …, Y (t-1)` of the block.  The
observation contract `eq:c9-model` is: `Y t` is `ℱ (t+1)`-measurable, `[0,1]`-valued and
`E[Y t | ℱ t] = θ (I t)`, where the terminal `I t` sampled at raw time `t` is
`ℱ 0`-measurable (the block's sampling order is frozen given the history).  Fresh
independent observations with fixed means are a special case.  Conditional statements
"`P(E | ℱ 0) ≤ r`" are stated in integrated form: `P(A ∩ E) ≤ ∫_A r dP` for every
history event `A ∈ ℱ 0` (and `E[K | ℱ 0] ≤ 1` as `∫ G K ≤ ∫ G` for every nonnegative
`ℱ 0`-measurable `G`, `CondLeOne`), not as `condExp` inequalities.
-/
import JointRootCert.EmpiricalBernstein
import JointRootCert.SelfNormalized

namespace JointRootCert.NewDF

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

set_option linter.unusedSectionVars false

/-! ## Part A.  Deterministic statements -/

section Contrast

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `p` is a mixture on the retained set `S`: nonnegative, zero off `S`, total mass one. -/
structure IsMix (S : Finset ι) (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  supp : ∀ i, i ∉ S → p i = 0
  sum : ∑ i ∈ S, p i = 1

/-- The validation contrast `g_z = e_z - ∑_{y ∈ S} p_y e_y` (`eq:c9-contrasts`); `p`
vanishes off `S`. -/
def contrast (p : ι → ℝ) (z : ι) : ι → ℝ := fun i => (if i = z then 1 else 0) - p i

lemma IsMix.sum_univ {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) : ∑ i, p i = 1 := by
  rw [← hp.sum]
  symm
  exact sum_subset (subset_univ S) fun i _ hi => hp.supp i hi

lemma IsMix.le_one {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) (i : ι) : p i ≤ 1 := by
  rw [← hp.sum_univ]
  exact single_le_sum (fun j _ => hp.nonneg j) (mem_univ i)

/-- `g_z^⊤ θ = θ_z - ∑_{y ∈ S} p_y θ_y`. -/
lemma contrast_dot {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) (z : ι) (θ : ι → ℝ) :
    ∑ i, contrast p z i * θ i = θ z - ∑ y ∈ S, p y * θ y := by
  have h1 : ∑ i, p i * θ i = ∑ y ∈ S, p y * θ y := by
    symm
    exact sum_subset (subset_univ S) fun i _ hi => by rw [hp.supp i hi, zero_mul]
  simp only [contrast, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, h1]

/-- A mixture of retained means is at most any upper bound on the retained means. -/
lemma mix_le {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) {θ : ι → ℝ} {M : ℝ}
    (hM : ∀ y ∈ S, θ y ≤ M) : ∑ y ∈ S, p y * θ y ≤ M := by
  calc ∑ y ∈ S, p y * θ y ≤ ∑ y ∈ S, p y * M :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hM y hy) (hp.nonneg y)
    _ = M := by rw [← sum_mul, hp.sum, one_mul]

/-- Every contrast has `‖g_z‖₁ = 2`. -/
lemma contrast_l1 {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) {z : ι} (hz : z ∉ S) :
    ∑ i, |contrast p z i| = 2 := by
  have h : ∀ i, |contrast p z i| = (if i = z then 1 else 0) + p i := by
    intro i
    unfold contrast
    by_cases hi : i = z
    · subst hi
      simp [hp.supp i hz]
    · simp only [hi, ite_false, zero_sub, abs_neg, zero_add]
      exact abs_of_nonneg (hp.nonneg i)
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hp.sum_univ]
  norm_num

/-- The outsider coefficient of a contrast is one. -/
lemma contrast_self {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) {z : ι} (hz : z ∉ S) :
    contrast p z z = 1 := by
  simp [contrast, hp.supp z hz]

/-- **Lemma `lem:c9-margin`, first assertion.**  If the pilot `c` is within `ε/8` of `θ`
in sup norm and the portfolio passed the gate `m_z = ε - g_z^⊤ c ≥ ε/2`, then the true
margin satisfies `ε - g_z^⊤ θ ≥ m_z / 2`. -/
theorem c9_margin_true {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) {z : ι} (hz : z ∉ S)
    {c θ : ι → ℝ} {ε : ℝ} (hc : ∀ i, |c i - θ i| ≤ ε / 8)
    (hgate : ε / 2 ≤ ε - ∑ i, contrast p z i * c i) :
    (ε - ∑ i, contrast p z i * c i) / 2 ≤ ε - ∑ i, contrast p z i * θ i := by
  have h1 : ∑ i, contrast p z i * θ i - ∑ i, contrast p z i * c i ≤ ε / 4 := by
    rw [← sum_sub_distrib]
    calc ∑ i, (contrast p z i * θ i - contrast p z i * c i)
        ≤ ∑ i, |contrast p z i| * (ε / 8) := by
          refine sum_le_sum fun i _ => ?_
          have h2 : contrast p z i * θ i - contrast p z i * c i
              = contrast p z i * (θ i - c i) := by ring
          rw [h2]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_sub_comm]
          exact hc i
      _ = ε / 4 := by rw [← sum_mul, contrast_l1 hp hz]; ring
  linarith

/-- The cost score of a single contrast, `m^{-2} ∑_{i : g_i ≠ 0} g_i² / w_i`
(terms with `g_i = 0` vanish). -/
noncomputable def cscore (g w : ι → ℝ) (m : ℝ) : ℝ := (∑ i, g i ^ 2 / w i) / m ^ 2

/-- The portfolio score `eq:c9-score`: the maximum over outsiders of the contrast
scores. -/
noncomputable def Rscore (O : Finset ι) (hO : O.Nonempty) (g : ι → ι → ℝ) (w m : ι → ℝ) : ℝ :=
  O.sup' hO fun z => cscore (g z) w (m z)

/-- The validation variance proxy `v_z = ∑_{i : g_i ≠ 0} g_i² / N_i`. -/
noncomputable def vproxy (g : ι → ℝ) (N : ι → ℕ) : ℝ := ∑ i, g i ^ 2 / (N i : ℝ)

/-- **Lemma `lem:c9-margin`, second assertion.**  With validation counts
`N_i = ⌈n w_i⌉` on the positive weights, every contrast of a portfolio with nonzero
margins satisfies `v_z ≤ 𝓡 m_z² / n`. -/
theorem c9_margin_variance {O : Finset ι} (hO : O.Nonempty) (g : ι → ι → ℝ) {w m : ι → ℝ}
    {n : ℝ} (hn : 0 < n) (hw : ∀ z ∈ O, ∀ i, g z i ≠ 0 → 0 < w i)
    (hm : ∀ z ∈ O, m z ≠ 0) {z : ι} (hz : z ∈ O) :
    vproxy (g z) (fun i => ⌈n * w i⌉₊) ≤ Rscore O hO g w m * m z ^ 2 / n := by
  have h1 : vproxy (g z) (fun i => ⌈n * w i⌉₊) ≤ (∑ i, g z i ^ 2 / w i) / n := by
    unfold vproxy
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    by_cases hg : g z i = 0
    · simp [hg]
    · have hwi := hw z hz i hg
      have hnw : 0 < n * w i := mul_pos hn hwi
      rw [div_div]
      rw [mul_comm (w i) n]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hnw (Nat.le_ceil _)
  have h2 : cscore (g z) w (m z) ≤ Rscore O hO g w m :=
    le_sup' (fun z => cscore (g z) w (m z)) hz
  have hm2 : 0 < m z ^ 2 := by have := hm z hz; positivity
  have h3 : (∑ i, g z i ^ 2 / w i) = cscore (g z) w (m z) * m z ^ 2 := by
    unfold cscore
    rw [div_mul_cancel₀ _ hm2.ne']
  rw [h3] at h1
  refine h1.trans ?_
  gcongr

/-- Integer rounding costs at most one observation per active coordinate:
`∑_{i ∈ A} ⌈n w_i⌉ ≤ n + |A|` for weights of total mass at most one. -/
theorem ceil_alloc_cost (A : Finset ι) {w : ι → ℝ} {n : ℝ} (hn : 0 ≤ n)
    (hw0 : ∀ i ∈ A, 0 ≤ w i) (hw1 : ∑ i ∈ A, w i ≤ 1) :
    ∑ i ∈ A, (⌈n * w i⌉₊ : ℝ) ≤ n + A.card := by
  calc ∑ i ∈ A, (⌈n * w i⌉₊ : ℝ) ≤ ∑ i ∈ A, (n * w i + 1) :=
        sum_le_sum fun i hi => (Nat.ceil_lt_add_one (mul_nonneg hn (hw0 i hi))).le
    _ = n * ∑ i ∈ A, w i + A.card := by
        rw [sum_add_distrib, ← mul_sum]; simp
    _ ≤ n + A.card := by nlinarith

end Contrast


/-! ### Scalar allocation identities -/

section AllocScalar

/-- `q/(1-t) + B/t ≥ (√q + √B)²` for `t ∈ (0,1)` (the difference is
`(√q t - √B (1-t))² / (t (1-t))`). -/
theorem alloc_ge {q B t : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B) (ht0 : 0 < t) (ht1 : t < 1) :
    (Real.sqrt q + Real.sqrt B) ^ 2 ≤ q / (1 - t) + B / t := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ q = a ^ 2 :=
    ⟨Real.sqrt q, Real.sqrt_nonneg _, (Real.sq_sqrt hq).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, 0 ≤ c ∧ B = c ^ 2 :=
    ⟨Real.sqrt B, Real.sqrt_nonneg _, (Real.sq_sqrt hB).symm⟩
  rw [Real.sqrt_sq ha, Real.sqrt_sq hc]
  have h1 : (0 : ℝ) < 1 - t := by linarith
  have e1 : a ^ 2 / (1 - t) = a ^ 2 + a ^ 2 * (t / (1 - t)) := by
    rw [div_eq_iff h1.ne', add_mul, mul_assoc, div_mul_cancel₀ _ h1.ne']
    ring
  have e2 : c ^ 2 / t = c ^ 2 + c ^ 2 / (t / (1 - t)) := by
    rw [div_div_eq_mul_div, div_eq_iff ht0.ne', add_mul, div_mul_cancel₀ _ ht0.ne']
    ring
  -- AM-GM on the two remainders
  have h3 : 2 * (a * c) ≤ a ^ 2 * (t / (1 - t)) + c ^ 2 / (t / (1 - t)) := by
    have hx : 0 < t / (1 - t) := div_pos ht0 h1
    generalize t / (1 - t) = x at hx
    have e5 : a ^ 2 * x + c ^ 2 / x - 2 * (a * c) = (a * x - c) ^ 2 / x := by
      rw [eq_div_iff hx.ne', sub_mul, add_mul, div_mul_cancel₀ _ hx.ne']
      ring
    have h4 : 0 ≤ (a * x - c) ^ 2 / x := by positivity
    linarith
  rw [e1, e2]
  nlinarith

/-- **Proposition `prop:c9-allocation`, optimal split.**  `t = √B/(√q+√B)` makes the
numerator `q/(1-t) + B/t` equal to `(√q+√B)²`. -/
theorem c9_allocation_opt {q B : ℝ} (hq : 0 < q) (hB : 0 < B) :
    0 < Real.sqrt B / (Real.sqrt q + Real.sqrt B) ∧
    Real.sqrt B / (Real.sqrt q + Real.sqrt B) < 1 ∧
    q / (1 - Real.sqrt B / (Real.sqrt q + Real.sqrt B)) +
      B / (Real.sqrt B / (Real.sqrt q + Real.sqrt B)) = (Real.sqrt q + Real.sqrt B) ^ 2 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ q = a ^ 2 :=
    ⟨Real.sqrt q, Real.sqrt_pos.mpr hq, (Real.sq_sqrt hq.le).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, 0 < c ∧ B = c ^ 2 :=
    ⟨Real.sqrt B, Real.sqrt_pos.mpr hB, (Real.sq_sqrt hB.le).symm⟩
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hc.le]
  have hac : 0 < a + c := by linarith
  have h1t : 1 - c / (a + c) = a / (a + c) := by
    rw [eq_div_iff hac.ne', sub_mul, div_mul_cancel₀ _ hac.ne']
    ring
  refine ⟨by positivity, by rw [div_lt_one hac]; linarith, ?_⟩
  rw [h1t, div_div_eq_mul_div, div_div_eq_mul_div]
  have e1 : a ^ 2 * (a + c) / a = a * (a + c) := by
    rw [div_eq_iff ha.ne']; ring
  have e2 : c ^ 2 * (a + c) / c = c * (a + c) := by
    rw [div_eq_iff hc.ne']; ring
  rw [e1, e2]
  ring

/-- **Proposition `prop:c9-allocation`, rational (dyadic) construction.**  For
`1 ≤ B ≤ q ≤ K` there is a number `k` of halvings with `4^k ≤ K` (so
`k ≤ (log₂ K)/2`) such that `r = 2^{-k}` satisfies `(r/2)² < B/q ≤ r²`, and the rational
split `t = r/(1+r)` has numerator `q/(1-t) + B/t = (1+r)(q + B/r) ≤ (9/8)(√q+√B)²`. -/
theorem c9_allocation_dyadic {q B K : ℝ} (hB1 : 1 ≤ B) (hBq : B ≤ q) (hqK : q ≤ K) :
    ∃ k : ℕ, (4 : ℝ) ^ k ≤ K ∧ ∃ r t : ℝ, r = (1 / 2) ^ k ∧ t = r / (1 + r) ∧
      (r / 2) ^ 2 < B / q ∧ B / q ≤ r ^ 2 ∧ 0 < t ∧ t < 1 ∧
        q / (1 - t) + B / t = (1 + r) * (q + B / r) ∧
        q / (1 - t) + B / t ≤ 9 / 8 * (Real.sqrt q + Real.sqrt B) ^ 2 := by
  classical
  have hB0 : 0 < B := by linarith
  have hq0 : 0 < q := by linarith
  have hBq0 : 0 < B / q := by positivity
  have hex : ∃ k : ℕ, (1 / 4 : ℝ) ^ (k + 1) < B / q := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hBq0 (by norm_num : (1 / 4 : ℝ) < 1)
    exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ n)) hn⟩
  obtain ⟨k, hP, hmin⟩ : ∃ k : ℕ, (1 / 4 : ℝ) ^ (k + 1) < B / q ∧
      ∀ j < k, ¬ (1 / 4 : ℝ) ^ (j + 1) < B / q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hQ : B / q ≤ (1 / 4 : ℝ) ^ k := by
    rcases k with _ | k'
    · rw [pow_zero, div_le_one hq0]
      exact hBq
    · exact not_lt.mp (hmin k' (Nat.lt_succ_self k'))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 / 2) ^ k := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r ^ 2 = (1 / 4) ^ k := by
    rw [hr, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hr4 : (r / 2) ^ 2 = (1 / 4) ^ (k + 1) := by
    rw [div_pow, hr2, pow_succ]; ring
  refine ⟨k, ?_, r, r / (1 + r), hr, rfl, by rw [hr4]; exact hP, by rw [hr2]; exact hQ, ?_⟩
  · have h4 : (4 : ℝ) ^ k * (1 / 4) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have h5 : (4 : ℝ) ^ k * (B / q) ≤ 1 := by
      rw [← h4]
      exact mul_le_mul_of_nonneg_left hQ (by positivity)
    have h6 : (4 : ℝ) ^ k * B ≤ q := by
      rw [← mul_div_assoc, div_le_one hq0] at h5
      exact h5
    have h7 : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ k * B := le_mul_of_one_le_right (by positivity) hB1
    linarith
  · have h1r : 0 < 1 + r := by linarith
    have ht0 : 0 < r / (1 + r) := by positivity
    have ht1 : r / (1 + r) < 1 := by
      rw [div_lt_one h1r]
      linarith
    have h1t : 1 - r / (1 + r) = 1 / (1 + r) := by
      rw [eq_div_iff h1r.ne', sub_mul, div_mul_cancel₀ _ h1r.ne']
      ring
    have hrB : r * (B / r) = B := by
      rw [mul_comm]; exact div_mul_cancel₀ _ hr0.ne'
    have hnum : q / (1 - r / (1 + r)) + B / (r / (1 + r)) = (1 + r) * (q + B / r) := by
      rw [h1t, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
      ring
    refine ⟨ht0, ht1, hnum, ?_⟩
    rw [hnum]
    obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ q = a ^ 2 :=
      ⟨Real.sqrt q, Real.sqrt_pos.mpr hq0, (Real.sq_sqrt hq0.le).symm⟩
    obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, 0 < c ∧ B = c ^ 2 :=
      ⟨Real.sqrt B, Real.sqrt_pos.mpr hB0, (Real.sq_sqrt hB0.le).symm⟩
    rw [Real.sqrt_sq ha.le, Real.sqrt_sq hc.le]
    -- x = a r lies in [c, 2c)
    have hQ' : c ^ 2 ≤ r ^ 2 * a ^ 2 := by
      have := hQ
      rw [← hr2, div_le_iff₀ hq0] at this
      exact this
    have hP' : (r / 2) ^ 2 * a ^ 2 < c ^ 2 := by
      have := hP
      rw [← hr4, lt_div_iff₀ hq0] at this
      exact this
    have hx1 : c ≤ a * r := by
      have h8 : c ^ 2 ≤ (a * r) ^ 2 := by rw [mul_pow]; linarith
      exact (pow_le_pow_iff_left₀ hc.le (by positivity) two_ne_zero).mp h8
    have hx2 : a * r < 2 * c := by
      have h8 : (a * r) ^ 2 < (2 * c) ^ 2 := by
        have e3 : (a * r) ^ 2 = 4 * ((r / 2) ^ 2 * a ^ 2) := by ring
        have e4 : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
        rw [e3, e4]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h8
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = a * r := ⟨_, rfl⟩
    rw [← hx] at hx1 hx2
    have hxpos : 0 < x := by rw [hx]; positivity
    have hBr : c ^ 2 / r = c ^ 2 * a / x := by
      rw [div_eq_div_iff hr0.ne' hxpos.ne', hx]; ring
    have hqr : a ^ 2 * r = a * x := by rw [hx]; ring
    have hmain : a * x + c ^ 2 * a / x ≤ 5 / 2 * (a * c) := by
      rw [← sub_nonneg]
      have h9 : 5 / 2 * (a * c) - (a * x + c ^ 2 * a / x)
          = a * ((2 * x - c) * (2 * c - x) / 2) / x := by
        rw [eq_div_iff hxpos.ne', sub_mul, add_mul, div_mul_cancel₀ _ hxpos.ne']
        ring
      rw [h9]
      have : 0 ≤ (2 * x - c) * (2 * c - x) := mul_nonneg (by linarith) (by linarith)
      positivity
    calc (1 + r) * (a ^ 2 + c ^ 2 / r) = a ^ 2 + c ^ 2 + (a ^ 2 * r + c ^ 2 / r) := by
          linear_combination hrB
      _ = a ^ 2 + c ^ 2 + (a * x + c ^ 2 * a / x) := by rw [hqr, hBr]
      _ ≤ a ^ 2 + c ^ 2 + 5 / 2 * (a * c) := by linarith
      _ ≤ 9 / 8 * (a + c) ^ 2 := by nlinarith [sq_nonneg (a - c)]

end AllocScalar

/-! ### The envelope allocation `eq:c9-envelope-design` -/

section Envelope

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `b_y = max_{z ∉ S} p_{z,y}`. -/
noncomputable def envB (S : Finset ι) (hSc : Sᶜ.Nonempty) (p : ι → ι → ℝ) (y : ι) : ℝ :=
  Sᶜ.sup' hSc fun z => p z y

/-- The allocation `eq:c9-envelope-design`: `w_z = (1-t)/q` on outsiders and
`w_y = t b_y / B` on retained terminals. -/
noncomputable def envW (S : Finset ι) (hSc : Sᶜ.Nonempty) (p : ι → ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  if i ∈ S then t * envB S hSc p i / ∑ y ∈ S, envB S hSc p y else (1 - t) / (Sᶜ.card : ℝ)

lemma le_envB {S : Finset ι} (hSc : Sᶜ.Nonempty) (p : ι → ι → ℝ) {z : ι} (hz : z ∈ Sᶜ)
    (y : ι) : p z y ≤ envB S hSc p y :=
  le_sup' (fun z => p z y) hz

/-- `1 ≤ B ≤ min{|S|, q}` for `B = ∑_{y ∈ S} b_y`. -/
theorem c9_envelope_B_bounds {S : Finset ι} (hSc : Sᶜ.Nonempty) {p : ι → ι → ℝ}
    (hp : ∀ z ∈ Sᶜ, IsMix S (p z)) :
    1 ≤ ∑ y ∈ S, envB S hSc p y ∧ ∑ y ∈ S, envB S hSc p y ≤ (S.card : ℝ) ∧
      ∑ y ∈ S, envB S hSc p y ≤ (Sᶜ.card : ℝ) := by
  obtain ⟨z0, hz0⟩ := id hSc
  refine ⟨?_, ?_, ?_⟩
  · rw [← (hp z0 hz0).sum]
    exact sum_le_sum fun y _ => le_envB hSc p hz0 y
  · calc ∑ y ∈ S, envB S hSc p y ≤ ∑ _y ∈ S, (1 : ℝ) :=
          sum_le_sum fun y _ => sup'_le _ _ fun z hz => (hp z hz).le_one y
      _ = S.card := by simp
  · calc ∑ y ∈ S, envB S hSc p y ≤ ∑ y ∈ S, ∑ z ∈ Sᶜ, p z y :=
          sum_le_sum fun y _ => sup'_le _ _ fun z hz =>
            single_le_sum (f := fun z => p z y) (fun z' hz' => (hp z' hz').nonneg y) hz
      _ = ∑ z ∈ Sᶜ, ∑ y ∈ S, p z y := sum_comm
      _ = ∑ _z ∈ Sᶜ, (1 : ℝ) := sum_congr rfl fun z hz => (hp z hz).sum
      _ = Sᶜ.card := by simp

/-- **Proposition `prop:c9-allocation`, bound `eq:c9-allocation-bound`.**  For mixtures
`p_z ∈ Δ(S)` and margins `m_z ≥ m_min > 0`, the envelope allocation has score
`𝓡 ≤ (q/(1-t) + B/t) / m_min²`. -/
theorem c9_allocation_bound {S : Finset ι} (hSc : Sᶜ.Nonempty) {p : ι → ι → ℝ}
    (hp : ∀ z ∈ Sᶜ, IsMix S (p z)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {m : ι → ℝ}
    {mmin : ℝ} (hmmin : 0 < mmin) (hm : ∀ z ∈ Sᶜ, mmin ≤ m z) :
    Rscore Sᶜ hSc (fun z => contrast (p z) z) (envW S hSc p t) m ≤
      ((Sᶜ.card : ℝ) / (1 - t) + (∑ y ∈ S, envB S hSc p y) / t) / mmin ^ 2 := by
  have hW : ∀ i, envW S hSc p t i = if i ∈ S then
      t * envB S hSc p i / ∑ y ∈ S, envB S hSc p y else (1 - t) / (Sᶜ.card : ℝ) := fun i => rfl
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ y ∈ S, envB S hSc p y := ⟨_, rfl⟩
  rw [← hBdef]
  rw [← hBdef] at hW
  have hB1 : 1 ≤ B := by rw [hBdef]; exact (c9_envelope_B_bounds hSc hp).1
  have hB0 : 0 < B := by linarith
  have h1t : 0 < 1 - t := by linarith
  have hq0 : (0 : ℝ) < Sᶜ.card := by exact_mod_cast card_pos.mpr hSc
  refine sup'_le _ _ fun z hz => ?_
  have hzS : z ∉ S := mem_compl.mp hz
  have hmix := hp z hz
  -- outsider part
  have hout : ∑ i ∈ Sᶜ, contrast (p z) z i ^ 2 / envW S hSc p t i = (Sᶜ.card : ℝ) / (1 - t) := by
    have : ∀ i ∈ Sᶜ, contrast (p z) z i ^ 2 / envW S hSc p t i
        = if i = z then (Sᶜ.card : ℝ) / (1 - t) else 0 := by
      intro i hi
      have hiS : i ∉ S := mem_compl.mp hi
      rw [hW, ite_eq_right hiS]
      unfold contrast
      rw [hmix.supp i hiS]
      by_cases hiz : i = z
      · simp [hiz]
      · simp [hiz]
    rw [sum_congr rfl this, sum_ite_eq' Sᶜ z, ite_eq_left hz]
  -- retained part
  have hin : ∑ i ∈ S, contrast (p z) z i ^ 2 / envW S hSc p t i ≤ B / t := by
    calc ∑ i ∈ S, contrast (p z) z i ^ 2 / envW S hSc p t i ≤ ∑ i ∈ S, B / t * p z i := by
          refine sum_le_sum fun i hi => ?_
          have hiz : i ≠ z := fun h => hzS (h ▸ hi)
          have hpb : p z i ≤ envB S hSc p i := le_envB hSc p hz i
          have hp0 := hmix.nonneg i
          rw [hW, ite_eq_left hi]
          unfold contrast
          rw [ite_eq_right hiz, zero_sub, neg_sq]
          rcases eq_or_lt_of_le (hp0.trans hpb) with hb | hb
          · have hpz : p z i = 0 := le_antisymm (hb ▸ hpb) hp0
            simp [hpz]
          · have hpos : 0 < t * envB S hSc p i / B := by positivity
            rw [div_le_iff₀ hpos]
            have e : B / t * p z i * (t * envB S hSc p i / B) = p z i * envB S hSc p i := by
              rw [div_mul_eq_mul_div, div_mul_div_comm, div_eq_iff (by positivity)]
              ring
            rw [e, sq]
            exact mul_le_mul_of_nonneg_left hpb hp0
      _ = B / t := by rw [← mul_sum, hmix.sum, mul_one]
  have hnum : ∑ i, contrast (p z) z i ^ 2 / envW S hSc p t i ≤ (Sᶜ.card : ℝ) / (1 - t) + B / t := by
    rw [← sum_add_sum_compl S, hout]
    linarith
  have hnn : 0 ≤ (Sᶜ.card : ℝ) / (1 - t) + B / t := by positivity
  have hmz : mmin ≤ m z := hm z hz
  have hmz0 : 0 < m z := lt_of_lt_of_le hmmin hmz
  unfold cscore
  calc (∑ i, contrast (p z) z i ^ 2 / envW S hSc p t i) / m z ^ 2
      ≤ ((Sᶜ.card : ℝ) / (1 - t) + B / t) / m z ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((Sᶜ.card : ℝ) / (1 - t) + B / t) / mmin ^ 2 :=
        div_le_div_of_nonneg_left hnn (by positivity)
          (pow_le_pow_left₀ hmmin.le hmz 2)

/-! ### Proposition `prop:c9-common` -/

/-- Feasible allocations for a common mixture `p`: a point of the simplex that is positive
on every used coordinate (all outsiders and the support of `p`). -/
def FeasibleAlloc (S : Finset ι) (p w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ z ∈ Sᶜ, 0 < w z) ∧ ∀ y, p y ≠ 0 → 0 < w y

/-- The optimal common-mixture allocation: retained mass `t = 1/(1+√q)` proportional to
`p`, the rest uniform on the outsiders. -/
noncomputable def commonW (S : Finset ι) (p : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ S then 1 / (Real.sqrt Sᶜ.card + 1) * p i
  else (1 - 1 / (Real.sqrt Sᶜ.card + 1)) / (Sᶜ.card : ℝ)

/-- Lower bound of `prop:c9-common` (Cauchy–Schwarz and pigeonhole); only total mass at
most one is used. -/
theorem c9_common_lower {S : Finset ι} (hSc : Sᶜ.Nonempty) {p : ι → ℝ} (hp : IsMix S p)
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1) (hwz : ∀ z ∈ Sᶜ, 0 < w z)
    (hwp : ∀ y, p y ≠ 0 → 0 < w y) {m : ℝ} (hm : 0 < m) :
    (Real.sqrt Sᶜ.card + 1) ^ 2 / m ^ 2 ≤
      Rscore Sᶜ hSc (fun z => contrast p z) w (fun _ => m) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ι, T = S.filter fun y => p y ≠ 0 := ⟨_, rfl⟩
  have hTS : T ⊆ S := by rw [hT]; exact filter_subset _ _
  have hTsum : ∑ y ∈ T, p y = 1 := by rw [hT, sum_filter_ne_zero, hp.sum]
  have hTne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hTsum
    exact zero_ne_one hTsum
  have hTpos : ∀ y ∈ T, 0 < w y := fun y hy => hwp y (by rw [hT] at hy; exact (mem_filter.mp hy).2)
  obtain ⟨tt, htt⟩ : ∃ tt : ℝ, tt = ∑ y ∈ T, w y := ⟨_, rfl⟩
  have htt0 : 0 < tt := by rw [htt]; exact sum_pos hTpos hTne
  have hsplit : ∑ z ∈ Sᶜ, w z + tt ≤ 1 := by
    have h1 : tt ≤ ∑ y ∈ S, w y := by
      rw [htt]; exact sum_le_sum_of_subset_of_nonneg hTS fun i _ _ => hw0 i
    have h2 := sum_add_sum_compl S w
    linarith
  obtain ⟨z0, hz0, hmin⟩ := exists_min_image Sᶜ w hSc
  have hq0 : (0 : ℝ) < Sᶜ.card := by exact_mod_cast card_pos.mpr hSc
  have hcard : (Sᶜ.card : ℝ) * w z0 ≤ ∑ z ∈ Sᶜ, w z := by
    have := card_nsmul_le_sum Sᶜ w (w z0) hmin
    rwa [nsmul_eq_mul] at this
  have hwz0 := hwz z0 hz0
  have htt1 : tt < 1 := by nlinarith
  have h1t : 0 < 1 - tt := by linarith
  have hz0S : z0 ∉ S := mem_compl.mp hz0
  -- the numerator at z0
  have hA : (Sᶜ.card : ℝ) / (1 - tt) ≤ 1 / w z0 := by
    rw [div_le_div_iff₀ h1t hwz0]
    linarith
  have hB : 1 / tt ≤ ∑ y ∈ T, p y ^ 2 / w y := by
    have := sq_sum_div_le_sum_sq_div T p hTpos
    rw [hTsum, ← htt, one_pow] at this
    exact this
  have hterm : ∀ i, 0 ≤ contrast p z0 i ^ 2 / w i := fun i =>
    div_nonneg (sq_nonneg _) (hw0 i)
  have h1 : ∑ y ∈ T, p y ^ 2 / w y ≤ ∑ i ∈ S, contrast p z0 i ^ 2 / w i := by
    calc ∑ y ∈ T, p y ^ 2 / w y = ∑ y ∈ T, contrast p z0 y ^ 2 / w y := by
          refine sum_congr rfl fun y hy => ?_
          have hyz : y ≠ z0 := fun h => hz0S (h ▸ hTS hy)
          unfold contrast
          rw [ite_eq_right hyz, zero_sub, neg_sq]
      _ ≤ ∑ i ∈ S, contrast p z0 i ^ 2 / w i :=
          sum_le_sum_of_subset_of_nonneg hTS fun i _ _ => hterm i
  have h2 : 1 / w z0 ≤ ∑ i ∈ Sᶜ, contrast p z0 i ^ 2 / w i := by
    have : 1 / w z0 = contrast p z0 z0 ^ 2 / w z0 := by
      rw [contrast_self hp hz0S, one_pow]
    rw [this]
    exact single_le_sum (f := fun i => contrast p z0 i ^ 2 / w i) (fun i _ => hterm i) hz0
  have hnum : 1 / w z0 + ∑ y ∈ T, p y ^ 2 / w y ≤ ∑ i, contrast p z0 i ^ 2 / w i := by
    rw [← sum_add_sum_compl S (fun i => contrast p z0 i ^ 2 / w i)]
    linarith
  have hge := alloc_ge (q := Sᶜ.card) (B := 1) hq0.le zero_le_one htt0 htt1
  rw [Real.sqrt_one] at hge
  have hfin : (Real.sqrt Sᶜ.card + 1) ^ 2 / m ^ 2 ≤ cscore (contrast p z0) w m := by
    unfold cscore
    have : (Real.sqrt Sᶜ.card + 1) ^ 2 ≤ ∑ i, contrast p z0 i ^ 2 / w i := by linarith
    exact div_le_div_of_nonneg_right this (by positivity)
  exact hfin.trans (le_sup' (fun z => cscore (contrast p z) w m) hz0)

/-- **Proposition `prop:c9-common`.**  For a common mixture `p ∈ Δ(S)` and common pilot
margin `m > 0`, the infimum of the score `eq:c9-score` over all feasible allocations is
`𝓡_* = (√q + 1)²/m²`, and it is attained by `commonW` (retained mass `1/(1+√q)`
proportional to `p`, the rest uniform on outsiders). -/
theorem c9_common_isLeast {S : Finset ι} (hSc : Sᶜ.Nonempty) {p : ι → ℝ} (hp : IsMix S p)
    {m : ℝ} (hm : 0 < m) :
    FeasibleAlloc S p (commonW S p) ∧
    Rscore Sᶜ hSc (fun z => contrast p z) (commonW S p) (fun _ => m)
      = (Real.sqrt Sᶜ.card + 1) ^ 2 / m ^ 2 ∧
    IsLeast {R | ∃ w, FeasibleAlloc S p w ∧
        R = Rscore Sᶜ hSc (fun z => contrast p z) w (fun _ => m)}
      ((Real.sqrt Sᶜ.card + 1) ^ 2 / m ^ 2) := by
  have hq0 : (0 : ℝ) < Sᶜ.card := by exact_mod_cast card_pos.mpr hSc
  have hs : 0 < Real.sqrt Sᶜ.card := Real.sqrt_pos.mpr hq0
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 / (Real.sqrt Sᶜ.card + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  have ht1 : t < 1 := by
    rw [htdef, div_lt_one (by positivity)]; linarith
  have hW : ∀ i, commonW S p i = if i ∈ S then t * p i else (1 - t) / (Sᶜ.card : ℝ) := by
    intro i; rw [htdef]; rfl
  have hfeas : FeasibleAlloc S p (commonW S p) := by
    refine ⟨fun i => ?_, ?_, fun z hz => ?_, fun y hy => ?_⟩
    · rw [hW]
      split_ifs
      · exact mul_nonneg ht0.le (hp.nonneg i)
      · exact div_nonneg (by linarith) hq0.le
    · rw [← sum_add_sum_compl S]
      have h1 : ∑ i ∈ S, commonW S p i = t := by
        rw [sum_congr rfl fun i hi => by rw [hW, ite_eq_left hi], ← mul_sum, hp.sum, mul_one]
      have h2 : ∑ i ∈ Sᶜ, commonW S p i = 1 - t := by
        rw [sum_congr rfl fun i hi => by rw [hW, ite_eq_right (mem_compl.mp hi)], sum_const,
          nsmul_eq_mul, mul_div_cancel₀ _ hq0.ne']
      rw [h1, h2]; ring
    · rw [hW, ite_eq_right (mem_compl.mp hz)]
      exact div_pos (by linarith) hq0
    · have hyS : y ∈ S := by
        by_contra h
        exact hy (hp.supp y h)
      rw [hW, ite_eq_left hyS]
      exact mul_pos ht0 (lt_of_le_of_ne (hp.nonneg y) (Ne.symm hy))
  have hval : ∀ z ∈ Sᶜ, cscore (contrast p z) (commonW S p) m
      = (Real.sqrt Sᶜ.card + 1) ^ 2 / m ^ 2 := by
    intro z hz
    have hzS : z ∉ S := mem_compl.mp hz
    have hout : ∑ i ∈ Sᶜ, contrast p z i ^ 2 / commonW S p i = (Sᶜ.card : ℝ) / (1 - t) := by
      have : ∀ i ∈ Sᶜ, contrast p z i ^ 2 / commonW S p i
          = if i = z then (Sᶜ.card : ℝ) / (1 - t) else 0 := by
        intro i hi
        have hiS : i ∉ S := mem_compl.mp hi
        rw [hW, ite_eq_right hiS]
        unfold contrast
        rw [hp.supp i hiS]
        by_cases hiz : i = z
        · simp [hiz]
        · simp [hiz]
      rw [sum_congr rfl this, sum_ite_eq' Sᶜ z, ite_eq_left hz]
    have hin : ∑ i ∈ S, contrast p z i ^ 2 / commonW S p i = 1 / t := by
      have : ∀ i ∈ S, contrast p z i ^ 2 / commonW S p i = 1 / t * p i := by
        intro i hi
        have hiz : i ≠ z := fun h => hzS (h ▸ hi)
        rw [hW, ite_eq_left hi]
        unfold contrast
        rw [ite_eq_right hiz, zero_sub, neg_sq]
        by_cases hpi : p i = 0
        · simp [hpi]
        · rw [div_eq_iff (mul_ne_zero ht0.ne' hpi), one_div, mul_assoc, ← mul_assoc (p i),
            mul_comm (p i) t, mul_assoc, inv_mul_cancel_left₀ ht0.ne', sq]
      rw [sum_congr rfl this, ← mul_sum, hp.sum, mul_one]
    have hopt := (c9_allocation_opt hq0 zero_lt_one).2.2
    rw [Real.sqrt_one, ← htdef] at hopt
    unfold cscore
    rw [← sum_add_sum_compl S, hout, hin, ← hopt]
    ring
  have hR : Rscore Sᶜ hSc (fun z => contrast p z) (commonW S p) (fun _ => m)
      = (Real.sqrt Sᶜ.card + 1) ^ 2 / m ^ 2 := by
    unfold Rscore
    rw [sup'_congr hSc rfl hval, sup'_const]
  refine ⟨hfeas, hR, ⟨commonW S p, hfeas, hR.symm⟩, ?_⟩
  rintro R ⟨w, ⟨hw0, hw1, hwz, hwp⟩, rfl⟩
  exact c9_common_lower hSc hp hw0 hw1.le hwz hwp hm

end Envelope

/-! ### Lemma `lem:df-log-enclosure` -/

section LogEnclosure

/-- The rational partial sum `2 ∑_{j<J} t^{2j+1}/(2j+1)`. -/
def atanhPartial (t : ℚ) (J : ℕ) : ℚ :=
  ∑ j ∈ range J, 2 * (1 / (2 * (j : ℚ) + 1)) * t ^ (2 * j + 1)

/-- The rational geometric tail bound `2 t^{2J+1} / ((2J+1)(1-t²))`. -/
def atanhTail (t : ℚ) (J : ℕ) : ℚ := 2 * t ^ (2 * J + 1) / ((2 * (J : ℚ) + 1) * (1 - t ^ 2))

/-- Real form: for `0 ≤ x < 1`, the partial sums of `2 ∑ x^{2j+1}/(2j+1)` enclose
`log ((1+x)/(1-x))` from below, with error at most the geometric tail. -/
theorem atanh_series_enclosure {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (J : ℕ) :
    ∑ j ∈ range J, 2 * (1 / (2 * (j : ℝ) + 1)) * x ^ (2 * j + 1)
        ≤ Real.log (1 + x) - Real.log (1 - x) ∧
    Real.log (1 + x) - Real.log (1 - x)
        ≤ ∑ j ∈ range J, 2 * (1 / (2 * (j : ℝ) + 1)) * x ^ (2 * j + 1)
          + 2 * x ^ (2 * J + 1) / ((2 * (J : ℝ) + 1) * (1 - x ^ 2)) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have hnn : ∀ k : ℕ, 0 ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) := fun k => by positivity
  refine ⟨sum_le_hasSum _ (fun k _ => hnn k) hs, ?_⟩
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hshift := (hasSum_nat_add_iff' J).mpr hs
  have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left
    (2 * x ^ (2 * J + 1) / (2 * (J : ℝ) + 1))
  have hle : ∀ i : ℕ, 2 * (1 / (2 * ((i + J : ℕ) : ℝ) + 1)) * x ^ (2 * (i + J) + 1)
      ≤ 2 * x ^ (2 * J + 1) / (2 * (J : ℝ) + 1) * (x ^ 2) ^ i := by
    intro i
    have e : x ^ (2 * (i + J) + 1) = x ^ (2 * J + 1) * (x ^ 2) ^ i := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e]
    have h1 : 1 / (2 * ((i + J : ℕ) : ℝ) + 1) ≤ 1 / (2 * (J : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have h2 : 0 ≤ x ^ (2 * J + 1) * (x ^ 2) ^ i := by positivity
    calc 2 * (1 / (2 * ((i + J : ℕ) : ℝ) + 1)) * (x ^ (2 * J + 1) * (x ^ 2) ^ i)
        ≤ 2 * (1 / (2 * (J : ℝ) + 1)) * (x ^ (2 * J + 1) * (x ^ 2) ^ i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
      _ = 2 * x ^ (2 * J + 1) / (2 * (J : ℝ) + 1) * (x ^ 2) ^ i := by ring
  have h := hasSum_le hle hshift hgeo
  have e : 2 * x ^ (2 * J + 1) / (2 * (J : ℝ) + 1) * (1 - x ^ 2)⁻¹
      = 2 * x ^ (2 * J + 1) / ((2 * (J : ℝ) + 1) * (1 - x ^ 2)) := by
    rw [← div_eq_mul_inv, div_div]
  rw [e] at h
  linarith

/-- The geometric tail is at most `(3/4) 9^{-J}` when `0 ≤ t ≤ 1/3`. -/
theorem atanhTail_le {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (J : ℕ) :
    0 ≤ atanhTail t J ∧ atanhTail t J ≤ 3 / 4 * (1 / 9) ^ J := by
  have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith
  have h1 : (0 : ℚ) < 1 - t ^ 2 := by linarith
  have hJ : (1 : ℚ) ≤ 2 * (J : ℚ) + 1 := by
    have : (0 : ℚ) ≤ J := Nat.cast_nonneg J
    linarith
  have hpow : t ^ (2 * J + 1) ≤ (1 / 3) * (1 / 9) ^ J := by
    have e : t ^ (2 * J + 1) = t * (t ^ 2) ^ J := by rw [pow_succ, pow_mul, mul_comm]
    rw [e]
    exact mul_le_mul ht1 (pow_le_pow_left₀ (sq_nonneg t) ht2 J) (by positivity) (by norm_num)
  have hpow0 : 0 ≤ t ^ (2 * J + 1) := by positivity
  unfold atanhTail
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h9 : (0 : ℚ) ≤ (1 / 9) ^ J := by positivity
  have h3 : (8 : ℚ) / 9 ≤ (2 * (J : ℚ) + 1) * (1 - t ^ 2) := by nlinarith
  nlinarith

/-- **Lemma `lem:df-log-enclosure`, the series for `1 ≤ u ≤ 2`.**  With
`t = (u-1)/(u+1) ∈ [0, 1/3]`, `log u = 2 ∑_{j≥0} t^{2j+1}/(2j+1)`, the rational partial
sum is a lower bound and the omitted tail is at most the rational geometric tail
`2 t^{2J+1}/((2J+1)(1-t²))`.  (`u = 2` gives the enclosure of `log 2`.) -/
theorem atanh_enclosure {u : ℚ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (J : ℕ) :
    0 ≤ (u - 1) / (u + 1) ∧ (u - 1) / (u + 1) ≤ 1 / 3 ∧
    (atanhPartial ((u - 1) / (u + 1)) J : ℝ) ≤ Real.log u ∧
    Real.log u ≤ atanhPartial ((u - 1) / (u + 1)) J + atanhTail ((u - 1) / (u + 1)) J := by
  have hu0 : (0 : ℚ) < u + 1 := by linarith
  have ht0 : 0 ≤ (u - 1) / (u + 1) := div_nonneg (by linarith) hu0.le
  have ht1 : (u - 1) / (u + 1) ≤ 1 / 3 := by
    rw [div_le_iff₀ hu0]; linarith
  refine ⟨ht0, ht1, ?_⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℚ, t = (u - 1) / (u + 1) := ⟨_, rfl⟩
  rw [← htdef] at ht0 ht1 ⊢
  have hu0' : (0 : ℝ) < (u : ℝ) + 1 := by exact_mod_cast hu0
  have hu1' : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have htR : (t : ℝ) = ((u : ℝ) - 1) / ((u : ℝ) + 1) := by rw [htdef]; push_cast; rfl
  have hx0 : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
  have hx1 : (t : ℝ) < 1 := by
    have : (t : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := Rat.cast_le.mpr ht1
    push_cast at this
    linarith
  have h1p : 1 + (t : ℝ) = 2 * u / (u + 1) := by
    rw [htR, eq_div_iff hu0'.ne', add_mul, div_mul_cancel₀ _ hu0'.ne']; ring
  have h1m : 1 - (t : ℝ) = 2 / (u + 1) := by
    rw [htR, eq_div_iff hu0'.ne', sub_mul, div_mul_cancel₀ _ hu0'.ne']; ring
  have hlog : Real.log (1 + (t : ℝ)) - Real.log (1 - (t : ℝ)) = Real.log u := by
    rw [h1p, h1m, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    rw [div_div_div_cancel_right₀ hu0'.ne', mul_div_cancel_left₀ _ two_ne_zero]
  have h := atanh_series_enclosure hx0 hx1 J
  rw [hlog] at h
  have ecast : (atanhPartial t J : ℝ)
      = ∑ j ∈ range J, 2 * (1 / (2 * (j : ℝ) + 1)) * (t : ℝ) ^ (2 * j + 1) := by
    unfold atanhPartial; push_cast; rfl
  have etail : (atanhTail t J : ℝ)
      = 2 * (t : ℝ) ^ (2 * J + 1) / ((2 * (J : ℝ) + 1) * (1 - (t : ℝ) ^ 2)) := by
    unfold atanhTail; push_cast; rfl
  rw [ecast, etail]
  exact h

/-- Enclosure of `log 2`: `t = 1/3`. -/
theorem log_two_enclosure (J : ℕ) :
    (atanhPartial (1 / 3) J : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ atanhPartial (1 / 3) J + atanhTail (1 / 3) J := by
  have h := atanh_enclosure (u := 2) (by norm_num) le_rfl J
  have e : ((2 : ℚ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  rw [e] at h
  exact_mod_cast h.2.2

/-- **Lemma `lem:df-log-enclosure`, binary range reduction.**  For `x = 2^k u` with
`k ∈ ℤ` and `1 ≤ u ≤ 2`, and any numbers `J`, `J₂` of series terms, the rational interval
`[lo, hi]` built from the partial sums and geometric tails of the two series contains
`log x`, and its width is at most `|k| (3/4) 9^{-J₂} + (3/4) 9^{-J}`. -/
theorem log_scaled_enclosure {u : ℚ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (k : ℤ) (J J2 : ℕ)
    {lo hi : ℚ}
    (hlo : lo = min ((k : ℚ) * atanhPartial (1 / 3) J2)
        ((k : ℚ) * (atanhPartial (1 / 3) J2 + atanhTail (1 / 3) J2))
          + atanhPartial ((u - 1) / (u + 1)) J)
    (hhi : hi = max ((k : ℚ) * atanhPartial (1 / 3) J2)
        ((k : ℚ) * (atanhPartial (1 / 3) J2 + atanhTail (1 / 3) J2))
          + (atanhPartial ((u - 1) / (u + 1)) J + atanhTail ((u - 1) / (u + 1)) J)) :
    (lo : ℝ) ≤ Real.log ((2 : ℝ) ^ k * u) ∧ Real.log ((2 : ℝ) ^ k * u) ≤ hi ∧
      hi - lo ≤ |(k : ℚ)| * (3 / 4 * (1 / 9) ^ J2) + 3 / 4 * (1 / 9) ^ J := by
  have hu0 : (0 : ℝ) < u := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    linarith
  have hlogx : Real.log ((2 : ℝ) ^ k * u) = k * Real.log 2 + Real.log u := by
    rw [Real.log_mul (zpow_ne_zero _ two_ne_zero) hu0.ne', Real.log_zpow]
  obtain ⟨ht0, ht1, hlu, huu⟩ := atanh_enclosure hu1 hu2 J
  obtain ⟨hl2, hu2'⟩ := log_two_enclosure J2
  have hT2 := atanhTail_le (t := 1 / 3) (by norm_num) le_rfl J2
  have hTu := atanhTail_le ht0 ht1 J
  obtain ⟨P2, hP2⟩ : ∃ P2 : ℚ, P2 = atanhPartial (1 / 3) J2 := ⟨_, rfl⟩
  obtain ⟨T2, hT2d⟩ : ∃ T2 : ℚ, T2 = atanhTail (1 / 3) J2 := ⟨_, rfl⟩
  obtain ⟨Pu, hPu⟩ : ∃ Pu : ℚ, Pu = atanhPartial ((u - 1) / (u + 1)) J := ⟨_, rfl⟩
  obtain ⟨Tu, hTud⟩ : ∃ Tu : ℚ, Tu = atanhTail ((u - 1) / (u + 1)) J := ⟨_, rfl⟩
  rw [← hP2, ← hT2d, ← hPu] at hlo hhi
  rw [← hTud] at hhi
  rw [← hP2] at hl2 hu2'
  rw [← hT2d] at hu2' hT2
  rw [← hPu] at hlu huu
  rw [← hTud] at huu hTu
  have hklo : ((min ((k : ℚ) * P2) ((k : ℚ) * (P2 + T2)) : ℚ) : ℝ) ≤ k * Real.log 2 := by
    rcases le_total 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : ((min ((k : ℚ) * P2) ((k : ℚ) * (P2 + T2)) : ℚ) : ℝ) ≤ (((k : ℚ) * P2 : ℚ) : ℝ) := by
        exact_mod_cast min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_left hl2 hk'
      push_cast at h1
      push_cast
      linarith
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      have h1 : ((min ((k : ℚ) * P2) ((k : ℚ) * (P2 + T2)) : ℚ) : ℝ)
          ≤ (((k : ℚ) * (P2 + T2) : ℚ) : ℝ) := by
        exact_mod_cast min_le_right _ _
      have h2 := mul_le_mul_of_nonpos_left hu2' hk'
      push_cast at h1
      push_cast
      linarith
  have hkhi : k * Real.log 2 ≤ ((max ((k : ℚ) * P2) ((k : ℚ) * (P2 + T2)) : ℚ) : ℝ) := by
    rcases le_total 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : (((k : ℚ) * (P2 + T2) : ℚ) : ℝ)
          ≤ ((max ((k : ℚ) * P2) ((k : ℚ) * (P2 + T2)) : ℚ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left hu2' hk'
      push_cast at h1
      push_cast
      linarith
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      have h1 : (((k : ℚ) * P2 : ℚ) : ℝ)
          ≤ ((max ((k : ℚ) * P2) ((k : ℚ) * (P2 + T2)) : ℚ) : ℝ) := by
        exact_mod_cast le_max_left _ _
      have h2 := mul_le_mul_of_nonpos_left hl2 hk'
      push_cast at h1
      push_cast
      linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hlogx, hlo, Rat.cast_add]
    linarith
  · rw [hlogx, hhi, Rat.cast_add, Rat.cast_add]
    linarith
  · have hw : max ((k : ℚ) * P2) ((k : ℚ) * (P2 + T2)) - min ((k : ℚ) * P2) ((k : ℚ) * (P2 + T2))
        = |(k : ℚ)| * T2 := by
      rw [max_sub_min_eq_abs]
      have : (k : ℚ) * (P2 + T2) - (k : ℚ) * P2 = (k : ℚ) * T2 := by ring
      rw [this, abs_mul, abs_of_nonneg hT2.1]
    have h1 : |(k : ℚ)| * T2 ≤ |(k : ℚ)| * (3 / 4 * (1 / 9) ^ J2) :=
      mul_le_mul_of_nonneg_left hT2.2 (abs_nonneg _)
    rw [hlo, hhi]
    linarith [hTu.2]

/-- **Lemma `lem:df-log-enclosure`, existence.**  For every positive rational `x` and
every positive rational width `w`, the range-reduced series construction
(`x = 2^k u`, `1 ≤ u < 2`, finitely many terms of the two series) yields rationals
`lo ≤ log x ≤ hi` with `hi - lo ≤ w`.  The number of binary scalings satisfies
`|k| log 2 ≤ |log x| + log 2`. -/
theorem exists_log_enclosure {x : ℚ} (hx : 0 < x) {w : ℚ} (hw : 0 < w) :
    ∃ (k : ℤ) (u : ℚ) (J J2 : ℕ), 1 ≤ u ∧ u < 2 ∧ x = 2 ^ k * u ∧
      |(k : ℝ)| * Real.log 2 ≤ |Real.log x| + Real.log 2 ∧
      ∃ lo hi : ℚ,
        lo = min ((k : ℚ) * atanhPartial (1 / 3) J2)
          ((k : ℚ) * (atanhPartial (1 / 3) J2 + atanhTail (1 / 3) J2))
            + atanhPartial ((u - 1) / (u + 1)) J ∧
        hi = max ((k : ℚ) * atanhPartial (1 / 3) J2)
          ((k : ℚ) * (atanhPartial (1 / 3) J2 + atanhTail (1 / 3) J2))
            + (atanhPartial ((u - 1) / (u + 1)) J + atanhTail ((u - 1) / (u + 1)) J) ∧
        (lo : ℝ) ≤ Real.log x ∧ Real.log x ≤ hi ∧ hi - lo ≤ w := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = Int.log 2 x := ⟨_, rfl⟩
  have h2k : (0 : ℚ) < 2 ^ k := by positivity
  have hlow : (2 : ℚ) ^ k ≤ x := by
    have := Int.zpow_log_le_self (b := 2) (r := x) (by norm_num) hx
    rw [hk]; exact_mod_cast this
  have hhigh : x < (2 : ℚ) ^ (k + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x
    rw [hk]; exact_mod_cast this
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = x / 2 ^ k := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ h2k, one_mul]; exact hlow
  have hu2 : u < 2 := by
    rw [hu, div_lt_iff₀ h2k]
    have : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ two_ne_zero]; ring
    linarith
  have hxu : x = 2 ^ k * u := by rw [hu, mul_div_cancel₀ _ h2k.ne']
  have hxR : (x : ℝ) = (2 : ℝ) ^ k * (u : ℝ) := by rw [hxu]; push_cast; rfl
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show (0 : ℚ) < w / 2 / (3 / 4) by positivity)
    (by norm_num : (1 / 9 : ℚ) < 1)
  obtain ⟨J2, hJ2⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℚ) < w / 2 / (3 / 4) / (|(k : ℚ)| + 1) by positivity)
    (by norm_num : (1 / 9 : ℚ) < 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcount : |(k : ℝ)| * Real.log 2 ≤ |Real.log x| + Real.log 2 := by
    have hu0 : (0 : ℝ) < u := by
      have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
      linarith
    have hlogx : Real.log x = k * Real.log 2 + Real.log u := by
      rw [hxR, Real.log_mul (zpow_ne_zero _ two_ne_zero) hu0.ne', Real.log_zpow]
    have hlu0 : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu1)
    have hlu2 : Real.log u ≤ Real.log 2 :=
      Real.log_le_log hu0 (by exact_mod_cast hu2.le)
    have e : |(k : ℝ)| * Real.log 2 = |(k : ℝ) * Real.log 2| := by
      rw [abs_mul, abs_of_pos hlog2]
    have e2 : (k : ℝ) * Real.log 2 = Real.log x - Real.log u := by linarith
    rw [e, e2]
    calc |Real.log x - Real.log u| ≤ |Real.log x| + |Real.log u| := abs_sub _ _
      _ ≤ |Real.log x| + Real.log 2 := by rw [abs_of_nonneg hlu0]; linarith
  obtain ⟨h1, h2, h3⟩ := log_scaled_enclosure hu1 hu2.le k J J2 rfl rfl
  refine ⟨k, u, J, J2, hu1, hu2, hxu, hcount, _, _, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hxR]; exact h1
  · rw [hxR]; exact h2
  · refine h3.trans ?_
    have hk0 : (0 : ℚ) < |(k : ℚ)| + 1 := by positivity
    have e1 : (1 / 9 : ℚ) ^ J * (3 / 4) < w / 2 := by
      rw [lt_div_iff₀ (by norm_num)] at hJ; exact hJ
    have e2 : (1 / 9 : ℚ) ^ J2 * (|(k : ℚ)| + 1) * (3 / 4) < w / 2 := by
      rw [lt_div_iff₀ hk0, lt_div_iff₀ (by norm_num)] at hJ2; exact hJ2
    have e3 : (0 : ℚ) ≤ (1 / 9 : ℚ) ^ J2 * (3 / 4) := by positivity
    nlinarith [abs_nonneg (k : ℚ)]

end LogEnclosure

/-! ## Part B.  Conditional test factors and the block model -/

section Core

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- `K ≥ 0` is a conditional test factor given `𝒢`: `E[G K] ≤ E[G]` for every nonnegative
`𝒢`-measurable weight `G`.  This is the integrated form of `E[K | 𝒢] ≤ 1`. -/
def CondLeOne (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (K : Ω → ℝ) : Prop :=
  ∀ G : Ω → ℝ≥0∞, Measurable[𝒢] G → ∫⁻ ω, G ω * ENNReal.ofReal (K ω) ∂μ ≤ ∫⁻ ω, G ω ∂μ

/-- A function of a countably-valued `m`-measurable index and of `ω` is `m`-measurable
when each of its sections is. -/
lemma measurable_dep {κ : Type*} [Countable κ] {m : MeasurableSpace Ω} {β : Type*}
    [MeasurableSpace β] {J : Ω → κ} (hJ : ∀ k, MeasurableSet[m] {ω | J ω = k})
    {f : κ → Ω → β} (hf : ∀ k, Measurable[m] (f k)) : Measurable[m] fun ω => f (J ω) ω := by
  intro s hs
  have : (fun ω => f (J ω) ω) ⁻¹' s = ⋃ k, ({ω | J ω = k} ∩ f k ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨J ω, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      have hk' : J ω = k := hk
      rw [hk']; exact h
  rw [this]
  exact MeasurableSet.iUnion fun k => (hJ k).inter (hf k hs)

/-- Bounded case of `affine_step`, on a `𝒢`-measurable set. -/
lemma affine_set_bdd [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0)
    {X mf F A B : Ω → ℝ} (hXm : Measurable[m0] X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : μ[X | 𝒢] =ᵐ[μ] mf) (hFm : Measurable[m0] F) (hF0 : ∀ ω, 0 ≤ F ω)
    (hAm : Measurable[𝒢] A) (hBm : Measurable[𝒢] B)
    (hle : ∀ ω, F ω ≤ A ω + B ω * X ω) (hone : ∀ ω, A ω + B ω * mf ω ≤ 1)
    {S : Set Ω} (hS : MeasurableSet[𝒢] S) {C : ℝ} (hC : ∀ ω ∈ S, |A ω| ≤ C ∧ |B ω| ≤ C) :
    ∫⁻ ω in S, ENNReal.ofReal (F ω) ∂μ ≤ μ S := by
  have hS0 : MeasurableSet[m0] S := h𝒢 S hS
  obtain ⟨A', hA'⟩ : ∃ A' : Ω → ℝ, A' = S.indicator A := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Ω → ℝ, B' = S.indicator B := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : Ω → ℝ, F' = S.indicator F := ⟨_, rfl⟩
  have hA'm : Measurable[𝒢] A' := by rw [hA']; exact hAm.indicator hS
  have hB'm : Measurable[𝒢] B' := by rw [hB']; exact hBm.indicator hS
  have hF'm : Measurable[m0] F' := by rw [hF']; exact hFm.indicator hS0
  have hA'b : ∀ ω, |A' ω| ≤ |C| := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [hA', Set.indicator_of_mem hω]; exact (hC ω hω).1.trans (le_abs_self C)
    · rw [hA', Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg C
  have hB'b : ∀ ω, |B' ω| ≤ |C| := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [hB', Set.indicator_of_mem hω]; exact (hC ω hω).2.trans (le_abs_self C)
    · rw [hB', Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg C
  have hBXb : ∀ ω, |B' ω * X ω| ≤ |C| := by
    intro ω
    have h1 := hX ω
    rw [abs_mul, abs_of_nonneg h1.1]
    calc |B' ω| * X ω ≤ |B' ω| * 1 := mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)
      _ ≤ |C| := by rw [mul_one]; exact hB'b ω
  have hXint : Integrable X μ :=
    Integrable.of_mem_Icc 0 1 hXm.aemeasurable (Eventually.of_forall hX)
  have hA'int : Integrable A' μ :=
    Integrable.of_mem_Icc (-|C|) |C| (hA'm.mono h𝒢 le_rfl).aemeasurable
      (Eventually.of_forall fun ω => abs_le.mp (hA'b ω))
  have hB'X : Integrable (B' * X) μ :=
    Integrable.of_mem_Icc (-|C|) |C| ((hB'm.mono h𝒢 le_rfl).mul hXm).aemeasurable
      (Eventually.of_forall fun ω => abs_le.mp (hBXb ω))
  have hF'le : ∀ ω, F' ω ≤ A' ω + B' ω * X ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [hF', hA', hB', Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        Set.indicator_of_mem hω]
      exact hle ω
    · rw [hF', hA', hB', Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
        Set.indicator_of_notMem hω]
      simp
  have hF'0 : ∀ ω, 0 ≤ F' ω := by
    intro ω
    rw [hF']
    exact Set.indicator_nonneg (fun ω _ => hF0 ω) ω
  have hF'int : Integrable F' μ :=
    Integrable.of_mem_Icc 0 (2 * |C|) hF'm.aemeasurable
      (Eventually.of_forall fun ω => ⟨hF'0 ω, by
        have h1 := hF'le ω
        have h2 := (abs_le.mp (hA'b ω)).2
        have h3 := (abs_le.mp (hBXb ω)).2
        linarith⟩)
  have hpull : μ[B' * X | 𝒢] =ᵐ[μ] B' * μ[X | 𝒢] :=
    condExp_stronglyMeasurable_mul_of_bound h𝒢 hB'm.stronglyMeasurable hXint |C|
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB'b ω)
  have hW : (fun ω => A' ω + (μ[B' * X | 𝒢]) ω) ≤ᵐ[μ] S.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hpull, hmean] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
    by_cases hω : ω ∈ S
    · rw [hA', hB', Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact hone ω
    · rw [hA', hB', Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
        Set.indicator_of_notMem hω]
      simp
  have hint1 : ∫ ω, F' ω ∂μ ≤ μ.real S := by
    calc ∫ ω, F' ω ∂μ ≤ ∫ ω, (A' ω + (B' * X) ω) ∂μ :=
          integral_mono hF'int (hA'int.add hB'X) (fun ω => hF'le ω)
      _ = ∫ ω, A' ω ∂μ + ∫ ω, (B' * X) ω ∂μ := integral_add hA'int hB'X
      _ = ∫ ω, A' ω ∂μ + ∫ ω, (μ[B' * X | 𝒢]) ω ∂μ := by rw [integral_condExp h𝒢]
      _ = ∫ ω, (A' ω + (μ[B' * X | 𝒢]) ω) ∂μ := (integral_add hA'int integrable_condExp).symm
      _ ≤ ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂μ :=
          integral_mono_ae (hA'int.add integrable_condExp)
            ((integrable_const 1).indicator hS0) hW
      _ = μ.real S := by rw [integral_indicator_const _ hS0, smul_eq_mul, mul_one]
  calc ∫⁻ ω in S, ENNReal.ofReal (F ω) ∂μ = ∫⁻ ω, ENNReal.ofReal (F' ω) ∂μ := by
        rw [← lintegral_indicator hS0]
        refine lintegral_congr fun ω => ?_
        by_cases hω : ω ∈ S
        · rw [hF', Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        · rw [hF', Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, ENNReal.ofReal_zero]
    _ = ENNReal.ofReal (∫ ω, F' ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hF'int (Eventually.of_forall hF'0)).symm
    _ ≤ ENNReal.ofReal (μ.real S) := ENNReal.ofReal_le_ofReal hint1
    _ = μ S := by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ S)]

/-- **Affine-majorant step.**  Let `X ∈ [0,1]` have conditional mean `mf` given `𝒢`.  If
`0 ≤ F ≤ A + B X` with `𝒢`-measurable (possibly unbounded) `A, B` and `A + B·mf ≤ 1`, then
`E[F | 𝒢] ≤ 1` in integrated form.  All conditional one-step bounds below are instances
(convexity for Hoeffding and the Bernoulli-MGF e-value, Fan's inequality for empirical
Bernstein). -/
theorem affine_step [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0)
    {X mf F A B : Ω → ℝ} (hXm : Measurable[m0] X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : μ[X | 𝒢] =ᵐ[μ] mf) (hFm : Measurable[m0] F) (hF0 : ∀ ω, 0 ≤ F ω)
    (hAm : Measurable[𝒢] A) (hBm : Measurable[𝒢] B)
    (hle : ∀ ω, F ω ≤ A ω + B ω * X ω) (hone : ∀ ω, A ω + B ω * mf ω ≤ 1) :
    CondLeOne μ 𝒢 F := by
  intro G hG
  refine lintegral_mul_le_of_setLIntegral_le h𝒢 (ENNReal.measurable_ofReal.comp hFm)
    (fun S hS => ?_) hG
  have hJm : Measurable[𝒢] fun ω => ⌊|A ω| + |B ω|⌋ :=
    ((continuous_abs.measurable.comp hAm).add (continuous_abs.measurable.comp hBm)).floor
  obtain ⟨Bj, hBj⟩ : ∃ Bj : ℤ → Set Ω,
      Bj = fun j => S ∩ (fun ω => ⌊|A ω| + |B ω|⌋) ⁻¹' {j} := ⟨_, rfl⟩
  have hBm' : ∀ j, MeasurableSet[𝒢] (Bj j) := fun j => by
    rw [hBj]; exact hS.inter (hJm (measurableSet_singleton j))
  have hdisj : Pairwise (Function.onFun Disjoint Bj) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left, hBj]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    have h1' : ⌊|A ω| + |B ω|⌋ = i := h1
    have h2' : ⌊|A ω| + |B ω|⌋ = j := h2
    exact hij (h1'.symm.trans h2')
  have hU : ⋃ j, Bj j = S := by
    ext ω
    simp [hBj]
  calc ∫⁻ ω in S, ENNReal.ofReal (F ω) ∂μ
      = ∫⁻ ω in ⋃ j, Bj j, ENNReal.ofReal (F ω) ∂μ := by rw [hU]
    _ = ∑' j, ∫⁻ ω in Bj j, ENNReal.ofReal (F ω) ∂μ :=
        lintegral_iUnion (fun j => h𝒢 _ (hBm' j)) hdisj _
    _ ≤ ∑' j, μ (Bj j) := by
        refine tsum_le_tsum fun j => ?_
        refine affine_set_bdd h𝒢 hXm hX hmean hFm hF0 hAm hBm hle hone (hBm' j)
          (C := (j : ℝ) + 1) fun ω hω => ?_
        rw [hBj] at hω
        have hj : ⌊|A ω| + |B ω|⌋ = j := hω.2
        have h1 := Int.lt_floor_add_one (|A ω| + |B ω|)
        rw [hj] at h1
        have h2 := abs_nonneg (A ω)
        have h3 := abs_nonneg (B ω)
        exact ⟨by linarith, by linarith⟩
    _ = μ S := by rw [← measure_iUnion hdisj (fun j => h𝒢 _ (hBm' j)), hU]

/-- Products of conditional test factors along a filtration: if each `K t ≥ 0` is
`ℱ (t+1)`-measurable with `E[K t | ℱ t] ≤ 1`, then `E[∏_{t<n} K t | ℱ 0] ≤ 1`. -/
theorem condLeOne_prod (ℱ : Filtration ℕ m0) {K : ℕ → Ω → ℝ} (hK0 : ∀ t ω, 0 ≤ K t ω)
    (hKm : ∀ t, Measurable[ℱ (t + 1)] (K t)) (hstep : ∀ t, CondLeOne μ (ℱ t) (K t)) (n : ℕ) :
    CondLeOne μ (ℱ 0) (fun ω => ∏ t ∈ range n, K t ω) := by
  induction n with
  | zero =>
    intro G hG
    simp
  | succ n ih =>
    intro G hG
    have hPm : Measurable[ℱ n] (fun ω => ∏ t ∈ range n, K t ω) :=
      Finset.measurable_prod _ fun t ht =>
        (hKm t).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.mp ht))) le_rfl
    have hG' : Measurable[ℱ n] (fun ω => G ω * ENNReal.ofReal (∏ t ∈ range n, K t ω)) :=
      (hG.mono (ℱ.mono (Nat.zero_le n)) le_rfl).mul (ENNReal.measurable_ofReal.comp hPm)
    calc ∫⁻ ω, G ω * ENNReal.ofReal (∏ t ∈ range (n + 1), K t ω) ∂μ
        = ∫⁻ ω, (G ω * ENNReal.ofReal (∏ t ∈ range n, K t ω)) * ENNReal.ofReal (K n ω) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [prod_range_succ, ENNReal.ofReal_mul (prod_nonneg fun t _ => hK0 t ω), mul_assoc]
      _ ≤ ∫⁻ ω, G ω * ENNReal.ofReal (∏ t ∈ range n, K t ω) ∂μ := hstep n _ hG'
      _ ≤ ∫⁻ ω, G ω ∂μ := ih G hG

/-- The same with an `ℱ 0`-measurable random number `N` of factors. -/
theorem condLeOne_prod_random (ℱ : Filtration ℕ m0) {K : ℕ → Ω → ℝ} (hK0 : ∀ t ω, 0 ≤ K t ω)
    (hKm : ∀ t, Measurable[ℱ (t + 1)] (K t)) (hstep : ∀ t, CondLeOne μ (ℱ t) (K t))
    {N : Ω → ℕ} (hN : ∀ n, MeasurableSet[ℱ 0] {ω | N ω = n}) :
    CondLeOne μ (ℱ 0) (fun ω => ∏ t ∈ range (N ω), K t ω) := by
  intro G hG
  have hGn : ∀ n, Measurable[ℱ 0] (({ω | N ω = n}).indicator G) := fun n => hG.indicator (hN n)
  have hmem : ∀ ω, ω ∈ {ω' | N ω' = N ω} := fun ω => rfl
  have hnmem : ∀ ω n, n ≠ N ω → ω ∉ {ω' | N ω' = n} := fun ω n hn h => hn h.symm
  have e1 : ∀ ω, G ω * ENNReal.ofReal (∏ t ∈ range (N ω), K t ω)
      = ∑' n, ({ω | N ω = n}).indicator G ω * ENNReal.ofReal (∏ t ∈ range n, K t ω) := by
    intro ω
    rw [tsum_eq_single (N ω), Set.indicator_of_mem (hmem ω)]
    intro n hn
    rw [Set.indicator_of_notMem (hnmem ω n hn), zero_mul]
  have e2 : ∀ ω, G ω = ∑' n, ({ω | N ω = n}).indicator G ω := by
    intro ω
    rw [tsum_eq_single (N ω), Set.indicator_of_mem (hmem ω)]
    intro n hn
    rw [Set.indicator_of_notMem (hnmem ω n hn)]
  have hPm : ∀ n, Measurable[m0] (fun ω => ∏ t ∈ range n, K t ω) := fun n =>
    Finset.measurable_prod _ fun t _ => (hKm t).mono (ℱ.le _) le_rfl
  calc ∫⁻ ω, G ω * ENNReal.ofReal (∏ t ∈ range (N ω), K t ω) ∂μ
      = ∫⁻ ω, ∑' n, ({ω | N ω = n}).indicator G ω *
          ENNReal.ofReal (∏ t ∈ range n, K t ω) ∂μ := lintegral_congr e1
    _ = ∑' n, ∫⁻ ω, ({ω | N ω = n}).indicator G ω *
          ENNReal.ofReal (∏ t ∈ range n, K t ω) ∂μ :=
        lintegral_tsum fun n => (((hGn n).mono (ℱ.le 0) le_rfl).mul
          (ENNReal.measurable_ofReal.comp (hPm n))).aemeasurable
    _ ≤ ∑' n, ∫⁻ ω, ({ω | N ω = n}).indicator G ω ∂μ :=
        tsum_le_tsum fun n => condLeOne_prod ℱ hK0 hKm hstep n _ (hGn n)
    _ = ∫⁻ ω, ∑' n, ({ω | N ω = n}).indicator G ω ∂μ :=
        (lintegral_tsum fun n => ((hGn n).mono (ℱ.le 0) le_rfl).aemeasurable).symm
    _ = ∫⁻ ω, G ω ∂μ := lintegral_congr fun ω => (e2 ω).symm

/-- Mixtures: if each `K k` is a conditional test factor and `π ≥ 0` are `𝒢`-measurable
weights, then `E[G ∑_k π_k K_k] ≤ E[G ∑_k π_k]`. -/
theorem condLeOne_mixture {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0) {κ : Type*} [Fintype κ]
    {K : κ → Ω → ℝ} (hKm : ∀ k, Measurable[m0] (K k)) (hK : ∀ k, CondLeOne μ 𝒢 (K k))
    {π : κ → Ω → ℝ} (hπm : ∀ k, Measurable[𝒢] (π k))
    {G : Ω → ℝ≥0∞} (hG : Measurable[𝒢] G) :
    ∫⁻ ω, G ω * ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (K k ω) ∂μ
      ≤ ∫⁻ ω, G ω * ∑ k, ENNReal.ofReal (π k ω) ∂μ := by
  have hGk : ∀ k, Measurable[𝒢] fun ω => G ω * ENNReal.ofReal (π k ω) := fun k =>
    hG.mul (ENNReal.measurable_ofReal.comp (hπm k))
  calc ∫⁻ ω, G ω * ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (K k ω) ∂μ
      = ∫⁻ ω, ∑ k, (G ω * ENNReal.ofReal (π k ω)) * ENNReal.ofReal (K k ω) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [mul_sum]
        exact sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
    _ = ∑ k, ∫⁻ ω, (G ω * ENNReal.ofReal (π k ω)) * ENNReal.ofReal (K k ω) ∂μ :=
        lintegral_finsetSum _ fun k _ => ((hGk k).mono h𝒢 le_rfl).mul
          (ENNReal.measurable_ofReal.comp (hKm k))
    _ ≤ ∑ k, ∫⁻ ω, G ω * ENNReal.ofReal (π k ω) ∂μ :=
        sum_le_sum fun k _ => hK k _ (hGk k)
    _ = ∫⁻ ω, ∑ k, G ω * ENNReal.ofReal (π k ω) ∂μ :=
        (lintegral_finsetSum _ fun k _ => (hGk k).mono h𝒢 le_rfl).symm
    _ = ∫⁻ ω, G ω * ∑ k, ENNReal.ofReal (π k ω) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [mul_sum]

/-! ### Deterministic one-step inequalities -/

/-- Chord bound from convexity: `e^{a y} ≤ 1 - y + y e^a` for `y ∈ [0,1]`. -/
lemma exp_mul_le_chord (a : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (a * y) ≤ 1 - y + y * Real.exp a := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ a) (sub_nonneg.mpr hy.2) hy.1
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm]
  exact h

/-- Hoeffding's lemma for a Bernoulli variable, in closed form:
`1 - m + m e^a ≤ exp (a m + a²/8)` for `m ∈ [0,1]`. -/
lemma bernoulli_mgf_le {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    1 - m + m * Real.exp a ≤ Real.exp (a * m + a ^ 2 / 8) := by
  have h1m : 0 ≤ 1 - m := sub_nonneg.mpr hm.2
  obtain ⟨ν, hν⟩ : ∃ ν : Measure Bool, ν = ENNReal.ofReal (1 - m) • Measure.dirac false
      + ENNReal.ofReal m • Measure.dirac true := ⟨_, rfl⟩
  have huniv : ν Set.univ = ENNReal.ofReal (1 - m) + ENNReal.ofReal m := by
    rw [hν]; simp
  have : IsProbabilityMeasure ν := ⟨by
    rw [huniv, ← ENNReal.ofReal_add h1m hm.1, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hf : ν {false} = ENNReal.ofReal (1 - m) := by rw [hν]; simp
  have ht : ν {true} = ENNReal.ofReal m := by rw [hν]; simp
  have hint : ∀ f : Bool → ℝ, ∫ b, f b ∂ν = (1 - m) * f false + m * f true := by
    intro f
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, measureReal_def,
      measureReal_def, hf, ht, ENNReal.toReal_ofReal h1m, ENNReal.toReal_ofReal hm.1,
      smul_eq_mul, smul_eq_mul]
    ring
  have hmean : ∫ b, (fun b : Bool => cond b (1 : ℝ) 0) b ∂ν = m := by
    rw [hint]; simp
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun b : Bool => cond b (1 : ℝ) 0)
    (a := 0) (b := 1) (Measurable.of_discrete).aemeasurable
    (Eventually.of_forall fun b => by cases b <;> simp)
  have hmgf := hsub.mgf_le a
  rw [hmean] at hmgf
  simp only [mgf] at hmgf
  rw [hint] at hmgf
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    rw [sub_zero, nnNorm_one]; push_cast; norm_num
  rw [hc] at hmgf
  have hmgf' : (1 - m) * Real.exp (a * (0 - m)) + m * Real.exp (a * (1 - m))
      ≤ Real.exp (1 / 4 * a ^ 2 / 2) := hmgf
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (a * m) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have e1 : Real.exp (a * (0 - m)) = E⁻¹ := by
    rw [hE, ← Real.exp_neg]; congr 1; ring
  have e2 : Real.exp (a * (1 - m)) = Real.exp a * E⁻¹ := by
    rw [hE, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [e1, e2] at hmgf'
  have hEE : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
  calc 1 - m + m * Real.exp a = E * ((1 - m) * E⁻¹ + m * (Real.exp a * E⁻¹)) := by
        linear_combination (-(1 - m) - m * Real.exp a) * hEE
    _ ≤ E * Real.exp (1 / 4 * a ^ 2 / 2) := mul_le_mul_of_nonneg_left hmgf' hE0.le
    _ = Real.exp (a * m + a ^ 2 / 8) := by
        rw [hE, ← Real.exp_add]; congr 1; ring

/-- **Conditional Hoeffding step with a conditionally known coefficient.**  If
`X ∈ [0,1]` has conditional mean `mf ∈ [0,1]` given `𝒢` and `a` is `𝒢`-measurable, then
`E[exp (a (X - mf) - a²/8) | 𝒢] ≤ 1`. -/
theorem hoeffding_step [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0)
    {X mf a : Ω → ℝ} (hXm : Measurable[m0] X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : μ[X | 𝒢] =ᵐ[μ] mf) (hmfm : Measurable[𝒢] mf)
    (hmf : ∀ ω, mf ω ∈ Set.Icc (0 : ℝ) 1) (ha : Measurable[𝒢] a) :
    CondLeOne μ 𝒢 (fun ω => Real.exp (a ω * (X ω - mf ω) - a ω ^ 2 / 8)) := by
  have hEm : Measurable[𝒢] fun ω => Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8) :=
    (((ha.mul hmfm).neg).sub ((ha.pow_const 2).div_const 8)).exp
  refine affine_step h𝒢 hXm hX hmean ?_ (fun ω => (Real.exp_pos _).le)
    (A := fun ω => Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8))
    (B := fun ω => (Real.exp (a ω) - 1) * Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8))
    hEm ((ha.exp.sub_const 1).mul hEm) (fun ω => ?_) (fun ω => ?_)
  · have ha0 := ha.mono h𝒢 le_rfl
    have hm0 := hmfm.mono h𝒢 le_rfl
    exact ((ha0.mul (hXm.sub hm0)).sub ((ha0.pow_const 2).div_const 8)).exp
  · have h := exp_mul_le_chord (a ω) (hX ω)
    have hE := Real.exp_pos (-(a ω * mf ω) - a ω ^ 2 / 8)
    have e : Real.exp (a ω * (X ω - mf ω) - a ω ^ 2 / 8)
        = Real.exp (a ω * X ω) * Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    calc Real.exp (a ω * X ω) * Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8)
        ≤ (1 - X ω + X ω * Real.exp (a ω)) * Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right h hE.le
      _ = _ := by ring
  · have h := bernoulli_mgf_le (hmf ω) (a ω)
    have hE := Real.exp_pos (-(a ω * mf ω) - a ω ^ 2 / 8)
    calc Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8)
          + (Real.exp (a ω) - 1) * Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8) * mf ω
        = (1 - mf ω + mf ω * Real.exp (a ω)) * Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8) := by
          ring
      _ ≤ Real.exp (a ω * mf ω + a ω ^ 2 / 8) * Real.exp (-(a ω * mf ω) - a ω ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right h hE.le
      _ = 1 := by rw [← Real.exp_add]; simp

/-- **Conditional Bernoulli-MGF step.**  If `X ∈ [0,1]` has conditional mean
`mf ∈ [0,1]` given `𝒢` and `c` is `𝒢`-measurable, then
`E[exp (c X) / (1 - mf + mf e^c) | 𝒢] ≤ 1` (convexity of `y ↦ e^{c y}`). -/
theorem bernoulli_step [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0)
    {X mf c : Ω → ℝ} (hXm : Measurable[m0] X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : μ[X | 𝒢] =ᵐ[μ] mf) (hmfm : Measurable[𝒢] mf)
    (hmf : ∀ ω, mf ω ∈ Set.Icc (0 : ℝ) 1) (hc : Measurable[𝒢] c) :
    CondLeOne μ 𝒢 (fun ω => Real.exp (c ω * X ω) / (1 - mf ω + mf ω * Real.exp (c ω))) := by
  have hL : ∀ ω, 0 < 1 - mf ω + mf ω * Real.exp (c ω) := by
    intro ω
    have h1 := hmf ω
    have h2 := Real.exp_pos (c ω)
    rcases eq_or_lt_of_le h1.1 with h0 | h0
    · rw [← h0]; norm_num
    · have : 0 < mf ω * Real.exp (c ω) := mul_pos h0 h2
      linarith [h1.2]
  have hLm : Measurable[𝒢] fun ω => 1 - mf ω + mf ω * Real.exp (c ω) :=
    (hmfm.const_sub 1).add (hmfm.mul hc.exp)
  refine affine_step h𝒢 hXm hX hmean ?_ (fun ω => div_nonneg (Real.exp_pos _).le (hL ω).le)
    (A := fun ω => 1 / (1 - mf ω + mf ω * Real.exp (c ω)))
    (B := fun ω => (Real.exp (c ω) - 1) / (1 - mf ω + mf ω * Real.exp (c ω)))
    (measurable_const.div hLm) ((hc.exp.sub_const 1).div hLm) (fun ω => ?_) (fun ω => ?_)
  · exact (((hc.mono h𝒢 le_rfl).mul hXm).exp).div (hLm.mono h𝒢 le_rfl)
  · have h := exp_mul_le_chord (c ω) (hX ω)
    rw [div_mul_eq_mul_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (hL ω).le
    calc Real.exp (c ω * X ω) ≤ 1 - X ω + X ω * Real.exp (c ω) := h
      _ = 1 + (Real.exp (c ω) - 1) * X ω := by ring
  · rw [div_mul_eq_mul_div, ← add_div, div_le_one (hL ω)]
    exact le_of_eq (by ring)

/-- Deterministic step for the asymmetric empirical-Bernstein factor.  With coefficient
`c` (`= η w`), envelope `b > 0`, `|c| b < 1` and `sgn(c)(μ̂ - y) ≥ -b`,
`exp (c (θ - y) - ψ_E(|c| b)/b² (y - μ̂)²) ≤ (1 + c (μ̂ - y)) exp (c (θ - μ̂))`. -/
lemma eb_asym_step {c b y mh θ : ℝ} (hb : 0 < b) (hlam : |c| * b < 1)
    (hv : -b ≤ (if 0 ≤ c then mh - y else y - mh)) :
    Real.exp (c * (θ - y) - psiE (|c| * b) / b ^ 2 * (y - mh) ^ 2)
      ≤ (1 + c * (mh - y)) * Real.exp (c * (θ - mh)) := by
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = if 0 ≤ c then mh - y else y - mh := ⟨_, rfl⟩
  rw [← hvdef] at hv
  have hcv : |c| * v = c * (mh - y) := by
    by_cases hc : 0 ≤ c
    · rw [hvdef, ite_eq_left hc, abs_of_nonneg hc]
    · rw [hvdef, ite_eq_right hc, abs_of_neg (not_le.mp hc)]; ring
  have hvsq : v ^ 2 = (y - mh) ^ 2 := by
    by_cases hc : 0 ≤ c
    · rw [hvdef, ite_eq_left hc]; ring
    · rw [hvdef, ite_eq_right hc]
  have hξ : -1 ≤ v / b := by
    rw [le_div_iff₀ hb]; linarith
  have h := fan_exp_ineq hξ (mul_nonneg (abs_nonneg c) hb.le) hlam
  have e1 : |c| * b * (v / b) = c * (mh - y) := by
    rw [mul_assoc, mul_div_cancel₀ _ hb.ne', hcv]
  have e2 : psiE (|c| * b) * (v / b) ^ 2 = psiE (|c| * b) / b ^ 2 * (y - mh) ^ 2 := by
    rw [div_pow, hvsq]; ring
  rw [e1, e2] at h
  have e3 : Real.exp (c * (θ - y) - psiE (|c| * b) / b ^ 2 * (y - mh) ^ 2)
      = Real.exp (c * (mh - y) - psiE (|c| * b) / b ^ 2 * (y - mh) ^ 2)
        * Real.exp (c * (θ - mh)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e3]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- **Conditional asymmetric empirical-Bernstein step.**  `X ∈ [0,1]` with conditional
mean `mf`; `c`, `b`, `μ̂` are `𝒢`-measurable with `b > 0`, `|c| b < 1`, and the envelope
condition `b ≥ 1 - μ̂` if `c ≥ 0`, `b ≥ μ̂` if `c < 0` (so `sgn(c)(μ̂ - X) ≥ -b`).  Then
`E[exp (c (mf - X) - ψ_E(|c| b)/b² (X - μ̂)²) | 𝒢] ≤ 1`. -/
theorem eb_asym_condLeOne [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0)
    {X mf c b muh : Ω → ℝ} (hXm : Measurable[m0] X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : μ[X | 𝒢] =ᵐ[μ] mf) (hmfm : Measurable[𝒢] mf)
    (hc : Measurable[𝒢] c) (hbm : Measurable[𝒢] b) (hmuh : Measurable[𝒢] muh)
    (hb : ∀ ω, 0 < b ω) (hlam : ∀ ω, |c ω| * b ω < 1)
    (henv : ∀ ω, if 0 ≤ c ω then 1 - muh ω ≤ b ω else muh ω ≤ b ω) :
    CondLeOne μ 𝒢 (fun ω => Real.exp (c ω * (mf ω - X ω)
      - psiE (|c ω| * b ω) / b ω ^ 2 * (X ω - muh ω) ^ 2)) := by
  have hEm : Measurable[𝒢] fun ω => Real.exp (c ω * (mf ω - muh ω)) :=
    (hc.mul (hmfm.sub hmuh)).exp
  refine affine_step h𝒢 hXm hX hmean ?_ (fun ω => (Real.exp_pos _).le)
    (A := fun ω => (1 + c ω * muh ω) * Real.exp (c ω * (mf ω - muh ω)))
    (B := fun ω => -(c ω) * Real.exp (c ω * (mf ω - muh ω)))
    (((hc.mul hmuh).const_add 1).mul hEm) (hc.neg.mul hEm) (fun ω => ?_) (fun ω => ?_)
  · have hc0 := hc.mono h𝒢 le_rfl
    have hb0 := hbm.mono h𝒢 le_rfl
    have hm0 := hmfm.mono h𝒢 le_rfl
    have hh0 := hmuh.mono h𝒢 le_rfl
    exact ((hc0.mul (hm0.sub hXm)).sub
      (((measurable_psiE.comp ((continuous_abs.measurable.comp hc0).mul hb0)).div
        (hb0.pow_const 2)).mul ((hXm.sub hh0).pow_const 2))).exp
  · have hx := hX ω
    have hv : -b ω ≤ (if 0 ≤ c ω then muh ω - X ω else X ω - muh ω) := by
      have h := henv ω
      by_cases hc' : 0 ≤ c ω
      · rw [ite_eq_left hc'] at h ⊢; linarith [hx.2]
      · rw [ite_eq_right hc'] at h ⊢; linarith [hx.1]
    have h := eb_asym_step (θ := mf ω) (hb ω) (hlam ω) hv
    refine h.trans (le_of_eq ?_)
    ring
  · have h := one_sub_mul_exp_le_one (c ω * (mf ω - muh ω))
    calc (1 + c ω * muh ω) * Real.exp (c ω * (mf ω - muh ω))
          + -(c ω) * Real.exp (c ω * (mf ω - muh ω)) * mf ω
        = (1 - c ω * (mf ω - muh ω)) * Real.exp (c ω * (mf ω - muh ω)) := by ring
      _ ≤ 1 := h

end Core

/-! ### The validation block: counts, block means, contrasts -/

section BlockAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of observations of terminal `i` among the first `N` raw observations of a block
with sampling order `I`. -/
def cnt (I : ℕ → ι) (N : ℕ) (i : ι) : ℕ := ((range N).filter fun t => I t = i).card

/-- Per-observation weight `w_t = g_{I_t} / N_{I_t}`. -/
noncomputable def wgt (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (t : ℕ) : ℝ :=
  g (I t) / (cnt I N (I t) : ℝ)

/-- Block mean `\bar Y_i` of terminal `i`. -/
noncomputable def ybar (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) (i : ι) : ℝ :=
  (∑ t ∈ (range N).filter (fun t => I t = i), y t) / (cnt I N i : ℝ)

/-- The contrast estimate `\hat μ_z = ∑_i g_i \bar Y_i` (`\hat d_z` in
`thm:df-lcv-bounds`). -/
noncomputable def muhat (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ i, g i * ybar I N y i

lemma sum_block (I : ℕ → ι) (N : ℕ) (F : ι → ℕ → ℝ) :
    ∑ t ∈ range N, F (I t) t = ∑ i, ∑ t ∈ (range N).filter (fun t => I t = i), F i t := by
  rw [← Finset.sum_fiberwise (range N) I (fun t => F (I t) t)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t ht => ?_
  rw [(mem_filter.mp ht).2]

/-- `\hat μ - g^⊤ θ = ∑_t w_t (Y_t - θ_{I_t})` when every used coordinate is sampled. -/
lemma muhat_sub (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) (θ : ι → ℝ)
    (hpos : ∀ i, g i ≠ 0 → 0 < cnt I N i) :
    muhat g I N y - ∑ i, g i * θ i = ∑ t ∈ range N, wgt g I N t * (y t - θ (I t)) := by
  have h := sum_block I N (fun i t => g i / (cnt I N i : ℝ) * (y t - θ i))
  unfold muhat wgt
  rw [h, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hg : g i = 0
  · simp [hg]
  · have hc : (0 : ℝ) < (cnt I N i : ℝ) := by exact_mod_cast hpos i hg
    have hcard : (((range N).filter fun t => I t = i).card : ℝ) = (cnt I N i : ℝ) := rfl
    unfold ybar
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
    generalize (∑ t ∈ (range N).filter (fun t => I t = i), y t) = s
    generalize (cnt I N i : ℝ) = c at hc
    have : g i / c * (s - c * θ i) = g i * (s / c) - g i * θ i * (c / c) := by ring
    rw [this, div_self hc.ne', mul_one]

lemma muhat_eq (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ)
    (hpos : ∀ i, g i ≠ 0 → 0 < cnt I N i) :
    muhat g I N y = ∑ t ∈ range N, wgt g I N t * y t := by
  have h := muhat_sub g I N y (fun _ => 0) hpos
  simpa using h

/-- `∑_t w_t² = v = ∑_i g_i² / N_i`. -/
lemma sum_wgt_sq (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) :
    ∑ t ∈ range N, wgt g I N t ^ 2 = vproxy g (cnt I N) := by
  have h := sum_block I N (fun i _t => (g i / (cnt I N i : ℝ)) ^ 2)
  unfold wgt vproxy
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  have hcard : (((range N).filter fun t => I t = i).card : ℝ) = (cnt I N i : ℝ) := rfl
  rw [sum_const, nsmul_eq_mul, hcard]
  generalize (cnt I N i : ℝ) = c
  by_cases hc : c = 0
  · simp [hc]
  · rw [div_pow, sq c, ← div_div, mul_div_assoc', mul_div_cancel_left₀ _ hc]

lemma vproxy_nonneg (g : ι → ℝ) (N : ι → ℕ) : 0 ≤ vproxy g N :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma vproxy_pos {g : ι → ℝ} {N : ι → ℕ} {z : ι} (hg : g z ≠ 0) (hN : 0 < N z) :
    0 < vproxy g N := by
  have h1 : 0 < g z ^ 2 / (N z : ℝ) := by
    have : (0 : ℝ) < N z := by exact_mod_cast hN
    positivity
  exact lt_of_lt_of_le h1
    (single_le_sum (f := fun i => g i ^ 2 / (N i : ℝ))
      (fun i _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (mem_univ z))

lemma muhat_neg (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) :
    muhat (fun i => -g i) I N y = -muhat g I N y := by
  unfold muhat
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma vproxy_neg (g : ι → ℝ) (N : ι → ℕ) : vproxy (fun i => -g i) N = vproxy g N := by
  unfold vproxy
  exact sum_congr rfl fun i _ => by rw [neg_sq]

/-- Incorrectness of a retained set: some terminal beats every retained terminal by more
than `ε`; equivalently `R(a,θ) = max_i θ_i - max_{y ∈ S} θ_y > ε`
(`incorrect_iff_regret`). -/
def Incorrect (θ : ι → ℝ) (ε : ℝ) (S : Finset ι) : Prop := ∃ z, ∀ y ∈ S, θ y + ε < θ z

lemma incorrect_iff_regret [Nonempty ι] (θ : ι → ℝ) (ε : ℝ) {S : Finset ι} (hS : S.Nonempty) :
    Incorrect θ ε S ↔ ε < univ.sup' univ_nonempty θ - S.sup' hS θ := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy, hymax⟩ := exists_mem_eq_sup' hS θ
    have h1 := hz y hy
    have h2 : θ z ≤ univ.sup' univ_nonempty θ := le_sup' θ (mem_univ z)
    rw [hymax]
    linarith
  · intro h
    obtain ⟨z, -, hzmax⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) θ
    refine ⟨z, fun y hy => ?_⟩
    have h1 : θ y ≤ S.sup' hS θ := le_sup' θ hy
    rw [hzmax] at h
    linarith

lemma Incorrect.not_mem {θ : ι → ℝ} {ε : ℝ} {S : Finset ι} (hε : 0 ≤ ε) {z : ι}
    (hz : ∀ y ∈ S, θ y + ε < θ z) : z ∉ S := fun h => by
  have := hz z h
  linarith

/-- For a wrong action and its offending outsider `z`, every mixture contrast satisfies
`g_z^⊤ θ ≥ ε` (indeed `> ε`): a mixture cannot exceed the maximum retained mean. -/
lemma contrast_dot_ge {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) {θ : ι → ℝ} {ε : ℝ} {z : ι}
    (hz : ∀ y ∈ S, θ y + ε < θ z) : ε ≤ ∑ i, contrast p z i * θ i := by
  rw [contrast_dot hp]
  have h1 : ∀ y ∈ S, θ y ≤ θ z - ε := fun y hy => by have := hz y hy; linarith
  have := mix_le hp h1
  linarith

end BlockAlgebra

/-! ### The observation contract and the conditional weighted Hoeffding bound -/

section Block

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Observation contract `eq:c9-model` for one validation block.**  `ℱ 0` is the
planning history, `ℱ t` adds the first `t` raw observations of the block.  `Y t ∈ [0,1]`
is `ℱ (t+1)`-measurable with `E[Y t | ℱ t] = θ_{I_t}`; the sampling order `I` and the
block length `N` are frozen given the history (`ℱ 0`-measurable). -/
structure Contract (μ : Measure Ω) (ℱ : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) (θ : ι → ℝ)
    (I : Ω → ℕ → ι) (N : Ω → ℕ) : Prop where
  meas : ∀ t, Measurable[ℱ (t + 1)] (Y t)
  mem : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1
  mean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] fun ω => θ (I ω t)
  order : ∀ t i, MeasurableSet[ℱ 0] {ω | I ω t = i}
  len : ∀ n, MeasurableSet[ℱ 0] {ω | N ω = n}

variable {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {θ : ι → ℝ} {I : Ω → ℕ → ι} {N : Ω → ℕ}

lemma Contract.meas_idx (hC : Contract μ ℱ Y θ I N) {f : ι → Ω → ℝ}
    (hf : ∀ i, Measurable[ℱ 0] (f i)) (t : ℕ) : Measurable[ℱ 0] fun ω => f (I ω t) ω :=
  measurable_dep (hC.order t) hf

lemma Contract.meas_cnt (hC : Contract μ ℱ Y θ I N) (i : ι) :
    Measurable[ℱ 0] fun ω => (cnt (I ω) (N ω) i : ℝ) := by
  refine measurable_dep (J := N) (f := fun n ω => (cnt (I ω) n i : ℝ)) hC.len fun n => ?_
  have : (fun ω => (cnt (I ω) n i : ℝ))
      = fun ω => ∑ t ∈ range n, if I ω t = i then (1 : ℝ) else 0 := by
    funext ω
    unfold cnt
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [this]
  exact Finset.measurable_sum _ fun t _ =>
    Measurable.ite (hC.order t i) measurable_const measurable_const

lemma Contract.meas_wgt (hC : Contract μ ℱ Y θ I N) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i) (t : ℕ) :
    Measurable[ℱ 0] fun ω => wgt (g ω) (I ω) (N ω) t :=
  hC.meas_idx (f := fun i ω => g ω i / (cnt (I ω) (N ω) i : ℝ))
    (fun i => (hg i).div (hC.meas_cnt i)) t

lemma Contract.meas_vproxy (hC : Contract μ ℱ Y θ I N) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i) :
    Measurable[ℱ 0] fun ω => vproxy (g ω) (cnt (I ω) (N ω)) :=
  Finset.measurable_sum _ fun i _ => ((hg i).pow_const 2).div (hC.meas_cnt i)

lemma Contract.meas_theta (hC : Contract μ ℱ Y θ I N) (t : ℕ) :
    Measurable[ℱ 0] fun ω => θ (I ω t) :=
  hC.meas_idx (f := fun i _ => θ i) (fun _ => measurable_const) t

lemma Contract.meas_len (hC : Contract μ ℱ Y θ I N) {β : Type*} [MeasurableSpace β]
    {f : ℕ → Ω → β} (hf : ∀ n, Measurable[m0] (f n)) : Measurable[m0] fun ω => f (N ω) ω :=
  measurable_dep (fun n => ℱ.le 0 _ (hC.len n)) hf

/-- Markov's inequality for a conditional test factor: an event on which `G · K ≥ 1` has
probability at most `E[G]`. -/
lemma measure_le_of_condLeOne {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0) {K : Ω → ℝ}
    (hKm : Measurable[m0] K) (hK : CondLeOne μ 𝒢 K) {G : Ω → ℝ≥0∞} (hG : Measurable[𝒢] G)
    {E : Set Ω} (hE : ∀ ω ∈ E, 1 ≤ G ω * ENNReal.ofReal (K ω)) : μ E ≤ ∫⁻ ω, G ω ∂μ := by
  have hfm : Measurable[m0] fun ω => G ω * ENNReal.ofReal (K ω) :=
    (hG.mono h𝒢 le_rfl).mul (ENNReal.measurable_ofReal.comp hKm)
  calc μ E ≤ μ {ω | 1 ≤ G ω * ENNReal.ofReal (K ω)} := measure_mono fun ω hω => hE ω hω
    _ = 1 * μ {ω | 1 ≤ G ω * ENNReal.ofReal (K ω)} := (one_mul _).symm
    _ ≤ ∫⁻ ω, G ω * ENNReal.ofReal (K ω) ∂μ := mul_meas_ge_le_lintegral hfm 1
    _ ≤ ∫⁻ ω, G ω ∂μ := hK G hG

/-- General exponential-product bound for a block: for predictable coefficients `a t`
(`ℱ t`-measurable), `E[exp (∑_{t<N} a_t (Y_t - θ_{I_t}) - ∑_{t<N} a_t²/8) | ℱ 0] ≤ 1`. -/
theorem Contract.exp_sum_condLeOne [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {a : ℕ → Ω → ℝ} (ha : ∀ t, Measurable[ℱ t] (a t)) :
    CondLeOne μ (ℱ 0) (fun ω => Real.exp (∑ t ∈ range (N ω),
        (a t ω * (Y t ω - θ (I ω t)) - a t ω ^ 2 / 8))) ∧
    Measurable[m0] (fun ω => Real.exp (∑ t ∈ range (N ω),
        (a t ω * (Y t ω - θ (I ω t)) - a t ω ^ 2 / 8))) := by
  have hmθ : ∀ t, Measurable[ℱ t] fun ω => θ (I ω t) := fun t =>
    (hC.meas_theta t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hY0 : ∀ t, Measurable[m0] (Y t) := fun t => (hC.meas t).mono (ℱ.le _) le_rfl
  have hstep : ∀ t, CondLeOne μ (ℱ t)
      (fun ω => Real.exp (a t ω * (Y t ω - θ (I ω t)) - a t ω ^ 2 / 8)) := fun t =>
    hoeffding_step (ℱ.le t) (hY0 t) (hC.mem t) (hC.mean t) (hmθ t) (fun ω => hθ _) (ha t)
  have hKm : ∀ t, Measurable[ℱ (t + 1)]
      (fun ω => Real.exp (a t ω * (Y t ω - θ (I ω t)) - a t ω ^ 2 / 8)) := fun t => by
    have h1 := (ha t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have h2 := (hmθ t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    exact ((h1.mul ((hC.meas t).sub h2)).sub ((h1.pow_const 2).div_const 8)).exp
  have hprod := condLeOne_prod_random ℱ (fun t ω => (Real.exp_pos _).le) hKm hstep hC.len
  have heq : (fun ω => Real.exp (∑ t ∈ range (N ω),
        (a t ω * (Y t ω - θ (I ω t)) - a t ω ^ 2 / 8)))
      = fun ω => ∏ t ∈ range (N ω), Real.exp (a t ω * (Y t ω - θ (I ω t)) - a t ω ^ 2 / 8) := by
    funext ω
    rw [Real.exp_sum]
  rw [heq]
  refine ⟨hprod, ?_⟩
  exact hC.meas_len (f := fun n ω => ∏ t ∈ range n,
    Real.exp (a t ω * (Y t ω - θ (I ω t)) - a t ω ^ 2 / 8)) fun n =>
      Finset.measurable_prod _ fun t _ => (hKm t).mono (ℱ.le _) le_rfl

/-- **Lemma `lem:c9-hoeffding`, moment bound `eq:c9-mgf`** (integrated form, and with a
conditionally known `λ`).  Under the contract, for an `ℱ 0`-measurable coefficient
vector `g` whose used coordinates are sampled and any `ℱ 0`-measurable real `λ`
(in particular any constant),
`E[exp (λ (\hat μ - g^⊤ θ) - λ² v / 8) | ℱ 0] ≤ 1`, i.e.
`E[exp (λ (\hat μ - g^⊤ θ)) | ℱ 0] ≤ exp (λ² v / 8)`. -/
theorem c9_hoeffding_mgf [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i) {lam : Ω → ℝ}
    (hlam : Measurable[ℱ 0] lam) :
    CondLeOne μ (ℱ 0) (fun ω => Real.exp
      (lam ω * (muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i)
        - lam ω ^ 2 * vproxy (g ω) (cnt (I ω) (N ω)) / 8)) ∧
    Measurable[m0] (fun ω => Real.exp
      (lam ω * (muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i)
        - lam ω ^ 2 * vproxy (g ω) (cnt (I ω) (N ω)) / 8)) := by
  have ha : ∀ t, Measurable[ℱ t] fun ω => lam ω * wgt (g ω) (I ω) (N ω) t := fun t =>
    (hlam.mul (hC.meas_wgt hg t)).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have h := hC.exp_sum_condLeOne hθ (a := fun t ω => lam ω * wgt (g ω) (I ω) (N ω) t) ha
  have heq : (fun ω => Real.exp
      (lam ω * (muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i)
        - lam ω ^ 2 * vproxy (g ω) (cnt (I ω) (N ω)) / 8))
      = fun ω => Real.exp (∑ t ∈ range (N ω),
        (lam ω * wgt (g ω) (I ω) (N ω) t * (Y t ω - θ (I ω t))
          - (lam ω * wgt (g ω) (I ω) (N ω) t) ^ 2 / 8)) := by
    funext ω
    congr 1
    rw [muhat_sub (g ω) (I ω) (N ω) (fun t => Y t ω) θ (hpos ω), ← sum_wgt_sq, sum_sub_distrib,
      mul_sum, mul_sum, sum_div]
    congr 1
    · exact sum_congr rfl fun t _ => by ring
    · exact sum_congr rfl fun t _ => by ring
  rw [heq]
  exact h

/-- **Lemma `lem:c9-hoeffding`, tail bound `eq:c9-tail`.**  For every `ℱ 0`-measurable
`u ≥ 0` (in particular every constant) and every history event `A ∈ ℱ 0`,
`P(A ∩ {\hat μ - g^⊤ θ ≥ u}) ≤ E[1_A exp (-2 u² / v)]`, i.e.
`P(\hat μ - g^⊤ θ ≥ u | ℱ 0) ≤ exp (-2 u² / v)`. -/
theorem c9_hoeffding_tail [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i) {u : Ω → ℝ}
    (hu : Measurable[ℱ 0] u) (hu0 : ∀ ω, 0 ≤ u ω) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    μ (A ∩ {ω | u ω ≤ muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i})
      ≤ ∫⁻ ω in A, ENNReal.ofReal
          (Real.exp (-2 * u ω ^ 2 / vproxy (g ω) (cnt (I ω) (N ω)))) ∂μ := by
  have hvm := hC.meas_vproxy hg
  have hlam : Measurable[ℱ 0] fun ω => 4 * u ω / vproxy (g ω) (cnt (I ω) (N ω)) :=
    (hu.const_mul 4).div hvm
  obtain ⟨hK, hKm⟩ := c9_hoeffding_mgf hC hθ hg hpos hlam
  have hGm : Measurable[ℱ 0] (A.indicator fun ω => ENNReal.ofReal
      (Real.exp (-2 * u ω ^ 2 / vproxy (g ω) (cnt (I ω) (N ω))))) :=
    (ENNReal.measurable_ofReal.comp ((((hu.pow_const 2).const_mul (-2)).div hvm).exp)).indicator hA
  have h := measure_le_of_condLeOne (ℱ.le 0) hKm hK hGm
    (E := A ∩ {ω | u ω ≤ muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i}) ?_
  · rwa [lintegral_indicator (ℱ.le 0 _ hA)] at h
  · rintro ω ⟨hωA, hω⟩
    have hω' : u ω ≤ muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i := hω
    rw [Set.indicator_of_mem hωA, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    generalize muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i = D at hω'
    have hv0 := vproxy_nonneg (g ω) (cnt (I ω) (N ω))
    generalize vproxy (g ω) (cnt (I ω) (N ω)) = v at hv0
    rcases eq_or_lt_of_le hv0 with hv | hv
    · rw [← hv]; simp
    · have e : -2 * u ω ^ 2 / v + (4 * u ω / v * D - (4 * u ω / v) ^ 2 * v / 8)
          = 4 * u ω / v * (D - u ω) := by
        field_simp
        ring
      rw [e]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (hu0 ω)) hv.le) (by linarith)

/-- **Lemma `lem:c9-hoeffding`, the other tail** (the centered contrast negated). -/
theorem c9_hoeffding_tail_neg [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i) {u : Ω → ℝ}
    (hu : Measurable[ℱ 0] u) (hu0 : ∀ ω, 0 ≤ u ω) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    μ (A ∩ {ω | muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i ≤ -u ω})
      ≤ ∫⁻ ω in A, ENNReal.ofReal
          (Real.exp (-2 * u ω ^ 2 / vproxy (g ω) (cnt (I ω) (N ω)))) ∂μ := by
  have h := c9_hoeffding_tail hC hθ (g := fun ω i => -g ω i) (fun i => (hg i).neg)
    (fun ω i hi => hpos ω i (fun h0 => hi (by rw [h0, neg_zero]))) hu hu0 hA
  have hvn : ∀ ω, vproxy (fun i => -g ω i) (cnt (I ω) (N ω))
      = vproxy (g ω) (cnt (I ω) (N ω)) := fun ω => vproxy_neg _ _
  simp only [hvn] at h
  refine le_trans (measure_mono ?_) h
  rintro ω ⟨hωA, hω⟩
  refine ⟨hωA, ?_⟩
  have hω' : muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i ≤ -u ω := hω
  have e1 : muhat (fun i => -g ω i) (I ω) (N ω) (fun t => Y t ω)
      = -muhat (g ω) (I ω) (N ω) (fun t => Y t ω) := muhat_neg _ _ _ _
  have e2 : ∑ i, -g ω i * θ i = -∑ i, g ω i * θ i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  show u ω ≤ muhat (fun i => -g ω i) (I ω) (N ω) (fun t => Y t ω) - ∑ i, -g ω i * θ i
  rw [e1, e2]
  linarith

/-- **The fixed-block validation test at threshold `T`** (`eq:c9-test`; with
`T = log (1/α)` this is the weighted-Hoeffding test of `thm:df-lcv-bounds` (a)).  On
any history event `A ∈ ℱ 0` on which the contrast has positive variance proxy, the
probability that the null `g^⊤ θ ≥ ε` holds and yet
`\hat μ + √(v T / 2) ≤ ε` is at most `e^{-T} P(A)`. -/
theorem c9_test_level [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i) {T ε : ℝ} (hT : 0 ≤ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hv : ∀ ω ∈ A, 0 < vproxy (g ω) (cnt (I ω) (N ω))) :
    μ (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i ∧
        muhat (g ω) (I ω) (N ω) (fun t => Y t ω)
          + Real.sqrt (vproxy (g ω) (cnt (I ω) (N ω)) * T / 2) ≤ ε})
      ≤ ENNReal.ofReal (Real.exp (-T)) * μ A := by
  have hvm := hC.meas_vproxy hg
  have hu : Measurable[ℱ 0] fun ω => Real.sqrt (vproxy (g ω) (cnt (I ω) (N ω)) * T / 2) :=
    ((hvm.mul_const T).div_const 2).sqrt
  have h := c9_hoeffding_tail_neg hC hθ hg hpos hu (fun ω => Real.sqrt_nonneg _) hA
  have hA0 : MeasurableSet[m0] A := ℱ.le 0 _ hA
  calc μ (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i ∧
        muhat (g ω) (I ω) (N ω) (fun t => Y t ω)
          + Real.sqrt (vproxy (g ω) (cnt (I ω) (N ω)) * T / 2) ≤ ε})
      ≤ μ (A ∩ {ω | muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i
          ≤ -Real.sqrt (vproxy (g ω) (cnt (I ω) (N ω)) * T / 2)}) := by
        refine measure_mono ?_
        rintro ω ⟨hωA, h1, h2⟩
        refine ⟨hωA, ?_⟩
        show muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - ∑ i, g ω i * θ i
          ≤ -Real.sqrt (vproxy (g ω) (cnt (I ω) (N ω)) * T / 2)
        linarith
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-2 *
          Real.sqrt (vproxy (g ω) (cnt (I ω) (N ω)) * T / 2) ^ 2
            / vproxy (g ω) (cnt (I ω) (N ω)))) ∂μ := h
    _ ≤ ∫⁻ _ω in A, ENNReal.ofReal (Real.exp (-T)) ∂μ := by
        refine setLIntegral_mono' hA0 fun ω hω => ?_
        have hvω := hv ω hω
        refine le_of_eq ?_
        congr 2
        rw [Real.sq_sqrt (by positivity)]
        field_simp
    _ = ENNReal.ofReal (Real.exp (-T)) * μ A := setLIntegral_const _ _

/-- **Theorem `thm:df-lcv-bounds` (a), weighted Hoeffding (`hoeffding`).**  For
`α ∈ (0,1)`, rejecting `H₀ : g^⊤ μ ≥ ε` when
`U^{Hoef}(α) = \hat d + √((v/2) log (1/α)) ≤ ε` has conditional error at most `α`:
for every history event `A ∈ ℱ 0`, `P(A ∩ {H₀ holds, reject}) ≤ α P(A)`. -/
theorem df_lcv_hoeffding [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hv : ∀ ω ∈ A, 0 < vproxy (g ω) (cnt (I ω) (N ω))) :
    μ (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i ∧
        muhat (g ω) (I ω) (N ω) (fun t => Y t ω)
          + Real.sqrt (vproxy (g ω) (cnt (I ω) (N ω)) / 2 * Real.log (1 / α)) ≤ ε})
      ≤ ENNReal.ofReal α * μ A := by
  have hT : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have h := c9_test_level hC hθ hg hpos (ε := ε) hT hA hv
  have e : Real.exp (-Real.log (1 / α)) = α := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα0]
  rw [e] at h
  refine le_trans (measure_mono ?_) h
  rintro ω ⟨hωA, h1, h2⟩
  refine ⟨hωA, h1, ?_⟩
  have e2 : vproxy (g ω) (cnt (I ω) (N ω)) * Real.log (1 / α) / 2
      = vproxy (g ω) (cnt (I ω) (N ω)) / 2 * Real.log (1 / α) := by ring
  rw [e2]
  exact h2

end Block

/-! ### Theorem `thm:c9-safety` -/

section Safety

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∑_{j ≥ 0} 1/((j+1)(j+2)) = 1`. -/
lemma hasSum_telescope : HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have h : ∀ n : ℕ, ∑ j ∈ range n, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [h]
  have : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using this

/-- The spending sequence `α_j = δ/((j+1)(j+2))` sums to `δ`. -/
lemma tsum_spending {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑' j : ℕ, ENNReal.ofReal (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))) = ENNReal.ofReal δ := by
  have h := hasSum_telescope.mul_left δ
  rw [mul_one] at h
  have e : ∀ j : ℕ, δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))
      = δ * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := fun j => by ring
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h.summable, h.tsum_eq]

/-- A property of a countably-valued `m`-measurable index is an `m`-measurable event. -/
lemma measurableSet_dep {κ : Type*} [Countable κ] {m : MeasurableSpace Ω} {J : Ω → κ}
    (hJ : ∀ k, MeasurableSet[m] {ω | J ω = k}) (P : κ → Prop) :
    MeasurableSet[m] {ω | P (J ω)} := by
  have : {ω | P (J ω)} = ⋃ k ∈ {k | P k}, {ω | J ω = k} := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · intro h; exact ⟨J ω, h, rfl⟩
    · rintro ⟨k, hk, h⟩
      have h' : J ω = k := h
      show P (J ω)
      rw [h']; exact hk
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ => hJ k

/-- **Theorem `thm:c9-safety` (safety independently of the working GP).**

Attempted validation blocks `j = 0, 1, …`.  Block `j` has its own filtration `ℱ j`
(`ℱ j 0` is the whole planning history before the block, including all earlier, failed
blocks), satisfies the observation contract `eq:c9-model` for the fixed `θ ∈ [0,1]^K`,
and freezes — as arbitrary functions of that history — a proposed action `act j`, one
mixture `p j · z ∈ Δ(S_a)` per outsider, and a sampling plan with positive counts on the
active coordinates.  `reach j` is the (history-measurable) event that block `j` is
attempted.  The block returns its action iff the test `eq:c9-test`,
`\hat μ_z + √(v_z T_j / 2) ≤ ε` for every outsider `z`, passes, where
`T_j ≥ log (1/α_j)`, `α_j = δ/((j+1)(j+2))` (`eq:c9-spending`).

Then the probability of ever returning an incorrect action is at most `δ`.  No error
budget is split across outsiders, mixtures, or candidate actions. -/
theorem c9_safety [IsProbabilityMeasure μ] {A : Type*} [Countable A] (supp : A → Finset ι)
    {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι) (N : ℕ → Ω → ℕ)
    (hC : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[ℱ j 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ) (hp : ∀ j z y, Measurable[ℱ j 0] fun ω => p j ω z y)
    (hmix : ∀ j ω z, z ∉ supp (act j ω) → IsMix (supp (act j ω)) (p j ω z))
    (hcnt : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, contrast (p j ω z) z i ≠ 0 →
      0 < cnt (I j ω) (N j ω) i)
    (reach : ℕ → Set Ω) (hreach : ∀ j, MeasurableSet[ℱ j 0] (reach j))
    (T : ℕ → ℝ) (hT : ∀ j : ℕ, Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ) ≤ T j) :
    μ (⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        ∀ z, z ∉ supp (act j ω) →
          muhat (contrast (p j ω z) z) (I j ω) (N j ω) (fun t => Y j t ω)
            + Real.sqrt (vproxy (contrast (p j ω z) z) (cnt (I j ω) (N j ω)) * T j / 2) ≤ ε})
      ≤ ENNReal.ofReal δ := by
  classical
  refine (measure_iUnion_le _).trans ?_
  rw [← tsum_spending hδ0.le]
  refine tsum_le_tsum fun j => ?_
  -- the frozen contrast of the deterministic offending outsider
  obtain ⟨g, hgdef⟩ : ∃ g : Ω → ι → ℝ, g = fun ω i =>
      if h : Incorrect θ ε (supp (act j ω)) then
        contrast (p j ω (Classical.choose h)) (Classical.choose h) i else 0 := ⟨_, rfl⟩
  have hgm : ∀ i, Measurable[ℱ j 0] fun ω => g ω i := by
    intro i
    rw [hgdef]
    refine measurable_dep (J := act j) (f := fun a ω =>
      if h : Incorrect θ ε (supp a) then
        contrast (p j ω (Classical.choose h)) (Classical.choose h) i else 0) (hact j) fun a => ?_
    by_cases h : Incorrect θ ε (supp a)
    · simp only [dite_eq_left h]
      unfold contrast
      exact measurable_const.sub (hp j _ i)
    · simp only [dite_eq_right h]
      exact measurable_const
  have hgω : ∀ ω (h : Incorrect θ ε (supp (act j ω))),
      g ω = contrast (p j ω (Classical.choose h)) (Classical.choose h) := by
    intro ω h
    rw [hgdef]
    funext i
    simp only [dite_eq_left h]
  have hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I j ω) (N j ω) i := by
    intro ω i hi
    by_cases h : Incorrect θ ε (supp (act j ω))
    · rw [hgω ω h] at hi
      exact hcnt j ω _ (Incorrect.not_mem hε (Classical.choose_spec h)) i hi
    · exfalso
      apply hi
      rw [hgdef]
      simp only [dite_eq_right h]
  obtain ⟨B, hB⟩ : ∃ B : Set Ω, B = reach j ∩ {ω | Incorrect θ ε (supp (act j ω))} := ⟨_, rfl⟩
  have hBm : MeasurableSet[ℱ j 0] B := by
    rw [hB]
    exact (hreach j).inter (measurableSet_dep (hact j) fun a => Incorrect θ ε (supp a))
  have hTpos : ∀ j : ℕ, 0 < Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ) := by
    intro j
    apply Real.log_pos
    rw [lt_div_iff₀ hδ0]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hT0 : 0 ≤ T j := (hTpos j).le.trans (hT j)
  have hv : ∀ ω ∈ B, 0 < vproxy (g ω) (cnt (I j ω) (N j ω)) := by
    intro ω hω
    rw [hB] at hω
    have h : Incorrect θ ε (supp (act j ω)) := hω.2
    have hz := Incorrect.not_mem hε (Classical.choose_spec h)
    have h1 : g ω (Classical.choose h) = 1 := by
      rw [hgω ω h]; exact contrast_self (hmix j ω _ hz) hz
    exact vproxy_pos (z := Classical.choose h) (by rw [h1]; exact one_ne_zero)
      (hpos ω _ (by rw [h1]; exact one_ne_zero))
  have hlevel := c9_test_level (hC j) hθ hgm hpos (ε := ε) hT0 hBm hv
  calc μ (reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        ∀ z, z ∉ supp (act j ω) →
          muhat (contrast (p j ω z) z) (I j ω) (N j ω) (fun t => Y j t ω)
            + Real.sqrt (vproxy (contrast (p j ω z) z) (cnt (I j ω) (N j ω)) * T j / 2) ≤ ε})
      ≤ μ (B ∩ {ω | ε ≤ ∑ i, g ω i * θ i ∧
        muhat (g ω) (I j ω) (N j ω) (fun t => Y j t ω)
          + Real.sqrt (vproxy (g ω) (cnt (I j ω) (N j ω)) * T j / 2) ≤ ε}) := by
        refine measure_mono ?_
        rintro ω ⟨hωr, h, hacc⟩
        have hz := Incorrect.not_mem hε (Classical.choose_spec h)
        refine ⟨by rw [hB]; exact ⟨hωr, h⟩, ?_, ?_⟩
        · rw [hgω ω h]
          exact contrast_dot_ge (hmix j ω _ hz) (Classical.choose_spec h)
        · rw [hgω ω h]
          exact hacc _ hz
    _ ≤ ENNReal.ofReal (Real.exp (-T j)) * μ B := hlevel
    _ ≤ ENNReal.ofReal (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * 1 := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) prob_le_one
        have hpos' : 0 < (((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ := by positivity
        calc Real.exp (-T j) ≤ Real.exp (-Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ)) :=
              Real.exp_le_exp.mpr (neg_le_neg (hT j))
          _ = δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
              rw [Real.exp_neg, Real.exp_log hpos', inv_div]
    _ = ENNReal.ofReal (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := mul_one _

end Safety

/-! ### Theorem `thm:df-lcv-bounds` (b), (c): mixtures of block test martingales -/

section Mixture

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Markov's inequality for a predictable mixture of conditional test factors: if on `E ⊆ A`
(`A ∈ 𝒢`) one has `c ∑_k π_k K_k ≥ 1`, with `𝒢`-measurable weights `π ≥ 0`, `∑ π ≤ 1`,
then `P(E) ≤ c P(A)`. -/
lemma measure_le_mixture {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0) {κ : Type*} [Fintype κ]
    {K : κ → Ω → ℝ} (hKm : ∀ k, Measurable[m0] (K k)) (hK : ∀ k, CondLeOne μ 𝒢 (K k))
    {π : κ → Ω → ℝ} (hπm : ∀ k, Measurable[𝒢] (π k)) (hπ0 : ∀ k ω, 0 ≤ π k ω)
    (hπ1 : ∀ ω, ∑ k, π k ω ≤ 1) {c : ℝ} {A : Set Ω} (hA : MeasurableSet[𝒢] A) {E : Set Ω}
    (hE : ∀ ω ∈ E, ω ∈ A ∧
      1 ≤ ENNReal.ofReal c * ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (K k ω)) :
    μ E ≤ ENNReal.ofReal c * μ A := by
  have hA0 : MeasurableSet[m0] A := h𝒢 A hA
  have hGm : Measurable[𝒢] (A.indicator fun _ : Ω => ENNReal.ofReal c) :=
    measurable_const.indicator hA
  have hfm : Measurable[m0] fun ω => (A.indicator fun _ : Ω => ENNReal.ofReal c) ω *
      ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (K k ω) :=
    (hGm.mono h𝒢 le_rfl).mul (Finset.measurable_sum _ fun k _ =>
      (ENNReal.measurable_ofReal.comp ((hπm k).mono h𝒢 le_rfl)).mul
        (ENNReal.measurable_ofReal.comp (hKm k)))
  have hsum : ∀ ω, ∑ k, ENNReal.ofReal (π k ω) ≤ 1 := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hπ0 k ω, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hπ1 ω)
  calc μ E ≤ μ {ω | 1 ≤ (A.indicator fun _ : Ω => ENNReal.ofReal c) ω *
          ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (K k ω)} := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨h1, h2⟩ := hE ω hω
        show 1 ≤ (A.indicator fun _ : Ω => ENNReal.ofReal c) ω * _
        rw [Set.indicator_of_mem h1]
        exact h2
    _ = 1 * μ {ω | 1 ≤ (A.indicator fun _ : Ω => ENNReal.ofReal c) ω *
          ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (K k ω)} := (one_mul _).symm
    _ ≤ ∫⁻ ω, (A.indicator fun _ : Ω => ENNReal.ofReal c) ω *
          ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (K k ω) ∂μ :=
        mul_meas_ge_le_lintegral hfm 1
    _ ≤ ∫⁻ ω, (A.indicator fun _ : Ω => ENNReal.ofReal c) ω *
          ∑ k, ENNReal.ofReal (π k ω) ∂μ := condLeOne_mixture h𝒢 hKm hK hπm hGm
    _ ≤ ∫⁻ ω, (A.indicator fun _ : Ω => ENNReal.ofReal c) ω ∂μ :=
        lintegral_mono fun ω => mul_le_of_le_one_right zero_le (hsum ω)
    _ = ENNReal.ofReal c * μ A := by
        rw [lintegral_indicator hA0, setLIntegral_const]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {θ : ι → ℝ} {I : Ω → ℕ → ι} {N : Ω → ℕ}

/-- Products of predictable one-step test factors over a block. -/
theorem Contract.prod_condLeOne (hC : Contract μ ℱ Y θ I N) {K : ℕ → Ω → ℝ}
    (hK0 : ∀ t ω, 0 ≤ K t ω) (hKm : ∀ t, Measurable[ℱ (t + 1)] (K t))
    (hstep : ∀ t, CondLeOne μ (ℱ t) (K t)) :
    CondLeOne μ (ℱ 0) (fun ω => ∏ t ∈ range (N ω), K t ω) ∧
      Measurable[m0] (fun ω => ∏ t ∈ range (N ω), K t ω) :=
  ⟨condLeOne_prod_random ℱ hK0 hKm hstep hC.len,
    hC.meas_len (f := fun n ω => ∏ t ∈ range n, K t ω) fun _ =>
      Finset.measurable_prod _ fun t _ => (hKm t).mono (ℱ.le _) le_rfl⟩

lemma Contract.meas_lt (hC : Contract μ ℱ Y θ I N) (t : ℕ) :
    MeasurableSet[ℱ 0] {ω | t < N ω} :=
  measurableSet_dep hC.len fun n => t < n

/-- The objective of the linear-tilt null supremum,
`∑_x n_x log (1 - ν_x + ν_x e^{-η w_x})`, `w_x = g_x / n_x`; `Ψ_z(η)` is its supremum over
`ν ∈ [0,1]^M` with `g^⊤ ν ≥ ε`. -/
noncomputable def klObj (g : ι → ℝ) (n : ι → ℕ) (η : ℝ) (ν : ι → ℝ) : ℝ :=
  ∑ x, (n x : ℝ) * Real.log (1 - ν x + ν x * Real.exp (-η * (g x / (n x : ℝ))))

/-- The block likelihood-ratio bound behind the linear-tilt e-value: for an
`ℱ 0`-measurable tilt `η`,
`E[exp (-η \hat d - ∑_x n_x log (1 - θ_x + θ_x e^{-η w_x})) | ℱ 0] ≤ 1`. -/
theorem linear_kl_condLeOne [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i) {η : Ω → ℝ}
    (hη : Measurable[ℱ 0] η) :
    CondLeOne μ (ℱ 0) (fun ω => Real.exp (-η ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω)
      - klObj (g ω) (cnt (I ω) (N ω)) (η ω) θ)) ∧
    Measurable[m0] (fun ω => Real.exp (-η ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω)
      - klObj (g ω) (cnt (I ω) (N ω)) (η ω) θ)) := by
  have hL : ∀ (i : ι) (c : ℝ), 0 < 1 - θ i + θ i * Real.exp c := by
    intro i c
    have h1 := hθ i
    have h2 := Real.exp_pos c
    rcases eq_or_lt_of_le h1.1 with h0 | h0
    · rw [← h0]; norm_num
    · have : 0 < θ i * Real.exp c := mul_pos h0 h2
      linarith [h1.2]
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → Ω → ℝ,
      c = fun t ω => -η ω * wgt (g ω) (I ω) (N ω) t := ⟨_, rfl⟩
  have hc0 : ∀ t, Measurable[ℱ 0] (c t) := fun t => by
    rw [hcdef]; exact hη.neg.mul (hC.meas_wgt hg t)
  have hc : ∀ t, Measurable[ℱ t] (c t) := fun t =>
    (hc0 t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hmθ : ∀ t, Measurable[ℱ t] fun ω => θ (I ω t) := fun t =>
    (hC.meas_theta t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hY0 : ∀ t, Measurable[m0] (Y t) := fun t => (hC.meas t).mono (ℱ.le _) le_rfl
  have hstep : ∀ t, CondLeOne μ (ℱ t) (fun ω => Real.exp (c t ω * Y t ω)
      / (1 - θ (I ω t) + θ (I ω t) * Real.exp (c t ω))) := fun t =>
    bernoulli_step (ℱ.le t) (hY0 t) (hC.mem t) (hC.mean t) (hmθ t) (fun ω => hθ _) (hc t)
  have hKm : ∀ t, Measurable[ℱ (t + 1)] (fun ω => Real.exp (c t ω * Y t ω)
      / (1 - θ (I ω t) + θ (I ω t) * Real.exp (c t ω))) := fun t => by
    have h1 := (hc t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have h2 := (hmθ t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    exact ((h1.mul (hC.meas t)).exp).div ((h2.const_sub 1).add (h2.mul h1.exp))
  have h := hC.prod_condLeOne (fun t ω => div_nonneg (Real.exp_pos _).le (hL _ _).le) hKm hstep
  have heq : (fun ω => Real.exp (-η ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω)
        - klObj (g ω) (cnt (I ω) (N ω)) (η ω) θ))
      = fun ω => ∏ t ∈ range (N ω), Real.exp (c t ω * Y t ω)
          / (1 - θ (I ω t) + θ (I ω t) * Real.exp (c t ω)) := by
    funext ω
    have e1 : ∀ t, Real.exp (c t ω * Y t ω) / (1 - θ (I ω t) + θ (I ω t) * Real.exp (c t ω))
        = Real.exp (c t ω * Y t ω
            - Real.log (1 - θ (I ω t) + θ (I ω t) * Real.exp (c t ω))) := fun t => by
      rw [Real.exp_sub, Real.exp_log (hL _ _)]
    simp_rw [e1]
    rw [← Real.exp_sum, sum_sub_distrib]
    congr 2
    · rw [muhat_eq (g ω) (I ω) (N ω) (fun t => Y t ω) (hpos ω), mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [hcdef]; ring
    · have hb := sum_block (I ω) (N ω) (fun i _t => Real.log (1 - θ i + θ i *
        Real.exp (-η ω * (g ω i / (cnt (I ω) (N ω) i : ℝ)))))
      unfold klObj
      rw [hcdef]
      unfold wgt
      rw [hb]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const, nsmul_eq_mul]
      rfl
  rw [heq]
  exact h

/-- **Theorem `thm:df-lcv-bounds` (c), linear-tilt Bernoulli-MGF / dual-KL e-value
(`linear_kl`).**  For an `ℱ 0`-measurable tilting mixture `(π_k, η_k)` (`π ≥ 0`,
`∑ π ≤ 1`) and any `ℱ 0`-measurable upper enclosures `\overline Ψ(η_k) ≥ Ψ_z(η_k)` of the
null supremum, the statistic
`E^{KL} = ∑_k π_k exp (-η_k \hat d - \overline Ψ(η_k))` satisfies
`E[E^{KL} | ℱ 0] ≤ 1` under `H₀ : g^⊤ μ ≥ ε` (first clause, integrated over any history
event `A` on which `H₀` holds), so rejecting when `E^{KL} ≥ 1/α` has conditional error at
most `α` (second clause). -/
theorem df_lcv_linear_kl [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i)
    {κ : Type*} [Fintype κ] {π η Ψbar : κ → Ω → ℝ}
    (hπm : ∀ k, Measurable[ℱ 0] (π k)) (hηm : ∀ k, Measurable[ℱ 0] (η k))
    (hπ0 : ∀ k ω, 0 ≤ π k ω) (hπ1 : ∀ ω, ∑ k, π k ω ≤ 1) {ε : ℝ}
    (hΨ : ∀ k ω (ν : ι → ℝ), (∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) → ε ≤ ∑ x, g ω x * ν x →
      klObj (g ω) (cnt (I ω) (N ω)) (η k ω) ν ≤ Ψbar k ω)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    (∫⁻ ω in A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}, ENNReal.ofReal (∑ k, π k ω *
        Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω)) ∂μ
      ≤ μ (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i})) ∧
    ∀ α : ℝ, 0 < α →
      μ (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i ∧ 1 / α ≤ ∑ k, π k ω *
        Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω)})
      ≤ ENNReal.ofReal α * μ A := by
  obtain ⟨P, hP⟩ : ∃ P : κ → Ω → ℝ, P = fun k ω =>
      Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω)
        - klObj (g ω) (cnt (I ω) (N ω)) (η k ω) θ) := ⟨_, rfl⟩
  have hPK : ∀ k, CondLeOne μ (ℱ 0) (P k) := fun k => by
    rw [hP]; exact (linear_kl_condLeOne hC hθ hg hpos (hηm k)).1
  have hPm : ∀ k, Measurable[m0] (P k) := fun k => by
    rw [hP]; exact (linear_kl_condLeOne hC hθ hg hpos (hηm k)).2
  -- under the null, each summand is dominated by the block likelihood ratio
  have hdom : ∀ ω, ε ≤ ∑ i, g ω i * θ i → ∀ k,
      Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω) ≤ P k ω := by
    intro ω hω k
    rw [hP]
    exact Real.exp_le_exp.mpr (by have := hΨ k ω θ hθ hω; linarith)
  have hdomE : ∀ ω, ε ≤ ∑ i, g ω i * θ i →
      ENNReal.ofReal (∑ k, π k ω *
        Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω))
      ≤ ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (P k ω) := by
    intro ω hω
    have hP0 : ∀ k, 0 ≤ P k ω := fun k => by rw [hP]; exact (Real.exp_pos _).le
    calc ENNReal.ofReal (∑ k, π k ω *
          Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω))
        ≤ ENNReal.ofReal (∑ k, π k ω * P k ω) :=
          ENNReal.ofReal_le_ofReal (sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hdom ω hω k) (hπ0 k ω))
      _ = ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (P k ω) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hπ0 k ω) (hP0 k)]
          exact sum_congr rfl fun k _ => ENNReal.ofReal_mul (hπ0 k ω)
  have hnullm : MeasurableSet[ℱ 0] {ω | ε ≤ ∑ i, g ω i * θ i} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ => (hg i).mul_const (θ i))
  have hA' : MeasurableSet[ℱ 0] (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}) := hA.inter hnullm
  have hA'0 : MeasurableSet[m0] (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}) := ℱ.le 0 _ hA'
  have hsum : ∀ ω, ∑ k, ENNReal.ofReal (π k ω) ≤ 1 := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hπ0 k ω, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hπ1 ω)
  refine ⟨?_, fun α hα => ?_⟩
  · have hG1 : Measurable[ℱ 0] ((A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}).indicator
        fun _ : Ω => (1 : ℝ≥0∞)) := measurable_const.indicator hA'
    calc ∫⁻ ω in A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}, ENNReal.ofReal (∑ k, π k ω *
          Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω)) ∂μ
        ≤ ∫⁻ ω in A ∩ {ω | ε ≤ ∑ i, g ω i * θ i},
            ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (P k ω) ∂μ :=
          setLIntegral_mono' hA'0 fun ω hω => hdomE ω hω.2
      _ = ∫⁻ ω, ((A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}).indicator fun _ : Ω => (1 : ℝ≥0∞)) ω *
            ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (P k ω) ∂μ := by
          rw [← lintegral_indicator hA'0]
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, one_mul]
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
      _ ≤ ∫⁻ ω, ((A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}).indicator fun _ : Ω => (1 : ℝ≥0∞)) ω *
            ∑ k, ENNReal.ofReal (π k ω) ∂μ := condLeOne_mixture (ℱ.le 0) hPm hPK hπm hG1
      _ ≤ ∫⁻ ω, ((A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}).indicator fun _ : Ω => (1 : ℝ≥0∞)) ω ∂μ :=
          lintegral_mono fun ω => mul_le_of_le_one_right zero_le (hsum ω)
      _ = μ (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}) := by
          rw [lintegral_indicator hA'0, setLIntegral_const, one_mul]
  · refine measure_le_mixture (ℱ.le 0) hPm hPK hπm hπ0 hπ1 hA ?_
    rintro ω ⟨hωA, hnull, hrej⟩
    refine ⟨hωA, ?_⟩
    have h1 := hdomE ω hnull
    have h2 : (1 : ℝ) ≤ α * ∑ k, π k ω *
        Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω) := by
      have := mul_le_mul_of_nonneg_left hrej hα.le
      rwa [mul_one_div_cancel hα.ne'] at this
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (α * ∑ k, π k ω *
          Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω)) :=
          ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal α * ENNReal.ofReal (∑ k, π k ω *
          Real.exp (-η k ω * muhat (g ω) (I ω) (N ω) (fun t => Y t ω) - Ψbar k ω)) :=
          ENNReal.ofReal_mul hα.le
      _ ≤ ENNReal.ofReal α * ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (P k ω) :=
          mul_le_mul' le_rfl h1

/-- Lagrangian (weak-duality) upper enclosure of the null supremum: for every multiplier
`τ ≥ 0`, any bound on the box-constrained Lagrangian
`∑_x n_x log (1 - ν_x + ν_x e^{-η w_x}) + τ (g^⊤ ν - ε)` over `ν ∈ [0,1]^M` is an outward
safe enclosure `\overline Ψ ≥ Ψ_z(η)`. -/
theorem linear_kl_dual_enclosure {g : ι → ℝ} {n : ι → ℕ} {η ε τ Ψbar : ℝ} (hτ : 0 ≤ τ)
    (hbox : ∀ ν : ι → ℝ, (∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) →
      klObj g n η ν + τ * (∑ x, g x * ν x - ε) ≤ Ψbar)
    (ν : ι → ℝ) (hν : ∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) (hnull : ε ≤ ∑ x, g x * ν x) :
    klObj g n η ν ≤ Ψbar := by
  have h := hbox ν hν
  have : 0 ≤ τ * (∑ x, g x * ν x - ε) := mul_nonneg hτ (by linarith)
  linarith

/-- The asymmetric predictable envelope of `thm:df-lcv-bounds` (b):
`b_t = 1 - \hat μ_{t-1}` if `w_t > 0`, and `b_t = \hat μ_{t-1}` otherwise. -/
noncomputable def ebEnv (w mh : ℝ) : ℝ := if 0 < w then 1 - mh else mh

/-- The variance process of the asymmetric empirical-Bernstein bound for tilt `η`:
`∑_{t<N} ψ_E(η |w_t| b_t) / b_t² · (Y_t - \hat μ_{t-1})²`. -/
noncomputable def ebVarSum (w mh y : ℕ → ℝ) (N : ℕ) (η : ℝ) : ℝ :=
  ∑ t ∈ range N, psiE (η * |w t| * ebEnv (w t) (mh t)) / ebEnv (w t) (mh t) ^ 2
    * (y t - mh t) ^ 2

/-- The block test martingale of the asymmetric empirical-Bernstein bound: for an
`ℱ 0`-measurable tilt `η ≥ 0` and a predictable estimator `\hat μ ∈ [0,1]` with
`b_t > 0` and `η |w_t| b_t < 1` on the used observations,
`E[exp (η (g^⊤ θ - \hat d) - V(η)) | ℱ 0] ≤ 1`. -/
theorem emp_bernstein_condLeOne [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    {g : Ω → ι → ℝ} (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i)
    {muh : ℕ → Ω → ℝ} (hmuhm : ∀ t, Measurable[ℱ t] (muh t))
    (hmuh : ∀ t ω, muh t ω ∈ Set.Icc (0 : ℝ) 1) {η : Ω → ℝ} (hη : Measurable[ℱ 0] η)
    (hη0 : ∀ ω, 0 ≤ η ω)
    (hb : ∀ t ω, t < N ω → wgt (g ω) (I ω) (N ω) t ≠ 0 →
      0 < ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω))
    (hlam : ∀ t ω, t < N ω → wgt (g ω) (I ω) (N ω) t ≠ 0 →
      η ω * |wgt (g ω) (I ω) (N ω) t| * ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω) < 1) :
    CondLeOne μ (ℱ 0) (fun ω => Real.exp
      (η ω * (∑ i, g ω i * θ i - muhat (g ω) (I ω) (N ω) (fun t => Y t ω))
        - ebVarSum (wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω) (N ω) (η ω))) ∧
    Measurable[m0] (fun ω => Real.exp
      (η ω * (∑ i, g ω i * θ i - muhat (g ω) (I ω) (N ω) (fun t => Y t ω))
        - ebVarSum (wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω) (N ω) (η ω))) := by
  classical
  -- the predictable coefficient, switched off outside the block
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → Ω → ℝ, c = fun t ω =>
      if t < N ω then η ω * wgt (g ω) (I ω) (N ω) t else 0 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → Ω → ℝ, b = fun t ω =>
      if c t ω = 0 then 1 else ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω) := ⟨_, rfl⟩
  have hwm : ∀ t, Measurable[ℱ t] fun ω => wgt (g ω) (I ω) (N ω) t := fun t =>
    (hC.meas_wgt hg t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hcm : ∀ t, Measurable[ℱ t] (c t) := fun t => by
    rw [hcdef]
    exact Measurable.ite (ℱ.mono (Nat.zero_le t) _ (hC.meas_lt t))
      ((hη.mono (ℱ.mono (Nat.zero_le t)) le_rfl).mul (hwm t)) measurable_const
  have hEm : ∀ t, Measurable[ℱ t] fun ω => ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω) :=
    fun t => by
      unfold ebEnv
      exact Measurable.ite (measurableSet_lt measurable_const (hwm t)) ((hmuhm t).const_sub 1) (hmuhm t)
  have hbm : ∀ t, Measurable[ℱ t] (b t) := fun t => by
    rw [hbdef]
    exact Measurable.ite ((hcm t) (measurableSet_singleton 0)) measurable_const (hEm t)
  have hcω : ∀ t ω, t < N ω → c t ω = η ω * wgt (g ω) (I ω) (N ω) t := fun t ω ht => by
    rw [hcdef]; simp only [ite_eq_left ht]
  have hcne : ∀ t ω, c t ω ≠ 0 → t < N ω ∧ wgt (g ω) (I ω) (N ω) t ≠ 0 ∧ 0 < η ω := by
    intro t ω hne
    by_cases ht : t < N ω
    · rw [hcω t ω ht] at hne
      refine ⟨ht, fun h => hne (by rw [h, mul_zero]), ?_⟩
      exact lt_of_le_of_ne (hη0 ω) fun h => hne (by rw [← h, zero_mul])
    · exfalso; apply hne; rw [hcdef]; simp only [ite_eq_right ht]
  have hbω : ∀ t ω, c t ω ≠ 0 → b t ω = ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω) :=
    fun t ω hne => by rw [hbdef]; simp only [ite_eq_right hne]
  have hb0 : ∀ t ω, c t ω = 0 → b t ω = 1 := fun t ω h0 => by
    rw [hbdef]; simp only [ite_eq_left h0]
  have hbpos : ∀ t ω, 0 < b t ω := by
    intro t ω
    by_cases h0 : c t ω = 0
    · rw [hb0 t ω h0]; exact one_pos
    · obtain ⟨ht, hw, -⟩ := hcne t ω h0
      rw [hbω t ω h0]; exact hb t ω ht hw
  have hlam' : ∀ t ω, |c t ω| * b t ω < 1 := by
    intro t ω
    by_cases h0 : c t ω = 0
    · rw [h0, abs_zero, zero_mul]; exact one_pos
    · obtain ⟨ht, hw, -⟩ := hcne t ω h0
      rw [hbω t ω h0, hcω t ω ht, abs_mul, abs_of_nonneg (hη0 ω)]
      exact hlam t ω ht hw
  have henv : ∀ t ω, if 0 ≤ c t ω then 1 - muh t ω ≤ b t ω else muh t ω ≤ b t ω := by
    intro t ω
    by_cases h0 : c t ω = 0
    · rw [ite_eq_left (le_of_eq h0.symm), hb0 t ω h0]
      linarith [(hmuh t ω).1]
    · obtain ⟨ht, hw, hηpos⟩ := hcne t ω h0
      rw [hbω t ω h0]
      by_cases hc' : 0 ≤ c t ω
      · rw [ite_eq_left hc']
        have hwpos : 0 < wgt (g ω) (I ω) (N ω) t := by
          rw [hcω t ω ht] at hc'
          exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hc' hηpos) (Ne.symm hw)
        unfold ebEnv
        rw [ite_eq_left hwpos]
      · rw [ite_eq_right hc']
        have hwneg : ¬ 0 < wgt (g ω) (I ω) (N ω) t := by
          intro hwpos
          apply hc'
          rw [hcω t ω ht]
          exact mul_nonneg (hη0 ω) hwpos.le
        unfold ebEnv
        rw [ite_eq_right hwneg]
  have hmθ : ∀ t, Measurable[ℱ t] fun ω => θ (I ω t) := fun t =>
    (hC.meas_theta t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hY0 : ∀ t, Measurable[m0] (Y t) := fun t => (hC.meas t).mono (ℱ.le _) le_rfl
  have hstep : ∀ t, CondLeOne μ (ℱ t) (fun ω => Real.exp (c t ω * (θ (I ω t) - Y t ω)
      - psiE (|c t ω| * b t ω) / b t ω ^ 2 * (Y t ω - muh t ω) ^ 2)) := fun t =>
    eb_asym_condLeOne (ℱ.le t) (hY0 t) (hC.mem t) (hC.mean t) (hmθ t) (hcm t) (hbm t)
      (hmuhm t) (hbpos t) (hlam' t) (henv t)
  have hKm : ∀ t, Measurable[ℱ (t + 1)] (fun ω => Real.exp (c t ω * (θ (I ω t) - Y t ω)
      - psiE (|c t ω| * b t ω) / b t ω ^ 2 * (Y t ω - muh t ω) ^ 2)) := fun t => by
    have h1 := (hcm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have h2 := (hmθ t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have h3 := (hbm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have h4 := (hmuhm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    exact ((h1.mul (h2.sub (hC.meas t))).sub
      (((measurable_psiE.comp ((continuous_abs.measurable.comp h1).mul h3)).div
        (h3.pow_const 2)).mul (((hC.meas t).sub h4).pow_const 2))).exp
  have h := hC.prod_condLeOne (fun t ω => (Real.exp_pos _).le) hKm hstep
  have heq : (fun ω => Real.exp
      (η ω * (∑ i, g ω i * θ i - muhat (g ω) (I ω) (N ω) (fun t => Y t ω))
        - ebVarSum (wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω) (N ω) (η ω)))
      = fun ω => ∏ t ∈ range (N ω), Real.exp (c t ω * (θ (I ω t) - Y t ω)
          - psiE (|c t ω| * b t ω) / b t ω ^ 2 * (Y t ω - muh t ω) ^ 2) := by
    funext ω
    rw [← Real.exp_sum]
    congr 1
    have hD : ∑ i, g ω i * θ i - muhat (g ω) (I ω) (N ω) (fun t => Y t ω)
        = ∑ t ∈ range (N ω), wgt (g ω) (I ω) (N ω) t * (θ (I ω t) - Y t ω) := by
      have := muhat_sub (g ω) (I ω) (N ω) (fun t => Y t ω) θ (hpos ω)
      rw [← neg_sub, this, ← sum_neg_distrib]
      exact sum_congr rfl fun t _ => by ring
    unfold ebVarSum
    rw [hD, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have htN : t < N ω := mem_range.mp ht
    by_cases hw : wgt (g ω) (I ω) (N ω) t = 0
    · have hc0 : c t ω = 0 := by rw [hcω t ω htN, hw, mul_zero]
      have hps : psiE 0 = 0 := by simp [psiE]
      rw [hc0, hb0 t ω hc0, hw]
      simp [hps]
    · by_cases hη' : η ω = 0
      · have hc0 : c t ω = 0 := by rw [hcω t ω htN, hη', zero_mul]
        have hps : psiE 0 = 0 := by simp [psiE]
        rw [hc0, hb0 t ω hc0, hη']
        simp [hps]
      · have hcn : c t ω ≠ 0 := by
          rw [hcω t ω htN]; exact mul_ne_zero hη' hw
        rw [hbω t ω hcn, hcω t ω htN, abs_mul, abs_of_nonneg (hη0 ω)]
        ring
  rw [heq]
  exact h

/-- **Theorem `thm:df-lcv-bounds` (b), asymmetric predictable empirical Bernstein
(`emp_bernstein`).**  `\hat μ_{t-1} ∈ [0,1]` is any predictable estimator, with envelope
`b_t = 1 - \hat μ_{t-1}` (`w_t > 0`) or `\hat μ_{t-1}` (`w_t < 0`), `b_t > 0`; `(π_k, η_k)`
is an `ℱ 0`-measurable mixture with `π_k > 0`, `∑ π ≤ 1`, `η_k > 0`, `η_k |w_t| b_t < 1`.
Rejecting `H₀ : g^⊤ μ ≥ ε` when
`U^{EB}(α) = \hat d + min_k (log (1/(π_k α)) + V(η_k)) / η_k ≤ ε` has conditional error at
most `α`. -/
theorem df_lcv_emp_bernstein [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    {g : Ω → ι → ℝ} (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i)
    (hpos : ∀ ω i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i)
    {muh : ℕ → Ω → ℝ} (hmuhm : ∀ t, Measurable[ℱ t] (muh t))
    (hmuh : ∀ t ω, muh t ω ∈ Set.Icc (0 : ℝ) 1)
    {κ : Type*} [Fintype κ] [Nonempty κ] {π η : κ → Ω → ℝ}
    (hπm : ∀ k, Measurable[ℱ 0] (π k)) (hηm : ∀ k, Measurable[ℱ 0] (η k))
    (hπ0 : ∀ k ω, 0 < π k ω) (hπ1 : ∀ ω, ∑ k, π k ω ≤ 1) (hη0 : ∀ k ω, 0 < η k ω)
    (hb : ∀ t ω, t < N ω → wgt (g ω) (I ω) (N ω) t ≠ 0 →
      0 < ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω))
    (hlam : ∀ k t ω, t < N ω → wgt (g ω) (I ω) (N ω) t ≠ 0 →
      η k ω * |wgt (g ω) (I ω) (N ω) t| * ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω) < 1)
    {α ε : ℝ} (hα : 0 < α) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    μ (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i ∧
        muhat (g ω) (I ω) (N ω) (fun t => Y t ω) + univ.inf' univ_nonempty (fun k =>
          (Real.log (1 / (π k ω * α))
            + ebVarSum (wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω)
                (N ω) (η k ω)) / η k ω) ≤ ε})
      ≤ ENNReal.ofReal α * μ A := by
  obtain ⟨P, hP⟩ : ∃ P : κ → Ω → ℝ, P = fun k ω => Real.exp
      (η k ω * (∑ i, g ω i * θ i - muhat (g ω) (I ω) (N ω) (fun t => Y t ω))
        - ebVarSum (wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω)
            (N ω) (η k ω)) := ⟨_, rfl⟩
  have hPK : ∀ k, CondLeOne μ (ℱ 0) (P k) := fun k => by
    rw [hP]
    exact (emp_bernstein_condLeOne hC hg hpos hmuhm hmuh (hηm k) (fun ω => (hη0 k ω).le) hb
      (hlam k)).1
  have hPm : ∀ k, Measurable[m0] (P k) := fun k => by
    rw [hP]
    exact (emp_bernstein_condLeOne hC hg hpos hmuhm hmuh (hηm k) (fun ω => (hη0 k ω).le) hb
      (hlam k)).2
  refine measure_le_mixture (ℱ.le 0) hPm hPK hπm (fun k ω => (hπ0 k ω).le) hπ1 hA ?_
  rintro ω ⟨hωA, hnull, hrej⟩
  refine ⟨hωA, ?_⟩
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' (univ_nonempty (α := κ)) (fun k =>
    (Real.log (1 / (π k ω * α))
      + ebVarSum (wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω)
          (N ω) (η k ω)) / η k ω)
  rw [hk] at hrej
  have hηk := hη0 k ω
  have hπk := hπ0 k ω
  -- the k-th test martingale exceeds 1/(π_k α)
  have h1 : Real.log (1 / (π k ω * α)) ≤
      η k ω * (∑ i, g ω i * θ i - muhat (g ω) (I ω) (N ω) (fun t => Y t ω))
        - ebVarSum (wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω)
            (N ω) (η k ω) := by
    have h2 : (Real.log (1 / (π k ω * α))
        + ebVarSum (wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω)
            (N ω) (η k ω)) / η k ω
        ≤ ∑ i, g ω i * θ i - muhat (g ω) (I ω) (N ω) (fun t => Y t ω) := by linarith
    rw [div_le_iff₀ hηk] at h2
    linarith
  have h3 : 1 / (π k ω * α) ≤ P k ω := by
    rw [hP]
    calc 1 / (π k ω * α) = Real.exp (Real.log (1 / (π k ω * α))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h1
  have h4 : (1 : ℝ) ≤ α * (π k ω * P k ω) := by
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_pos hπk hα).le
    rw [mul_one_div_cancel (mul_pos hπk hα).ne'] at h5
    linarith
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (α * (π k ω * P k ω)) := ENNReal.ofReal_le_ofReal h4
    _ = ENNReal.ofReal α * (ENNReal.ofReal (π k ω) * ENNReal.ofReal (P k ω)) := by
        rw [ENNReal.ofReal_mul hα.le, ENNReal.ofReal_mul hπk.le]
    _ ≤ ENNReal.ofReal α * ∑ k, ENNReal.ofReal (π k ω) * ENNReal.ofReal (P k ω) :=
        mul_le_mul' le_rfl (single_le_sum (f := fun k =>
          ENNReal.ofReal (π k ω) * ENNReal.ofReal (P k ω)) (fun _ _ => zero_le)
          (mem_univ k))

end Mixture

/-! ### Theorem `thm:df-lcv-se-safety` -/

section SESafety

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Theorem `thm:df-lcv-se-safety` (multi-epoch survivor elimination, zero outsider
multiplicity).**

Epochs `j = 0, 1, …`; `𝒢 j` is the information `\widetilde{\mathcal F}_j` before epoch
`j` (pilot plus all earlier validation blocks).  At epoch `j` the procedure holds a
candidate `act j` and a set `surv j = F_{j-1}` of uncertified outsiders, both
`𝒢 j`-measurable: (i) `surv 0 = S(a_0)^c`, and either the candidate is retained and
`surv (j+1) = F_j`, or it is switched and the survivors are reset to `S(a_{j+1})^c`;
(ii) a per-outsider test with rejection event `rej j z` eliminates outsiders,
`F_j = {z ∈ F_{j-1} : not rejected}`; (iii) it certifies `a_j` iff `F_j = ∅`.

The only statistical input is the conditional level of each single test (hypothesis
`hvalid`): on its null event `null j z` (which contains every `ω` at which `z` beats all
retained terminals of the current candidate by more than `ε`, `hnull`), the test rejects
with conditional probability at most `α_j` given `𝒢 j`.  This is what
`df_lcv_hoeffding`, `df_lcv_emp_bernstein` and `df_lcv_linear_kl` provide, and
`valid_select` shows that a `𝒢 j`-measurable choice among such tests keeps the level.

Conclusion: the probability of ever certifying an `ε`-incorrect action is at most
`∑_j α_j ≤ δ`, with no division by the number of outsiders. -/
theorem df_lcv_se_safety [IsProbabilityMeasure μ] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ j, 𝒢 j ≤ m0)
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[𝒢 j] {ω | act j ω = a})
    (surv : ℕ → Ω → Finset ι) (hsurv : ∀ j z, MeasurableSet[𝒢 j] {ω | z ∈ surv j ω})
    (rej null : ℕ → ι → Set Ω)
    (hnull : ∀ j ω z, (∀ y ∈ supp (act j ω), θ y + ε < θ z) → ω ∈ null j z)
    (α : ℕ → ℝ)
    (hvalid : ∀ j z (B : Set Ω), MeasurableSet[𝒢 j] B →
      μ (B ∩ (null j z ∩ rej j z)) ≤ ENNReal.ofReal (α j) * μ B)
    (h0 : ∀ ω, surv 0 ω = (supp (act 0 ω))ᶜ)
    (hstep : ∀ j ω, surv (j + 1) ω =
      if act (j + 1) ω = act j ω then (surv j ω).filter (fun z => ω ∉ rej j z)
      else (supp (act (j + 1) ω))ᶜ)
    {δ : ℝ} (hsum : ∑' j, ENNReal.ofReal (α j) ≤ ENNReal.ofReal δ) :
    μ (⋃ J, {ω | Incorrect θ ε (supp (act J ω)) ∧
        (surv J ω).filter (fun z => ω ∉ rej J z) = ∅}) ≤ ENNReal.ofReal δ := by
  -- an outsider missing from `F_J` was rejected at some epoch with the same candidate
  have key : ∀ J ω z, z ∉ supp (act J ω) → z ∉ (surv J ω).filter (fun z => ω ∉ rej J z) →
      ∃ j, act j ω = act J ω ∧ z ∈ surv j ω ∧ ω ∈ rej j z := by
    intro J ω z
    induction J with
    | zero =>
      intro hz hF
      have hzs : z ∈ surv 0 ω := by rw [h0]; exact mem_compl.mpr hz
      refine ⟨0, rfl, hzs, ?_⟩
      by_contra hr
      exact hF (mem_filter.mpr ⟨hzs, hr⟩)
    | succ J ih =>
      intro hz hF
      by_cases hzs : z ∈ surv (J + 1) ω
      · refine ⟨J + 1, rfl, hzs, ?_⟩
        by_contra hr
        exact hF (mem_filter.mpr ⟨hzs, hr⟩)
      · rw [hstep] at hzs
        by_cases hsame : act (J + 1) ω = act J ω
        · rw [ite_eq_left hsame] at hzs
          obtain ⟨j, hj1, hj2, hj3⟩ := ih (by rw [← hsame]; exact hz) hzs
          exact ⟨j, hj1.trans hsame.symm, hj2, hj3⟩
        · rw [ite_eq_right hsame] at hzs
          exact absurd (mem_compl.mpr hz) hzs
  -- the deterministic offending outsider of a wrong action
  obtain ⟨Bset, hBset⟩ : ∃ Bset : ℕ → ι → Set Ω, Bset = fun j z =>
      {ω | z ∈ surv j ω} ∩ {ω | ∃ h : Incorrect θ ε (supp (act j ω)), Classical.choose h = z} :=
    ⟨_, rfl⟩
  have hBm : ∀ j z, MeasurableSet[𝒢 j] (Bset j z) := fun j z => by
    rw [hBset]
    exact (hsurv j z).inter (measurableSet_dep (hact j)
      fun a => ∃ h : Incorrect θ ε (supp a), Classical.choose h = z)
  have hBdisj : ∀ j, Set.PairwiseDisjoint (↑(univ : Finset ι)) (Bset j) := by
    intro j z _ z' _ hzz'
    rw [Function.onFun, Set.disjoint_left, hBset]
    rintro ω ⟨-, h1, e1⟩ ⟨-, h2, e2⟩
    exact hzz' (e1.symm.trans e2)
  have hcover : (⋃ J, {ω | Incorrect θ ε (supp (act J ω)) ∧
        (surv J ω).filter (fun z => ω ∉ rej J z) = ∅})
      ⊆ ⋃ j, ⋃ z ∈ (univ : Finset ι), Bset j z ∩ (null j z ∩ rej j z) := by
    intro ω hω
    obtain ⟨J, h, hF⟩ := Set.mem_iUnion.mp hω
    have hz := Incorrect.not_mem hε (Classical.choose_spec h)
    obtain ⟨j, hj1, hj2, hj3⟩ := key J ω (Classical.choose h) hz
      (by rw [hF]; exact notMem_empty _)
    have h' : Incorrect θ ε (supp (act j ω)) := by rw [hj1]; exact h
    -- the offending outsider at epoch `j` is the one chosen for the same action
    have hsame : ∀ (a b : A) (hab : a = b) (ha : Incorrect θ ε (supp a))
        (hb : Incorrect θ ε (supp b)), Classical.choose ha = Classical.choose hb := by
      intro a b hab ha hb; subst hab; rfl
    have hch : Classical.choose h' = Classical.choose h := hsame _ _ hj1 h' h
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_biUnion (mem_univ (Classical.choose h)) ?_⟩
    refine ⟨?_, hnull j ω _ ?_, hj3⟩
    · rw [hBset]; exact ⟨hj2, h', hch⟩
    · rw [hj1]; exact Classical.choose_spec h
  calc μ (⋃ J, {ω | Incorrect θ ε (supp (act J ω)) ∧
        (surv J ω).filter (fun z => ω ∉ rej J z) = ∅})
      ≤ μ (⋃ j, ⋃ z ∈ (univ : Finset ι), Bset j z ∩ (null j z ∩ rej j z)) :=
        measure_mono hcover
    _ ≤ ∑' j, μ (⋃ z ∈ (univ : Finset ι), Bset j z ∩ (null j z ∩ rej j z)) :=
        measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal (α j) := by
        refine tsum_le_tsum fun j => ?_
        calc μ (⋃ z ∈ (univ : Finset ι), Bset j z ∩ (null j z ∩ rej j z))
            ≤ ∑ z ∈ (univ : Finset ι), μ (Bset j z ∩ (null j z ∩ rej j z)) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ z ∈ (univ : Finset ι), ENNReal.ofReal (α j) * μ (Bset j z) :=
              sum_le_sum fun z _ => hvalid j z _ (hBm j z)
          _ = ENNReal.ofReal (α j) * μ (⋃ z ∈ (univ : Finset ι), Bset j z) := by
              rw [← mul_sum, measure_biUnion_finset (hBdisj j)
                fun z _ => h𝒢 j _ (hBm j z)]
          _ ≤ ENNReal.ofReal (α j) * 1 := mul_le_mul' le_rfl prob_le_one
          _ = ENNReal.ofReal (α j) := mul_one _
    _ ≤ ENNReal.ofReal δ := hsum

/-- Predictable per-outsider test selection carries no mixture penalty: if each of
finitely many tests has conditional level `c` on the null given `𝒢`, so does the test
selected by a `𝒢`-measurable rule `sel`. -/
theorem valid_select {𝒢 : MeasurableSpace Ω} {τ : Type*} [Fintype τ]
    {sel : Ω → τ} (hsel : ∀ k, MeasurableSet[𝒢] {ω | sel ω = k}) {null : Set Ω}
    {rej : τ → Set Ω} {c : ℝ≥0∞}
    (hvalid : ∀ k (B : Set Ω), MeasurableSet[𝒢] B → μ (B ∩ (null ∩ rej k)) ≤ c * μ B)
    (h𝒢 : 𝒢 ≤ m0) {B : Set Ω} (hB : MeasurableSet[𝒢] B) :
    μ (B ∩ (null ∩ {ω | ω ∈ rej (sel ω)})) ≤ c * μ B := by
  classical
  have hcov : B ∩ (null ∩ {ω | ω ∈ rej (sel ω)})
      ⊆ ⋃ k ∈ (univ : Finset τ), (B ∩ {ω | sel ω = k}) ∩ (null ∩ rej k) := by
    rintro ω ⟨hωB, hωn, hωr⟩
    refine Set.mem_biUnion (mem_univ (sel ω)) ⟨⟨hωB, rfl⟩, hωn, hωr⟩
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset τ)) fun k => B ∩ {ω | sel ω = k} := by
    intro k _ k' _ hkk'
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, e1⟩ ⟨-, e2⟩
    have e1' : sel ω = k := e1
    have e2' : sel ω = k' := e2
    exact hkk' (e1'.symm.trans e2')
  calc μ (B ∩ (null ∩ {ω | ω ∈ rej (sel ω)}))
      ≤ μ (⋃ k ∈ (univ : Finset τ), (B ∩ {ω | sel ω = k}) ∩ (null ∩ rej k)) :=
        measure_mono hcov
    _ ≤ ∑ k ∈ (univ : Finset τ), μ ((B ∩ {ω | sel ω = k}) ∩ (null ∩ rej k)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ (univ : Finset τ), c * μ (B ∩ {ω | sel ω = k}) :=
        sum_le_sum fun k _ => hvalid k _ (hB.inter (hsel k))
    _ = c * μ (⋃ k ∈ (univ : Finset τ), B ∩ {ω | sel ω = k}) := by
        rw [← mul_sum, measure_biUnion_finset hdisj fun k _ => h𝒢 _ (hB.inter (hsel k))]
    _ ≤ c * μ B := by
        refine mul_le_mul' le_rfl (measure_mono ?_)
        intro ω hω
        obtain ⟨k, -, hk⟩ := Set.mem_iUnion₂.mp hω
        exact hk.1

end SESafety

end JointRootCert.NewDF
