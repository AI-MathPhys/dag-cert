/-
Audit round 3, closing pass for the distribution-free validation results
(`app:df-localized-validation`, `app:df-completion-complexity`), on top of
`JointRootCert/NewDF.lean` and `JointRootCert/NewDFb.lean`.

* `nuStar_maximizes`, `dualPsi_isGreatest`, `linear_kl_dual_closed_form`
  (`thm:df-lcv-bounds` (c)): the closed form `ν*(τ)` maximises the box Lagrangian, so the
  dual value at `ν*(τ)` is an outward-safe enclosure of the null supremum.
* `log_enclosure_ops`, `log_enclosure_ops_unit` (`lem:df-log-enclosure`): the operation
  count `O(1 + |log x|)` of the range-reduced series routine, with explicit constants.
* `c9_completion_planner`, `c9_completion_random_init`, `as_finite_infinite_mean`
  (`thm:c9-completion`): the theorem for the manuscript's planner (minimum score over a menu
  containing the fallback, ceiling counts), and the clause on a random initial cost.
* `df_lcv_se_safety_concrete` (`thm:df-lcv-se-safety`, `thm:main-df-lcv`): safety of
  DF-LCV-SE with the three concrete tests of `thm:df-lcv-bounds` and a predictable choice
  among them.
-/
import JointRootCert.NewDFb

namespace JointRootCert.CloseDF

open Finset MeasureTheory ProbabilityTheory Filter JointRootCert.NewDF
open scoped ENNReal Topology

/-! ## `thm:df-lcv-bounds` (c): the closed-form KKT point `ν*(τ)` -/

section DualKL

variable {ι : Type*}

/-- The closed form of `thm:df-lcv-bounds` (c):
`ν*_x(τ) = clip_{[0,1]} (-n_x/(τ g_x) - 1/(e^{-η w_x} - 1))`, `w_x = g_x / n_x`. -/
noncomputable def nuStar (g : ι → ℝ) (n : ι → ℕ) (η τ : ℝ) (x : ι) : ℝ :=
  max 0 (min 1 (-(n x : ℝ) / (τ * g x) - 1 / (Real.exp (-η * (g x / (n x : ℝ))) - 1)))

lemma nuStar_mem (g : ι → ℝ) (n : ι → ℕ) (η τ : ℝ) (x : ι) :
    nuStar g n η τ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable [Fintype ι]

lemma one_add_mul_pos {ν c : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hc : -1 < c) : 0 < 1 + ν * c := by
  rcases le_or_gt 0 c with h | h
  · nlinarith [mul_nonneg h0 h]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 h).le]

/-- One coordinate of the box Lagrangian, `ν ↦ n log (1 - ν + ν e^{-η g/n}) + τ g ν`, is
maximised over `[0,1]` at the clipped stationary point. -/
lemma coord_max {n τ g η ν : ℝ} (hn : 0 < n) (hτ : 0 < τ) (hg : g ≠ 0) (hη : 0 < η)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    n * Real.log (1 - ν + ν * Real.exp (-η * (g / n))) + τ * (g * ν)
      ≤ n * Real.log (1 - max 0 (min 1 (-n / (τ * g) - 1 / (Real.exp (-η * (g / n)) - 1)))
            + max 0 (min 1 (-n / (τ * g) - 1 / (Real.exp (-η * (g / n)) - 1)))
              * Real.exp (-η * (g / n)))
        + τ * (g * max 0 (min 1 (-n / (τ * g) - 1 / (Real.exp (-η * (g / n)) - 1)))) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-η * (g / n)) - 1 := ⟨_, rfl⟩
  have he : Real.exp (-η * (g / n)) = 1 + c := by rw [hc]; ring
  have hc1 : -1 < c := by rw [hc]; linarith [Real.exp_pos (-η * (g / n))]
  have hgc : g * c < 0 := by
    rcases lt_or_gt_of_ne hg with h | h
    · have h1 : 0 < -η * (g / n) := by
        have := div_neg_of_neg_of_pos h hn
        nlinarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_zero] at h2
      have : 0 < c := by rw [hc]; linarith
      exact mul_neg_of_neg_of_pos h this
    · have h1 : -η * (g / n) < 0 := by
        have := div_pos h hn
        nlinarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_zero] at h2
      have : c < 0 := by rw [hc]; linarith
      exact mul_neg_of_pos_of_neg h this
  have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hgc; exact lt_irrefl _ hgc
  rw [← hc, he]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = -n / (τ * g) - 1 / c := ⟨_, rfl⟩
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : ℝ, ν₀ = max 0 (min 1 s) := ⟨_, rfl⟩
  rw [← hs, ← hν₀]
  have hν₀0 : 0 ≤ ν₀ := by rw [hν₀]; exact le_max_left _ _
  have hν₀1 : ν₀ ≤ 1 := by rw [hν₀]; exact max_le zero_le_one (min_le_left _ _)
  have hA : 0 < 1 + ν₀ * c := one_add_mul_pos hν₀0 hν₀1 hc1
  have hy : 0 < 1 + ν * c := one_add_mul_pos hν.1 hν.2 hc1
  have e1 : 1 - ν + ν * (1 + c) = 1 + ν * c := by ring
  have e2 : 1 - ν₀ + ν₀ * (1 + c) = 1 + ν₀ * c := by ring
  rw [e1, e2]
  have hlog : Real.log (1 + ν * c) ≤ Real.log (1 + ν₀ * c) + (ν - ν₀) * c / (1 + ν₀ * c) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hA)
    rw [Real.log_div hy.ne' hA.ne'] at h1
    have h2 : (1 + ν * c) / (1 + ν₀ * c) - 1 = (ν - ν₀) * c / (1 + ν₀ * c) := by
      rw [div_sub_one hA.ne']
      congr 1
      ring
    linarith
  have hsign : 0 ≤ (ν - ν₀) * (ν₀ - s) := by
    rcases le_total s 0 with h0 | h0
    · have h : ν₀ = 0 := by
        rw [hν₀, min_eq_right (h0.trans zero_le_one), max_eq_left h0]
      rw [h]
      nlinarith [mul_nonneg hν.1 (neg_nonneg.2 h0)]
    · rcases le_total s 1 with h1 | h1
      · have h : ν₀ = s := by rw [hν₀, min_eq_right h1, max_eq_right h0]
        rw [h]; simp
      · have h : ν₀ = 1 := by rw [hν₀, min_eq_left h1, max_eq_right zero_le_one]
        rw [h]
        nlinarith [mul_nonneg (sub_nonneg.2 hν.2) (sub_nonneg.2 h1)]
  have hD : n * c + τ * g * (1 + ν₀ * c) = τ * (g * c) * (ν₀ - s) := by
    rw [hs]
    have hτg : τ * g ≠ 0 := mul_ne_zero hτ.ne' hg
    field_simp
    ring
  have hkey : n * ((ν - ν₀) * c / (1 + ν₀ * c)) + τ * (g * ν) - τ * (g * ν₀) ≤ 0 := by
    have e : n * ((ν - ν₀) * c / (1 + ν₀ * c)) + τ * (g * ν) - τ * (g * ν₀)
        = τ * (g * c) * ((ν - ν₀) * (ν₀ - s)) / (1 + ν₀ * c) := by
      have : τ * (g * c) * ((ν - ν₀) * (ν₀ - s)) = (ν - ν₀) * (n * c + τ * g * (1 + ν₀ * c)) := by
        rw [hD]; ring
      rw [this]
      field_simp
      ring
    rw [e]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hA.le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hτ.le hgc.le) hsign
  have h3 := mul_le_mul_of_nonneg_left hlog hn.le
  rw [mul_add] at h3
  linarith

/-- **Theorem `thm:df-lcv-bounds` (c), the closed form `ν*(τ)`.**  For `η > 0`, `τ > 0`
and positive counts on the support of `g` (as the theorem assumes), the clipped KKT point
`ν*(τ)` maximises the box-constrained Lagrangian
`∑_x n_x log (1 - ν_x + ν_x e^{-η w_x}) + τ (g^⊤ ν - ε)` over `ν ∈ [0,1]^M`.
(The audit records that the formula is undefined at `τ = 0`; coordinates with `g_x = 0`
contribute a constant, so no hypothesis `g_x ≠ 0` is needed.) -/
theorem nuStar_maximizes {g : ι → ℝ} {n : ι → ℕ} {η τ : ℝ} (ε : ℝ) (hη : 0 < η) (hτ : 0 < τ)
    (hn : ∀ x, g x ≠ 0 → 0 < n x) (ν : ι → ℝ) (hν : ∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) :
    klObj g n η ν + τ * (∑ x, g x * ν x - ε)
      ≤ klObj g n η (nuStar g n η τ) + τ * (∑ x, g x * nuStar g n η τ x - ε) := by
  have key : ∀ x, (n x : ℝ) * Real.log (1 - ν x + ν x * Real.exp (-η * (g x / (n x : ℝ))))
        + τ * (g x * ν x)
      ≤ (n x : ℝ) * Real.log (1 - nuStar g n η τ x
            + nuStar g n η τ x * Real.exp (-η * (g x / (n x : ℝ))))
        + τ * (g x * nuStar g n η τ x) := by
    intro x
    by_cases hgx : g x = 0
    · simp [hgx]
    · have hnx : (0 : ℝ) < (n x : ℝ) := by exact_mod_cast hn x hgx
      exact coord_max hnx hτ hgx hη (hν x)
  have e : ∀ ν' : ι → ℝ, klObj g n η ν' + τ * (∑ x, g x * ν' x - ε)
      = ∑ x, ((n x : ℝ) * Real.log (1 - ν' x + ν' x * Real.exp (-η * (g x / (n x : ℝ))))
          + τ * (g x * ν' x)) - τ * ε := by
    intro ν'
    unfold klObj
    rw [sum_add_distrib, ← mul_sum]
    ring
  rw [e, e]
  have := sum_le_sum fun x (_ : x ∈ (univ : Finset ι)) => key x
  linarith

/-- The dual value at the closed-form point: the box Lagrangian evaluated at `ν*(τ)`. -/
noncomputable def dualPsi (g : ι → ℝ) (n : ι → ℕ) (η ε τ : ℝ) : ℝ :=
  klObj g n η (nuStar g n η τ) + τ * (∑ x, g x * nuStar g n η τ x - ε)

/-- **`thm:df-lcv-bounds` (c): `ν*(τ)` attains the dual value.**  `dualPsi` is the maximum
of the box Lagrangian over `[0,1]^M`, i.e. the Lagrange dual function at `τ`. -/
theorem dualPsi_isGreatest {g : ι → ℝ} {n : ι → ℕ} {η τ : ℝ} (ε : ℝ) (hη : 0 < η)
    (hτ : 0 < τ) (hn : ∀ x, g x ≠ 0 → 0 < n x) :
    IsGreatest {L : ℝ | ∃ ν : ι → ℝ, (∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) ∧
      L = klObj g n η ν + τ * (∑ x, g x * ν x - ε)} (dualPsi g n η ε τ) := by
  refine ⟨⟨nuStar g n η τ, nuStar_mem g n η τ, rfl⟩, ?_⟩
  rintro L ⟨ν, hν, rfl⟩
  exact nuStar_maximizes ε hη hτ hn ν hν

/-- **`thm:df-lcv-bounds` (c): the closed form yields an outward-safe enclosure.**
Composition of `nuStar_maximizes` with `NewDF.linear_kl_dual_enclosure`: for every
`τ > 0`, the dual value at `ν*(τ)` bounds the null supremum
`Ψ_z(η) = sup {∑_x n_x log (1 - ν_x + ν_x e^{-η w_x}) : ν ∈ [0,1]^M, g^⊤ ν ≥ ε}`.  This is
exactly the hypothesis `hΨ` of `NewDF.df_lcv_linear_kl` with `\overline Ψ = dualPsi`. -/
theorem linear_kl_dual_closed_form {g : ι → ℝ} {n : ι → ℕ} {η ε τ : ℝ} (hη : 0 < η)
    (hτ : 0 < τ) (hn : ∀ x, g x ≠ 0 → 0 < n x) (ν : ι → ℝ)
    (hν : ∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) (hnull : ε ≤ ∑ x, g x * ν x) :
    klObj g n η ν ≤ dualPsi g n η ε τ := by
  classical
  exact linear_kl_dual_enclosure hτ.le (fun ν' hν' => nuStar_maximizes ε hη hτ hn ν' hν') ν hν hnull

end DualKL

/-! ## `lem:df-log-enclosure`: the operation count -/

section LogOps

/-- Number of series terms used for a target width `w` when the term is multiplied by
`M`: `⌊log₂ (⌈1/w⌉ M)⌋ + 1`. -/
def logTerms (w : ℚ) (M : ℕ) : ℕ := Nat.log 2 (⌈1 / w⌉₊ * M) + 1

/-- Lower endpoint of the range-reduced enclosure of `log (2^k u)` (as in
`NewDF.log_scaled_enclosure`). -/
def logLo (k : ℤ) (u : ℚ) (J J2 : ℕ) : ℚ :=
  min ((k : ℚ) * atanhPartial (1 / 3) J2)
      ((k : ℚ) * (atanhPartial (1 / 3) J2 + atanhTail (1 / 3) J2))
    + atanhPartial ((u - 1) / (u + 1)) J

/-- Upper endpoint of the range-reduced enclosure of `log (2^k u)`. -/
def logHi (k : ℤ) (u : ℚ) (J J2 : ℕ) : ℚ :=
  max ((k : ℚ) * atanhPartial (1 / 3) J2)
      ((k : ℚ) * (atanhPartial (1 / 3) J2 + atanhTail (1 / 3) J2))
    + (atanhPartial ((u - 1) / (u + 1)) J + atanhTail ((u - 1) / (u + 1)) J)

/-- Executed scalar operations of the enclosure routine, in the cost model: two per
binary scaling (compare, halve or double), four per series term of each of the two series
(power update, odd denominator, quotient, accumulation), and sixteen for the two geometric
tails and the final combination. -/
def logOps (k : ℤ) (J J2 : ℕ) : ℕ := 2 * k.natAbs + 4 * J + 4 * J2 + 16

lemma ninth_pow_aux (n : ℕ) {M w : ℚ} (hw : 0 ≤ w) (hM : 0 ≤ M) (h : M ≤ w * n) :
    M * (1 / 9 : ℚ) ^ (Nat.log 2 n + 1) ≤ 2 / 9 * w := by
  have hn : (n : ℚ) ≤ 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hP : (0 : ℚ) < 2 ^ (Nat.log 2 n + 1) := by positivity
  have e : (1 : ℚ) / 2 ^ (Nat.log 2 n + 1) = (1 / 2) ^ Nat.log 2 n * (1 / 2) := by
    rw [← pow_succ, one_div_pow]
  have h2 : (1 / 9 : ℚ) ^ Nat.log 2 n ≤ (1 / 2) ^ Nat.log 2 n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h9 : (1 / 9 : ℚ) ^ (Nat.log 2 n + 1) ≤ 2 / 9 * (1 / 2 ^ (Nat.log 2 n + 1)) := by
    rw [pow_succ, e]
    linarith
  have hMP : M / 2 ^ (Nat.log 2 n + 1) ≤ w := by
    rw [div_le_iff₀ hP]
    nlinarith [mul_le_mul_of_nonneg_left hn hw]
  calc M * (1 / 9 : ℚ) ^ (Nat.log 2 n + 1)
      ≤ M * (2 / 9 * (1 / 2 ^ (Nat.log 2 n + 1))) := mul_le_mul_of_nonneg_left h9 hM
    _ = 2 / 9 * (M / 2 ^ (Nat.log 2 n + 1)) := by ring
    _ ≤ 2 / 9 * w := by linarith

/-- **Lemma `lem:df-log-enclosure`, the operation-count clause.**  For positive rational
`x` and target width `w > 0`, the routine (binary scaling `x = 2^k u`, `1 ≤ u < 2`;
`J = ⌊log₂ ⌈1/w⌉⌋ + 1` terms of the series of `log u`;
`J₂ = ⌊log₂ (⌈1/w⌉ |k|)⌋ + 1` terms of the series of `log 2`) returns a rational
interval of width at most `w` containing `log x`, and executes at most
`34 (1 + |log x|) + 8 ⌊log₂ ⌈1/w⌉⌋` scalar operations (`logOps`).  Built on
`NewDF.log_scaled_enclosure` (enclosure and width via `atanhTail_le`) and the scaling
count of `NewDF.exists_log_enclosure`.  The series cost itself is logarithmic in
`1 + |k|`. -/
theorem log_enclosure_ops {x : ℚ} (hx : 0 < x) {w : ℚ} (hw : 0 < w) :
    ∃ (k : ℤ) (u : ℚ), 1 ≤ u ∧ u < 2 ∧ x = 2 ^ k * u ∧
      (logLo k u (logTerms w 1) (logTerms w k.natAbs) : ℝ) ≤ Real.log x ∧
      Real.log x ≤ logHi k u (logTerms w 1) (logTerms w k.natAbs) ∧
      logHi k u (logTerms w 1) (logTerms w k.natAbs)
        - logLo k u (logTerms w 1) (logTerms w k.natAbs) ≤ w ∧
      logTerms w k.natAbs ≤ Nat.log 2 ⌈1 / w⌉₊ + Nat.log 2 k.natAbs + 2 ∧
      (logOps k (logTerms w 1) (logTerms w k.natAbs) : ℝ)
        ≤ 34 * (1 + |Real.log x|) + 8 * (Nat.log 2 ⌈1 / w⌉₊ : ℝ) := by
  obtain ⟨k, u, _, _, hu1, hu2, hxu, hcount, -⟩ := exists_log_enclosure hx hw
  refine ⟨k, u, hu1, hu2, hxu, ?_⟩
  have henc := log_scaled_enclosure hu1 hu2.le k (logTerms w 1) (logTerms w k.natAbs)
    (lo := logLo k u (logTerms w 1) (logTerms w k.natAbs))
    (hi := logHi k u (logTerms w 1) (logTerms w k.natAbs)) rfl rfl
  have hxR : (x : ℝ) = (2 : ℝ) ^ k * (u : ℝ) := by rw [hxu]; push_cast; rfl
  rw [← hxR] at henc
  obtain ⟨h1, h2, h3⟩ := henc
  have hWpos : 0 < ⌈1 / w⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hJ2 : Nat.log 2 (⌈1 / w⌉₊ * k.natAbs) ≤ Nat.log 2 ⌈1 / w⌉₊ + Nat.log 2 k.natAbs + 1 := by
    by_cases hm0 : k.natAbs = 0
    · simp [hm0]
    · have a1 : ⌈1 / w⌉₊ < 2 ^ (Nat.log 2 ⌈1 / w⌉₊ + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have a2 : k.natAbs < 2 ^ (Nat.log 2 k.natAbs + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have a3 : ⌈1 / w⌉₊ * k.natAbs < 2 ^ (Nat.log 2 ⌈1 / w⌉₊ + Nat.log 2 k.natAbs + 2) := by
        calc ⌈1 / w⌉₊ * k.natAbs
            < 2 ^ (Nat.log 2 ⌈1 / w⌉₊ + 1) * 2 ^ (Nat.log 2 k.natAbs + 1) :=
              Nat.mul_lt_mul'' a1 a2
          _ = 2 ^ (Nat.log 2 ⌈1 / w⌉₊ + Nat.log 2 k.natAbs + 2) := by ring
      have a4 := Nat.log_lt_of_lt_pow (mul_ne_zero hWpos.ne' hm0) a3
      omega
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · have hW : 1 ≤ w * (⌈1 / w⌉₊ : ℚ) := by
      have := Nat.le_ceil (1 / w)
      rw [div_le_iff₀ hw] at this
      linarith
    have hkabs : ((k.natAbs : ℕ) : ℚ) = |(k : ℚ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have a1 := ninth_pow_aux (⌈1 / w⌉₊ * 1) hw.le (zero_le_one (α := ℚ))
      (by push_cast; linarith)
    have a2 := ninth_pow_aux (⌈1 / w⌉₊ * k.natAbs) hw.le (abs_nonneg (k : ℚ))
      (by push_cast; rw [hkabs]; nlinarith [abs_nonneg (k : ℚ)])
    unfold logTerms at h3 ⊢
    linarith
  · unfold logTerms
    omega
  · have hm : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hmL : ((k.natAbs : ℕ) : ℝ) ≤ 2 * |Real.log x| + 1 := by
      rw [hm]
      rcases le_or_gt |(k : ℝ)| 1 with h | h
      · linarith [abs_nonneg (Real.log x)]
      · nlinarith [mul_le_mul_of_nonneg_left hlog2 (sub_nonneg.2 h.le)]
    have hnat : logOps k (logTerms w 1) (logTerms w k.natAbs)
        ≤ 6 * k.natAbs + 8 * Nat.log 2 ⌈1 / w⌉₊ + 28 := by
      have := Nat.log_le_self 2 k.natAbs
      unfold logOps logTerms
      rw [mul_one]
      omega
    have hcast : (logOps k (logTerms w 1) (logTerms w k.natAbs) : ℝ)
        ≤ 6 * ((k.natAbs : ℕ) : ℝ) + 8 * (Nat.log 2 ⌈1 / w⌉₊ : ℝ) + 28 := by
      exact_mod_cast hnat
    linarith [abs_nonneg (Real.log x)]

/-- **Lemma `lem:df-log-enclosure`, unit absolute width.**  For unit width the routine
uses one term of the series of `log u` and `⌊log₂ |k|⌋ + 1` terms of the series of
`log 2`, and executes at most `34 (1 + |log x|)` scalar operations: the stated
`O(1 + |log x|)` with an explicit constant. -/
theorem log_enclosure_ops_unit {x : ℚ} (hx : 0 < x) :
    ∃ (k : ℤ) (u : ℚ), 1 ≤ u ∧ u < 2 ∧ x = 2 ^ k * u ∧
      (logLo k u 1 (Nat.log 2 k.natAbs + 1) : ℝ) ≤ Real.log x ∧
      Real.log x ≤ logHi k u 1 (Nat.log 2 k.natAbs + 1) ∧
      logHi k u 1 (Nat.log 2 k.natAbs + 1) - logLo k u 1 (Nat.log 2 k.natAbs + 1) ≤ 1 ∧
      (logOps k 1 (Nat.log 2 k.natAbs + 1) : ℝ) ≤ 34 * (1 + |Real.log x|) := by
  obtain ⟨k, u, hu1, hu2, hxu, h1, h2, h3, -, h5⟩ := log_enclosure_ops hx (w := 1) one_pos
  have e1 : logTerms 1 1 = 1 := by simp [logTerms]
  have e2 : logTerms 1 k.natAbs = Nat.log 2 k.natAbs + 1 := by simp [logTerms]
  have e3 : (Nat.log 2 ⌈(1 : ℚ) / 1⌉₊ : ℝ) = 0 := by simp
  rw [e1, e2] at h1 h2 h3 h5
  rw [e3] at h5
  exact ⟨k, u, hu1, hu2, hxu, h1, h2, h3, by linarith⟩

end LogOps

/-! ## `thm:c9-completion` for the manuscript's planner -/

section Planner

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block counts sum to the block length. -/
lemma sum_cnt (I : ℕ → ι) (N : ℕ) : ∑ i, cnt I N i = N := by
  unfold cnt
  rw [← Finset.card_eq_sum_card_fiberwise (f := I) (s := range N) (t := univ)
    (fun _ _ => mem_univ _)]
  simp

open Classical in
/-- The portfolio score `eq:c9-score` of a candidate `(a, p, w)` at pilot `c`:
`max_{z ∉ S_a} m_z^{-2} ∑_i g_{z,i}² / w_i`, `m_z = ε - g_z^⊤ c` (zero when there is no
outsider). -/
noncomputable def pscore {A : Type*} (supp : A → Finset ι) (ε : ℝ) (c : ι → ℝ) (a : A)
    (p : ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  if h : (supp a)ᶜ.Nonempty then
    Rscore (supp a)ᶜ h (fun z => NewDF.contrast (p z) z) w
      (fun z => ε - ∑ i, NewDF.contrast (p z) z i * c i)
  else 0

lemma cscore_le_pscore {A : Type*} (supp : A → Finset ι) (ε : ℝ) (c : ι → ℝ) (a : A)
    (p : ι → ι → ℝ) (w : ι → ℝ) {z : ι} (hz : z ∉ supp a) :
    cscore (NewDF.contrast (p z) z) w (ε - ∑ i, NewDF.contrast (p z) z i * c i)
      ≤ pscore supp ε c a p w := by
  unfold pscore
  rw [dite_eq_left ⟨z, mem_compl.2 hz⟩]
  exact le_sup' (fun z => cscore (NewDF.contrast (p z) z) w (ε - ∑ i, NewDF.contrast (p z) z i * c i))
    (mem_compl.2 hz)

/-- `eq:c9-score-cap` for the fallback candidate with the uniform allocation, as a bound
on its portfolio score (from `NewDF.c9_score_cap`). -/
lemma pscore_fallback_le [Nonempty ι] {A : Type*} (supp : A → Finset ι) {ε : ℝ} (hε : 0 < ε)
    {c : ι → ℝ} {a : A} {ystar : ι} (hy : ystar ∈ supp a) (hmax : ∀ i, c i ≤ c ystar) :
    pscore supp ε c a (fun _ i => if i = ystar then 1 else 0)
        (fun _ => 1 / (Fintype.card ι : ℝ))
      ≤ 2 * (Fintype.card ι : ℝ) / ε ^ 2 := by
  unfold pscore
  split_ifs with h
  · unfold Rscore
    exact sup'_le _ _ fun z hz => (c9_score_cap hy (mem_compl.1 hz) hmax hε).2.2
  · positivity

/-- **The specified policy of `thm:c9-completion`.**  At epoch `j`, `n_j = 2^j`:

1. the pilot block `(Pf j, Yp j, Ip j, Np j)` takes exactly `⌈n_j/K⌉` observations per
   terminal; `c_j` is the vector of pilot means;
2. the frozen candidate `(act j, p j, w j)` is measurable with respect to the history
   before the validation block, passes the deterministic checks (mixtures on the
   retained set, pilot-margin gate `m_z ≥ ε/2`, `w` a sub-probability vector positive on
   the used coordinates), and has the smallest score `pscore` among a candidate menu
   `menu j ω` that contains the fallback (a global maximiser `y_*` of `c_j`, an action
   retaining it, `p_z = e_{y_*}`) with the uniform allocation;
3. the validation block `(ℱ j, Y j, I j, N j)` takes exactly the ceiling counts
   `N_{j,i} = ⌈n_j w_{j,i}⌉` (zero when `w_{j,i} = 0`), and the test `Accept` is applied
   once at threshold `T_j ∈ [log (1/α_j), log (1/α_j) + 1]`, `α_j = δ/((j+1)(j+2))`;
   `reach (j+1) ⊆ reach j ∩ {epoch j fails}`. -/
structure PlannerPolicy (μ : Measure Ω) {A : Type*} (supp : A → Finset ι) (θ : ι → ℝ)
    (ε δ : ℝ) (Pf : ℕ → Filtration ℕ m0) (Yp : ℕ → ℕ → Ω → ℝ) (Ip : ℕ → Ω → ℕ → ι)
    (Np : ℕ → Ω → ℕ) (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ) (act : ℕ → Ω → A) (p : ℕ → Ω → ι → ι → ℝ) (w : ℕ → Ω → ι → ℝ)
    (menu : ℕ → Ω → Set (A × (ι → ι → ℝ) × (ι → ℝ))) (reach : ℕ → Set Ω) (T : ℕ → ℝ) :
    Prop where
  pilot : ∀ j, Contract μ (Pf j) (Yp j) θ (Ip j) (Np j)
  pilot_counts : ∀ j ω i,
    cnt (Ip j ω) (Np j ω) i = ⌈(2 : ℝ) ^ j / (Fintype.card ι : ℝ)⌉₊
  valid : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j)
  pilot_meas : ∀ j i,
    Measurable[ℱ j 0] fun ω => ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i
  act_meas : ∀ j a, MeasurableSet[ℱ j 0] {ω | act j ω = a}
  p_meas : ∀ j z y, Measurable[ℱ j 0] fun ω => p j ω z y
  mix : ∀ j ω z, z ∉ supp (act j ω) → IsMix (supp (act j ω)) (p j ω z)
  gate : ∀ j ω z, z ∉ supp (act j ω) → ε / 2 ≤ ε - ∑ i, NewDF.contrast (p j ω z) z i
    * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i
  w_nonneg : ∀ j ω i, 0 ≤ w j ω i
  w_sum : ∀ j ω, ∑ i, w j ω i ≤ 1
  w_pos : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, NewDF.contrast (p j ω z) z i ≠ 0 → 0 < w j ω i
  valid_counts : ∀ j ω i, cnt (I j ω) (N j ω) i = ⌈(2 : ℝ) ^ j * w j ω i⌉₊
  fallback : ∀ j ω, ∃ (a : A) (ystar : ι), ystar ∈ supp a ∧
    (∀ i, ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i
      ≤ ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) ystar) ∧
    (a, (fun _ i => if i = ystar then (1 : ℝ) else 0),
      (fun _ => 1 / (Fintype.card ι : ℝ))) ∈ menu j ω
  minimal : ∀ j ω, ∀ q ∈ menu j ω,
    pscore supp ε (ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω)) (act j ω) (p j ω) (w j ω)
      ≤ pscore supp ε (ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω)) q.1 q.2.1 q.2.2
  reach_pilot : ∀ j, MeasurableSet[Pf j 0] (reach j)
  reach_valid : ∀ j, MeasurableSet[ℱ j 0] (reach j)
  T_lower : ∀ j : ℕ, Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ) ≤ T j
  T_upper : ∀ j : ℕ, T j ≤ Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ) + 1
  fail : ∀ j, reach (j + 1) ⊆ reach j ∩
    {ω | ¬ Accept supp ε (T j) (act j ω) (p j ω) (I j ω) (N j ω) (fun t => Y j t ω)}

variable {A : Type*} {supp : A → Finset ι} {θ : ι → ℝ} {ε δ : ℝ}
  {Pf : ℕ → Filtration ℕ m0} {Yp : ℕ → ℕ → Ω → ℝ} {Ip : ℕ → Ω → ℕ → ι} {Np : ℕ → Ω → ℕ}
  {ℱ : ℕ → Filtration ℕ m0} {Y : ℕ → ℕ → Ω → ℝ} {I : ℕ → Ω → ℕ → ι} {N : ℕ → Ω → ℕ}
  {act : ℕ → Ω → A} {p : ℕ → Ω → ι → ι → ℝ} {w : ℕ → Ω → ι → ℝ}
  {menu : ℕ → Ω → Set (A × (ι → ι → ℝ) × (ι → ℝ))} {reach : ℕ → Set Ω} {T : ℕ → ℝ}

/-- **Policy hypothesis (i) of `c9_completion`, discharged: the score cap.**  The frozen
candidate, having the smallest score among a menu containing the fallback with the
uniform allocation, satisfies `eq:c9-score-cap`: every outsider's contrast score is at
most `2K/ε²`. -/
theorem PlannerPolicy.score_cap [Nonempty ι]
    (h : PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T) (hε : 0 < ε)
    (j : ℕ) (ω : Ω) (z : ι) (hz : z ∉ supp (act j ω)) :
    cscore (NewDF.contrast (p j ω z) z) (w j ω)
      (ε - ∑ i, NewDF.contrast (p j ω z) z i * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
        ≤ 2 * (Fintype.card ι : ℝ) / ε ^ 2 := by
  obtain ⟨a, ystar, hy, hmax, hmem⟩ := h.fallback j ω
  exact (cscore_le_pscore supp ε _ (act j ω) (p j ω) (w j ω) hz).trans
    ((h.minimal j ω _ hmem).trans (pscore_fallback_le supp hε hy hmax))

/-- **Policy hypothesis (ii) of `c9_completion`, discharged: the epoch cost.**  With
`⌈n_j/K⌉` pilot observations per terminal and validation counts `⌈n_j w_{j,i}⌉`, one
epoch costs at most `2·2^j + 2K` observations (`NewDF.ceil_alloc_cost` for the validation
block). -/
theorem PlannerPolicy.epoch_cost [Nonempty ι]
    (h : PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T)
    (j : ℕ) (ω : Ω) :
    ((Np j ω : ℝ) + (N j ω : ℝ)) ≤ 2 * 2 ^ j + 2 * (Fintype.card ι : ℝ) := by
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : (Np j ω : ℝ) ≤ 2 ^ j + Fintype.card ι := by
    have e : (Np j ω : ℝ) = ∑ i, (cnt (Ip j ω) (Np j ω) i : ℝ) := by
      rw [← Nat.cast_sum, sum_cnt]
    rw [e]
    simp only [h.pilot_counts j ω, sum_const, card_univ, nsmul_eq_mul]
    have h2 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ j / (Fintype.card ι : ℝ) by
      positivity)).le
    have h3 := mul_le_mul_of_nonneg_left h2 hK.le
    have h4 : (Fintype.card ι : ℝ) * ((2 : ℝ) ^ j / (Fintype.card ι : ℝ) + 1)
        = 2 ^ j + Fintype.card ι := by
      field_simp
    linarith
  have h2 : (N j ω : ℝ) ≤ 2 ^ j + Fintype.card ι := by
    have e : (N j ω : ℝ) = ∑ i, (cnt (I j ω) (N j ω) i : ℝ) := by
      rw [← Nat.cast_sum, sum_cnt]
    rw [e]
    simp only [h.valid_counts j ω]
    have := ceil_alloc_cost (univ : Finset ι) (w := w j ω) (n := 2 ^ j) (by positivity)
      (fun i _ => h.w_nonneg j ω i) (h.w_sum j ω)
    rwa [card_univ] at this
  linarith

/-- **Theorem `thm:c9-completion` for the specified policy.**  This is
`NewDFb.c9_completion` with its two policy hypotheses derived rather than assumed: the
score cap of the frozen candidate (`PlannerPolicy.score_cap`: minimum score over a menu
containing the fallback, via `c9_score_cap`) and the epoch cost `≤ 2·2^j + 2K`
(`PlannerPolicy.epoch_cost`: ceiling counts, via `ceil_alloc_cost`); the pilot lower
counts `≥ n_j/K` and the validation lower counts `≥ n_j w` also follow from the ceilings.
With `D = 32K/ε²`, `γ = 1/(2D) = ε²/(64K)`, any `j_0 ≥ 1` satisfying `eq:c9-j0` (it exists
by `c9_j0_exists`), `t_0 = 2^{j_0}`, `e_0 = e^{-γ t_0/2}`, and a deterministic initial
cost `N_init` (conditioning on the initial history): safety, almost-sure return,
`eq:c9-epochs`, `eq:c9-total-cost` and `eq:c9-cost-tail`. -/
theorem c9_completion_planner [IsProbabilityMeasure μ] [Nonempty ι] [Countable A]
    (h : PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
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
        ≤ ENNReal.ofReal (Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j))) :=
  c9_completion (μ := μ) supp hθ hε hδ0 hδ1 Pf Yp Ip Np h.pilot
    (fun j ω i => by rw [h.pilot_counts j ω i]; exact Nat.le_ceil _)
    ℱ Y I N h.valid h.pilot_meas act h.act_meas p h.p_meas h.mix w h.gate
    (fun j ω z hz i hi => ⟨h.w_pos j ω z hz i hi, by
      rw [h.valid_counts j ω i]; exact Nat.le_ceil _⟩)
    (fun j ω z hz => h.score_cap hε j ω z hz)
    reach h.reach_pilot h.reach_valid T h.T_lower h.T_upper h.fail
    (fun j ω => h.epoch_cost j ω) hNinit hj0 hj0'

/-- **`thm:c9-completion`, the clause on a random initial cost.**  If the initial history
has a random cost `N_init` (an extended-nonnegative measurable function), the
unconditional expected total cost is at most `E N_init` plus the same explicit constant:
`N_init` is replaced by `E N_init` in `eq:c9-total-cost`.  The bound is finite exactly
when `E N_init` is (second clause). -/
theorem c9_completion_random_init [IsProbabilityMeasure μ] [Nonempty ι] [Countable A]
    (h : PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {j0 : ℕ} (hj0 : 1 ≤ j0)
    (hj0' : 32 * (Fintype.card ι : ℝ) / ε ^ 2 *
        max (Real.log (2 / δ) + 1 + 2 * j0 * Real.log 2)
          (2 * Real.log (3 * (Fintype.card ι : ℝ))) ≤ 2 ^ j0)
    (Ninit : Ω → ℝ≥0∞) (hN : AEMeasurable Ninit μ) :
    (∫⁻ ω, (Ninit ω + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω) ∂μ
      ≤ ∫⁻ ω, Ninit ω ∂μ
        + ENNReal.ofReal (4 * 2 ^ j0 + 2 * (Fintype.card ι : ℝ) * (j0 + 1)
          + (8 / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)))
              + 4 * (Fintype.card ι : ℝ) / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0))
            * Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0 / 2)))) ∧
    (∫⁻ ω, Ninit ω ∂μ < ∞ →
      ∫⁻ ω, (Ninit ω + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω) ∂μ < ∞) := by
  have h4 := (c9_completion_planner h hθ hε hδ0 hδ1 (le_refl (0 : ℝ)) hj0 hj0').2.2.2.1
  simp only [ENNReal.ofReal_zero, zero_add] at h4
  have hmain : ∫⁻ ω, (Ninit ω + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω) ∂μ
      ≤ ∫⁻ ω, Ninit ω ∂μ
        + ENNReal.ofReal (4 * 2 ^ j0 + 2 * (Fintype.card ι : ℝ) * (j0 + 1)
          + (8 / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)))
              + 4 * (Fintype.card ι : ℝ) / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0))
            * Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0 / 2))) := by
    rw [lintegral_add_left' hN]
    exact add_le_add le_rfl h4
  exact ⟨hmain, fun hfin => lt_of_le_of_lt hmain (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.ofReal_lt_top⟩)⟩

/-- **`thm:c9-completion`, last sentence.**  Almost-sure (here: everywhere) finiteness of
the initial cost does not imply a finite expectation: on `ℕ` with `P{n} = 2^{-(n+1)}`,
the cost `N_init(n) = 2^{n+1}` is finite at every point and has infinite mean. -/
theorem as_finite_infinite_mean :
    ∃ (ν : Measure ℕ) (_ : IsProbabilityMeasure ν) (Ninit : ℕ → ℝ≥0∞),
      Measurable Ninit ∧ (∀ n, Ninit n < ∞) ∧ ∫⁻ n, Ninit n ∂ν = ∞ := by
  have hsum : ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine ⟨Measure.sum fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac n, ⟨?_⟩,
    fun n => (2 : ℝ≥0∞) ^ (n + 1), Measurable.of_discrete, fun n => ?_, ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa using hsum
  · exact (ENNReal.pow_ne_top ENNReal.ofNat_ne_top).lt_top
  · rw [lintegral_sum_measure]
    have e : ∀ n : ℕ, ∫⁻ a, (2 : ℝ≥0∞) ^ (a + 1)
        ∂(((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac n) = 1 := by
      intro n
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← mul_pow,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    simp_rw [e]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end Planner

/-! ## `thm:df-lcv-se-safety` with the three concrete tests of `thm:df-lcv-bounds` -/

section SE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The three test families of `thm:df-lcv-bounds`. -/
inductive TestKind
  | hoeffding
  | empBernstein
  | linearKL
  deriving DecidableEq

instance : Fintype TestKind :=
  ⟨{TestKind.hoeffding, TestKind.empBernstein, TestKind.linearKL}, fun k => by
    cases k <;> simp⟩

/-- (a) Weighted Hoeffding rejection: `U^{Hoef}(α) = \hat d + √((v/2) log (1/α)) ≤ ε`. -/
def hoefRej (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) (α ε : ℝ) : Prop :=
  muhat g I N y + Real.sqrt (vproxy g (cnt I N) / 2 * Real.log (1 / α)) ≤ ε

/-- (b) Asymmetric predictable empirical-Bernstein rejection:
`U^{EB}(α) = \hat d + min_k (log (1/(π_k α)) + V(η_k)) / η_k ≤ ε` (`eq:df-lcv-eb`). -/
def ebRej {κ : Type*} [Fintype κ] [Nonempty κ] (g : ι → ℝ) (I : ℕ → ι) (N : ℕ)
    (y mh : ℕ → ℝ) (π η : κ → ℝ) (α ε : ℝ) : Prop :=
  muhat g I N y + univ.inf' univ_nonempty (fun k =>
    (Real.log (1 / (π k * α)) + ebVarSum (wgt g I N) mh y N (η k)) / η k) ≤ ε

/-- (c) Linear-tilt / dual-KL rejection:
`E^{KL} = ∑_k π_k exp (-η_k \hat d - \overline Ψ(η_k)) ≥ 1/α`. -/
def klRej {κ : Type*} [Fintype κ] (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ)
    (π η Ψbar : κ → ℝ) (α : ℝ) : Prop :=
  1 / α ≤ ∑ k, π k * Real.exp (-η k * muhat g I N y - Ψbar k)

/-- The rejection rule of the selected test. -/
def testRej {κE κK : Type*} [Fintype κE] [Nonempty κE] [Fintype κK] (kind : TestKind)
    (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) (α ε : ℝ) (mh : ℕ → ℝ)
    (πE ηE : κE → ℝ) (πK ηK ΨK : κK → ℝ) : Prop :=
  match kind with
  | .hoeffding => hoefRej g I N y α ε
  | .empBernstein => ebRej g I N y mh πE ηE α ε
  | .linearKL => klRej g I N y πK ηK ΨK α

/-- The DF-LCV-SE rejection event of outsider `z` at epoch `j`: the predictably selected
test `sel j z`, applied to the contrast `g_{j,z} = e_z - p_{j,z}` and the fresh block
`(I j, N j, Y j)` at level `α_j`. -/
def seRej {κE κK : Type*} [Fintype κE] [Nonempty κE] [Fintype κK]
    (sel : ℕ → ι → Ω → TestKind) (p : ℕ → Ω → ι → ι → ℝ) (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (α : ℕ → ℝ) (ε : ℝ) (muh : ℕ → ι → ℕ → Ω → ℝ)
    (πE ηE : ℕ → ι → κE → Ω → ℝ) (πK ηK ΨK : ℕ → ι → κK → Ω → ℝ)
    (j : ℕ) (z : ι) (ω : Ω) : Prop :=
  testRej (sel j z ω) (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) (fun t => Y j t ω) (α j) ε
    (fun t => muh j z t ω) (fun k => πE j z k ω) (fun k => ηE j z k ω)
    (fun k => πK j z k ω) (fun k => ηK j z k ω) (fun k => ΨK j z k ω)

omit [Fintype ι] [DecidableEq ι] in
/-- Restriction of a history-measurable vector to a history event (zero elsewhere). -/
lemma exists_patch {κ : Type*} {m : MeasurableSpace Ω} {S : Set Ω} (hS : MeasurableSet[m] S)
    {g : Ω → κ → ℝ} (hg : ∀ i, Measurable[m] fun ω => g ω i) :
    ∃ g' : Ω → κ → ℝ, (∀ i, Measurable[m] fun ω => g' ω i) ∧ (∀ ω ∈ S, g' ω = g ω) ∧
      ∀ ω, ω ∉ S → g' ω = fun _ => 0 := by
  classical
  refine ⟨fun ω i => if ω ∈ S then g ω i else 0,
    fun i => Measurable.ite hS (hg i) measurable_const, fun ω hω => ?_, fun ω hω => ?_⟩
  · funext i; exact ite_eq_left hω
  · funext i; exact ite_eq_right hω

variable {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {θ : ι → ℝ} {I : Ω → ℕ → ι} {N : Ω → ℕ}

/-- `thm:df-lcv-bounds` (a) on a history event `S`: the hypotheses on the counts are only
needed on `S` (`NewDF.df_lcv_hoeffding` applied to the contrast restricted to `S`); levels
`α ≥ 1` are trivial. -/
lemma hoef_level_on [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i) {S : Set Ω} (hS : MeasurableSet[ℱ 0] S)
    (hpos : ∀ ω ∈ S, ∀ i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i)
    (hv : ∀ ω ∈ S, 0 < vproxy (g ω) (cnt (I ω) (N ω))) {α ε : ℝ} (hα0 : 0 < α)
    {B : Set Ω} (hB : MeasurableSet[ℱ 0] B) :
    μ (B ∩ {ω | ω ∈ S ∧ ε ≤ ∑ i, g ω i * θ i ∧
        hoefRej (g ω) (I ω) (N ω) (fun t => Y t ω) α ε}) ≤ ENNReal.ofReal α * μ B := by
  by_cases hα1 : α < 1
  · obtain ⟨g', hg'm, e1, e0⟩ := exists_patch hS hg
    have hpos' : ∀ ω i, g' ω i ≠ 0 → 0 < cnt (I ω) (N ω) i := by
      intro ω i h
      by_cases hω : ω ∈ S
      · rw [e1 ω hω] at h; exact hpos ω hω i h
      · rw [e0 ω hω] at h; exact absurd rfl h
    have hlev := df_lcv_hoeffding hC hθ hg'm hpos' (ε := ε) hα0 hα1 (hB.inter hS)
      (fun ω hω => by rw [e1 ω hω.2]; exact hv ω hω.2)
    refine (measure_mono ?_).trans
      (hlev.trans (mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)))
    rintro ω ⟨hωB, hωS, hnull, hrej⟩
    refine ⟨⟨hωB, hωS⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, e1 ω hωS]
    exact ⟨hnull, hrej⟩
  · calc μ (B ∩ {ω | ω ∈ S ∧ ε ≤ ∑ i, g ω i * θ i ∧
          hoefRej (g ω) (I ω) (N ω) (fun t => Y t ω) α ε})
        ≤ μ B := measure_mono Set.inter_subset_left
      _ = 1 * μ B := (one_mul _).symm
      _ ≤ ENNReal.ofReal α * μ B := by
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (not_lt.mp hα1)

/-- `thm:df-lcv-bounds` (b) on a history event `S`: positive counts, `b_t > 0` and
`η_k |w_t| b_t < 1` are only needed on `S` (`NewDF.df_lcv_emp_bernstein`). -/
lemma eb_level_on [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i) {S : Set Ω} (hS : MeasurableSet[ℱ 0] S)
    (hpos : ∀ ω ∈ S, ∀ i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i)
    {muh : ℕ → Ω → ℝ} (hmuhm : ∀ t, Measurable[ℱ t] (muh t))
    (hmuh : ∀ t ω, muh t ω ∈ Set.Icc (0 : ℝ) 1)
    {κ : Type*} [Fintype κ] [Nonempty κ] {π η : κ → Ω → ℝ}
    (hπm : ∀ k, Measurable[ℱ 0] (π k)) (hηm : ∀ k, Measurable[ℱ 0] (η k))
    (hπ0 : ∀ k ω, 0 < π k ω) (hπ1 : ∀ ω, ∑ k, π k ω ≤ 1) (hη0 : ∀ k ω, 0 < η k ω)
    (hb : ∀ ω ∈ S, ∀ t, t < N ω → wgt (g ω) (I ω) (N ω) t ≠ 0 →
      0 < ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω))
    (hlam : ∀ ω ∈ S, ∀ k t, t < N ω → wgt (g ω) (I ω) (N ω) t ≠ 0 →
      η k ω * |wgt (g ω) (I ω) (N ω) t| * ebEnv (wgt (g ω) (I ω) (N ω) t) (muh t ω) < 1)
    {α ε : ℝ} (hα : 0 < α) {B : Set Ω} (hB : MeasurableSet[ℱ 0] B) :
    μ (B ∩ {ω | ω ∈ S ∧ ε ≤ ∑ i, g ω i * θ i ∧
        ebRej (g ω) (I ω) (N ω) (fun t => Y t ω) (fun t => muh t ω) (fun k => π k ω)
          (fun k => η k ω) α ε}) ≤ ENNReal.ofReal α * μ B := by
  obtain ⟨g', hg'm, e1, e0⟩ := exists_patch hS hg
  have hpos' : ∀ ω i, g' ω i ≠ 0 → 0 < cnt (I ω) (N ω) i := by
    intro ω i h
    by_cases hω : ω ∈ S
    · rw [e1 ω hω] at h; exact hpos ω hω i h
    · rw [e0 ω hω] at h; exact absurd rfl h
  have hw0 : ∀ ω, ω ∉ S → ∀ t, wgt (g' ω) (I ω) (N ω) t = 0 := fun ω hω t => by
    rw [e0 ω hω]; simp [wgt]
  have hlev := df_lcv_emp_bernstein hC hg'm hpos' hmuhm hmuh hπm hηm hπ0 hπ1 hη0
    (fun t ω ht hw => by
      by_cases hω : ω ∈ S
      · rw [e1 ω hω] at hw ⊢; exact hb ω hω t ht hw
      · exact absurd (hw0 ω hω t) hw)
    (fun k t ω ht hw => by
      by_cases hω : ω ∈ S
      · rw [e1 ω hω] at hw ⊢; exact hlam ω hω k t ht hw
      · exact absurd (hw0 ω hω t) hw) (ε := ε) hα (hB.inter hS)
  refine (measure_mono ?_).trans
    (hlev.trans (mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)))
  rintro ω ⟨hωB, hωS, hnull, hrej⟩
  refine ⟨⟨hωB, hωS⟩, ?_⟩
  simp only [Set.mem_ofPred_eq, e1 ω hωS]
  exact ⟨hnull, hrej⟩

/-- `thm:df-lcv-bounds` (c) on a history event `S`: positive counts and the enclosure
property `\overline Ψ ≥ Ψ_z` are only needed on `S` (`NewDF.df_lcv_linear_kl`). -/
lemma kl_level_on [IsFiniteMeasure μ] (hC : Contract μ ℱ Y θ I N)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {g : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[ℱ 0] fun ω => g ω i) {S : Set Ω} (hS : MeasurableSet[ℱ 0] S)
    (hpos : ∀ ω ∈ S, ∀ i, g ω i ≠ 0 → 0 < cnt (I ω) (N ω) i)
    {κ : Type*} [Fintype κ] {π η Ψbar : κ → Ω → ℝ}
    (hπm : ∀ k, Measurable[ℱ 0] (π k)) (hηm : ∀ k, Measurable[ℱ 0] (η k))
    (hπ0 : ∀ k ω, 0 ≤ π k ω) (hπ1 : ∀ ω, ∑ k, π k ω ≤ 1) {ε : ℝ}
    (hΨ : ∀ ω ∈ S, ∀ k (ν : ι → ℝ), (∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) →
      ε ≤ ∑ x, g ω x * ν x → klObj (g ω) (cnt (I ω) (N ω)) (η k ω) ν ≤ Ψbar k ω)
    {α : ℝ} (hα : 0 < α) {B : Set Ω} (hB : MeasurableSet[ℱ 0] B) :
    μ (B ∩ {ω | ω ∈ S ∧ ε ≤ ∑ i, g ω i * θ i ∧
        klRej (g ω) (I ω) (N ω) (fun t => Y t ω) (fun k => π k ω) (fun k => η k ω)
          (fun k => Ψbar k ω) α}) ≤ ENNReal.ofReal α * μ B := by
  classical
  obtain ⟨g', hg'm, e1, e0⟩ := exists_patch hS hg
  have hpos' : ∀ ω i, g' ω i ≠ 0 → 0 < cnt (I ω) (N ω) i := by
    intro ω i h
    by_cases hω : ω ∈ S
    · rw [e1 ω hω] at h; exact hpos ω hω i h
    · rw [e0 ω hω] at h; exact absurd rfl h
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ' : κ → Ω → ℝ, Ψ' = fun k ω => if ω ∈ S then Ψbar k ω else 0 :=
    ⟨_, rfl⟩
  have p1 : ∀ ω ∈ S, ∀ k, Ψ' k ω = Ψbar k ω := fun ω hω k => by rw [hΨ']; exact ite_eq_left hω
  have p0 : ∀ ω, ω ∉ S → ∀ k, Ψ' k ω = 0 := fun ω hω k => by rw [hΨ']; exact ite_eq_right hω
  have hΨ2 : ∀ k ω (ν : ι → ℝ), (∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) → ε ≤ ∑ x, g' ω x * ν x →
      klObj (g' ω) (cnt (I ω) (N ω)) (η k ω) ν ≤ Ψ' k ω := by
    intro k ω ν hν hnull
    by_cases hω : ω ∈ S
    · rw [e1 ω hω] at hnull ⊢
      rw [p1 ω hω k]
      exact hΨ ω hω k ν hν hnull
    · rw [e0 ω hω, p0 ω hω k]
      simp [klObj]
  have hlev := (df_lcv_linear_kl hC hθ hg'm hpos' hπm hηm hπ0 hπ1 hΨ2 (hB.inter hS)).2 α hα
  refine (measure_mono ?_).trans
    (hlev.trans (mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)))
  rintro ω ⟨hωB, hωS, hnull, hrej⟩
  refine ⟨⟨hωB, hωS⟩, ?_⟩
  simp only [Set.mem_ofPred_eq, e1 ω hωS, p1 ω hωS]
  exact ⟨hnull, hrej⟩

open Classical in
/-- **Theorem `thm:df-lcv-se-safety` (and the main-text `thm:main-df-lcv`) with the
concrete tests of `thm:df-lcv-bounds`.**

Epoch `j` has planning history `\widetilde{\mathcal F}_j = ℱ j 0` and a fresh validation
block `(ℱ j, Y j, I j, N j)` satisfying the observation contract (bounded observations in
`[0,1]` with fixed conditional means `θ ∈ [0,1]^M`).  Chosen before the block (measurable
in `ℱ j 0`): the candidate `act j`, the survivors `surv j = F_{j-1}`, the mixtures
`p_{j,z} ∈ Δ(S(a_j))` and counts positive on `supp g_{j,z}` for every survivor `z`, and a
per-outsider test `sel j z ∈ {hoeffding, emp_bernstein, linear_kl}` with its parameters:

* (b) a predictable estimator `\hat μ ∈ [0,1]` and a mixture `(π_k, η_k)`, `π_k > 0`,
  `∑ π ≤ 1`, `η_k > 0`; on the survivors for which (b) is selected, `b_t > 0` and
  `η_k |w_t| b_t < 1` on the used observations (the audit records that the text needs
  `b_t > 0`);
* (c) a mixture `(π_k, η_k)`, `π_k ≥ 0`, `∑ π ≤ 1`, and enclosures `\overline Ψ(η_k)` of
  the null supremum on the survivors for which (c) is selected (for instance
  `dualPsi … τ`, by `linear_kl_dual_closed_form`).

(i) `surv 0 = S(a_0)^c`; the candidate is retained and
`F_j = {z ∈ F_{j-1} : T_{j,z} does not reject}`, or switched and the survivors reset;
(iii) `a_J` is certified iff `F_J = ∅`.  Mixture parameters are total functions; their
values off the survivor event play no role in the procedure.

Conclusion: `P(ever certify an ε-incorrect action) ≤ ∑_j α_j ≤ δ`, with no division by
the number of outsiders and no penalty for the predictable test selection.

The test-level hypothesis `hvalid` of `NewDF.df_lcv_se_safety` is derived here from
`NewDF.df_lcv_hoeffding`, `NewDF.df_lcv_emp_bernstein`, `NewDF.df_lcv_linear_kl`
(restricted to the survivor-and-selection event) and `NewDF.valid_select`. -/
theorem df_lcv_se_safety_concrete [IsProbabilityMeasure μ] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι) (N : ℕ → Ω → ℕ)
    (hC : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[ℱ j 0] {ω | act j ω = a})
    (surv : ℕ → Ω → Finset ι) (hsurv : ∀ j z, MeasurableSet[ℱ j 0] {ω | z ∈ surv j ω})
    (p : ℕ → Ω → ι → ι → ℝ) (hp : ∀ j z y, Measurable[ℱ j 0] fun ω => p j ω z y)
    (hmix : ∀ j ω z, z ∈ surv j ω → IsMix (supp (act j ω)) (p j ω z))
    (hpos : ∀ j ω z, z ∈ surv j ω → ∀ i, NewDF.contrast (p j ω z) z i ≠ 0 →
      0 < cnt (I j ω) (N j ω) i)
    (sel : ℕ → ι → Ω → TestKind) (hsel : ∀ j z k, MeasurableSet[ℱ j 0] {ω | sel j z ω = k})
    (α : ℕ → ℝ) (hα : ∀ j, 0 < α j)
    -- parameters of test (b)
    (muh : ℕ → ι → ℕ → Ω → ℝ) (hmuhm : ∀ j z t, Measurable[ℱ j t] (muh j z t))
    (hmuh : ∀ j z t ω, muh j z t ω ∈ Set.Icc (0 : ℝ) 1)
    {κE : Type*} [Fintype κE] [Nonempty κE] (πE ηE : ℕ → ι → κE → Ω → ℝ)
    (hπEm : ∀ j z k, Measurable[ℱ j 0] (πE j z k))
    (hηEm : ∀ j z k, Measurable[ℱ j 0] (ηE j z k))
    (hπE0 : ∀ j z k ω, 0 < πE j z k ω) (hπE1 : ∀ j z ω, ∑ k, πE j z k ω ≤ 1)
    (hηE0 : ∀ j z k ω, 0 < ηE j z k ω)
    (hb : ∀ j ω z, z ∈ surv j ω → sel j z ω = TestKind.empBernstein → ∀ t, t < N j ω →
      wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t ≠ 0 →
      0 < ebEnv (wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t) (muh j z t ω))
    (hlam : ∀ j ω z, z ∈ surv j ω → sel j z ω = TestKind.empBernstein → ∀ k t, t < N j ω →
      wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t ≠ 0 →
      ηE j z k ω * |wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t|
        * ebEnv (wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t) (muh j z t ω) < 1)
    -- parameters of test (c)
    {κK : Type*} [Fintype κK] (πK ηK ΨK : ℕ → ι → κK → Ω → ℝ)
    (hπKm : ∀ j z k, Measurable[ℱ j 0] (πK j z k))
    (hηKm : ∀ j z k, Measurable[ℱ j 0] (ηK j z k))
    (hπK0 : ∀ j z k ω, 0 ≤ πK j z k ω) (hπK1 : ∀ j z ω, ∑ k, πK j z k ω ≤ 1)
    (hΨ : ∀ j ω z, z ∈ surv j ω → sel j z ω = TestKind.linearKL → ∀ k (ν : ι → ℝ),
      (∀ x, ν x ∈ Set.Icc (0 : ℝ) 1) → ε ≤ ∑ x, NewDF.contrast (p j ω z) z x * ν x →
      klObj (NewDF.contrast (p j ω z) z) (cnt (I j ω) (N j ω)) (ηK j z k ω) ν ≤ ΨK j z k ω)
    -- the survivor-elimination recursion
    (h0 : ∀ ω, surv 0 ω = (supp (act 0 ω))ᶜ)
    (hstep : ∀ j ω, surv (j + 1) ω =
      if act (j + 1) ω = act j ω then
        (surv j ω).filter (fun z => ¬ seRej sel p I N Y α ε muh πE ηE πK ηK ΨK j z ω)
      else (supp (act (j + 1) ω))ᶜ)
    {δ : ℝ} (hsum : ∑' j, ENNReal.ofReal (α j) ≤ ENNReal.ofReal δ) :
    μ (⋃ J, {ω | Incorrect θ ε (supp (act J ω)) ∧
        (surv J ω).filter (fun z => ¬ seRej sel p I N Y α ε muh πE ηE πK ηK ΨK J z ω) = ∅})
      ≤ ENNReal.ofReal δ := by
  -- survivors are outsiders of the current candidate
  have hinv : ∀ j ω z, z ∈ surv j ω → z ∉ supp (act j ω) := by
    intro j ω
    induction j with
    | zero =>
      intro z hz
      rw [h0] at hz
      exact mem_compl.mp hz
    | succ j ih =>
      intro z hz
      rw [hstep] at hz
      by_cases hsame : act (j + 1) ω = act j ω
      · rw [ite_eq_left hsame] at hz
        rw [hsame]
        exact ih z (mem_filter.mp hz).1
      · rw [ite_eq_right hsame] at hz
        exact mem_compl.mp hz
  obtain ⟨rej, hrej⟩ : ∃ rej : ℕ → ι → Set Ω, rej = fun j z =>
      {ω | z ∈ surv j ω ∧ seRej sel p I N Y α ε muh πE ηE πK ηK ΨK j z ω} := ⟨_, rfl⟩
  have hmem : ∀ j z ω, ω ∈ rej j z ↔
      (z ∈ surv j ω ∧ seRej sel p I N Y α ε muh πE ηE πK ηK ΨK j z ω) := by
    intro j z ω
    rw [hrej]
    exact Iff.rfl
  have hmain := df_lcv_se_safety (μ := μ) supp hε (fun j => ℱ j 0) (fun j => (ℱ j).le 0)
    act hact surv hsurv rej
    (fun j z => {ω | ∀ y ∈ supp (act j ω), θ y + ε < θ z}) (fun j ω z h => h) α ?_ h0 ?_ hsum
  · refine (measure_mono ?_).trans hmain
    intro ω hω
    obtain ⟨J, hinc, hF⟩ := Set.mem_iUnion.mp hω
    refine Set.mem_iUnion.mpr ⟨J, hinc, ?_⟩
    rw [← hF]
    refine filter_congr fun z hz => ?_
    rw [hmem]
    exact ⟨fun h1 h2 => h1 ⟨hz, h2⟩, fun h1 h2 => h1 h2.2⟩
  · -- the conditional level of the selected test of one outsider
    intro j z B hB
    have hgm : ∀ i, Measurable[ℱ j 0] fun ω => NewDF.contrast (p j ω z) z i :=
      fun i => measurable_const.sub (hp j z i)
    have hSm : ∀ k, MeasurableSet[ℱ j 0] ({ω | z ∈ surv j ω} ∩ {ω | sel j z ω = k}) :=
      fun k => (hsurv j z).inter (hsel j z k)
    have hposS : ∀ (k : TestKind), ∀ ω ∈ {ω | z ∈ surv j ω} ∩ {ω | sel j z ω = k}, ∀ i,
        NewDF.contrast (p j ω z) z i ≠ 0 → 0 < cnt (I j ω) (N j ω) i :=
      fun k ω hω i hi => hpos j ω z hω.1 i hi
    have hk : ∀ (k : TestKind) (B : Set Ω), MeasurableSet[ℱ j 0] B →
        μ (B ∩ ({ω | ∀ y ∈ supp (act j ω), θ y + ε < θ z} ∩
          {ω | z ∈ surv j ω ∧ sel j z ω = k ∧
            testRej k (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) (fun t => Y j t ω) (α j) ε
              (fun t => muh j z t ω) (fun k => πE j z k ω) (fun k => ηE j z k ω)
              (fun k => πK j z k ω) (fun k => ηK j z k ω) (fun k => ΨK j z k ω)}))
          ≤ ENNReal.ofReal (α j) * μ B := by
      intro k B hB
      cases k
      · refine (measure_mono ?_).trans (hoef_level_on (hC j) hθ hgm (hSm TestKind.hoeffding)
          (hposS TestKind.hoeffding) ?_ (hα j) hB (ε := ε))
        · rintro ω ⟨hωB, hnull, hs, hsl, hR⟩
          exact ⟨hωB, ⟨hs, hsl⟩, contrast_dot_ge (hmix j ω z hs) hnull, hR⟩
        · intro ω hω
          have hzz : NewDF.contrast (p j ω z) z z ≠ 0 := by
            rw [contrast_self (hmix j ω z hω.1) (hinv j ω z hω.1)]
            exact one_ne_zero
          exact vproxy_pos hzz (hpos j ω z hω.1 z hzz)
      · refine (measure_mono ?_).trans (eb_level_on (hC j) hgm (hSm TestKind.empBernstein)
          (hposS TestKind.empBernstein) (hmuhm j z) (hmuh j z) (hπEm j z) (hηEm j z)
          (hπE0 j z) (hπE1 j z) (hηE0 j z) ?_ ?_ (hα j) hB (ε := ε))
        · rintro ω ⟨hωB, hnull, hs, hsl, hR⟩
          exact ⟨hωB, ⟨hs, hsl⟩, contrast_dot_ge (hmix j ω z hs) hnull, hR⟩
        · exact fun ω hω t ht hw => hb j ω z hω.1 hω.2 t ht hw
        · exact fun ω hω k t ht hw => hlam j ω z hω.1 hω.2 k t ht hw
      · refine (measure_mono ?_).trans (kl_level_on (hC j) hθ hgm (hSm TestKind.linearKL)
          (hposS TestKind.linearKL) (hπKm j z) (hηKm j z) (hπK0 j z) (hπK1 j z)
          (ε := ε) (Ψbar := ΨK j z) ?_ (hα j) hB)
        · rintro ω ⟨hωB, hnull, hs, hsl, hR⟩
          exact ⟨hωB, ⟨hs, hsl⟩, contrast_dot_ge (hmix j ω z hs) hnull, hR⟩
        · exact fun ω hω k ν hν hnull => hΨ j ω z hω.1 hω.2 k ν hν hnull
    have hv := valid_select (μ := μ) (𝒢 := ℱ j 0) (sel := sel j z) (hsel j z)
      (null := {ω | ∀ y ∈ supp (act j ω), θ y + ε < θ z})
      (rej := fun k => {ω | z ∈ surv j ω ∧ sel j z ω = k ∧
        testRej k (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) (fun t => Y j t ω) (α j) ε
          (fun t => muh j z t ω) (fun k => πE j z k ω) (fun k => ηE j z k ω)
          (fun k => πK j z k ω) (fun k => ηK j z k ω) (fun k => ΨK j z k ω)})
      hk ((ℱ j).le 0) hB
    refine (measure_mono ?_).trans hv
    rintro ω ⟨hωB, hnull, hR⟩
    obtain ⟨hs, hR⟩ := (hmem j z ω).mp hR
    exact ⟨hωB, hnull, hs, rfl, hR⟩
  · intro j ω
    rw [hstep j ω]
    by_cases hsame : act (j + 1) ω = act j ω
    · rw [ite_eq_left hsame, ite_eq_left hsame]
      refine filter_congr fun z hz => ?_
      rw [hmem]
      exact ⟨fun h1 h2 => h1 h2.2, fun h1 h2 => h1 ⟨hz, h2⟩⟩
    · rw [ite_eq_right hsame, ite_eq_right hsame]

end SE

end JointRootCert.CloseDF
