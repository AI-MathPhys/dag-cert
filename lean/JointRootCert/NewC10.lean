/-
Statistical validity and model misspecification: the signed-residual validator (`c10`) and the
adaptive coordinate-precision policy (`c11`).

Manuscript results treated here (section "Statistical Validity and Model Misspecification"):

* `lem:c10-grid` "Finite grid approximation": `c10_grid` (and `RE_mono`, `c10_Q_range`).
* `lem:c10-empirical` "Predictably centered exponential bound": `c10_empirical_mgf`,
  `c10_empirical_tail`, `c10_empirical_tail_measure`.
* `lem:c9-hoeffding` in the conditional, predictable form needed below: `hoeffding_mgf`,
  `hoeffding_tail`.
* `thm:c10-safety`: `c10_safety` (per block: `c10_block_tail`, `c10_block_error`;
  `offending_contrast`), in raw-coefficient form.
* `thm:c10-lower`, `thm:c11-lower`: `c10_lower`, `c11_lower`.
* `lem:c11-single-safety`: `c11_stage_coverage`, `c11_single_safety`, `c11_interval`,
  `c11_T_linear`, `c11_termination`.
* `thm:c11-safety`: `c11_safety` (from the per-call coverage conclusions), `mixture_test_le`.
* Parts only: `lem:c10-power` (deterministic step `c10_power_det`); `thm:c10-completion`,
  `thm:c11-single-cost` (the summation step `dyadic_sums`, `reach_cost_bound`,
  `reach_tail_bound`, and `c10_T_linear`).  `lem:c10-bernstein` and `thm:c11-total` are not
  proved here.

Conventions.  A validation block is a sequence of raw observations `Y 0, Y 1, …` with a
filtration `ℱ`; `ℱ 0` is the planning history `ℋ`, `Y t` is `ℱ (t+1)`-measurable and
`E[Y t | ℱ t] = m t` (`m t = θ_{I_t}`).  The raw signed coefficient of observation `t` is
`a t = g_{I_t} / N_{I_t}`, so that `μ̂ = ∑ a_t Y_t`, `g·θ = ∑ a_t m_t`, `v = ∑ a_t²` and
`Q = ∑ a_t² (Y_t - c_t)²`.  Coefficients, centres and the tuning parameter may be any
`ℱ 0`-measurable (frozen) random quantities; the kernels below even allow predictable ones.
-/
import JointRootCert.EmpiricalBernstein
import JointRootCert.Randomised
import JointRootCert.Restart

namespace JointRootCert.NewC10

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## The finite grid (`lem:c10-grid`) -/

/-- The grid point `λ_{j,k} = 1 / (2 b 2^k)` of `eq:c10-grid`. -/
noncomputable def lam (b : ℝ) (k : ℕ) : ℝ := 1 / (2 * b * 2 ^ k)

/-- The empirical radius `R_E(T) = min_{0 ≤ k ≤ j} (λ_{j,k} Q + T / λ_{j,k})` of `eq:c10-grid`. -/
noncomputable def RE (b Q T : ℝ) (j : ℕ) : ℝ :=
  (range (j + 1)).inf' ⟨0, by simp⟩ fun k => lam b k * Q + T / lam b k

/-- The Hoeffding radius `R_H(T) = √(v T / 2)` of `eq:c10-grid`. -/
noncomputable def RH (v T : ℝ) : ℝ := Real.sqrt (v * T / 2)

lemma lam_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < lam b k := by
  unfold lam
  positivity

lemma lam_succ (b : ℝ) (k : ℕ) : lam b (k + 1) = lam b k / 2 := by
  unfold lam
  rw [pow_succ]
  field_simp

lemma RE_le (b Q T : ℝ) {j k : ℕ} (hk : k ≤ j) : RE b Q T j ≤ lam b k * Q + T / lam b k :=
  inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The grid radius is nondecreasing in its argument `T`. -/
lemma RE_mono {b : ℝ} (hb : 0 < b) (Q : ℝ) {T u : ℝ} (hTu : T ≤ u) (j : ℕ) :
    RE b Q T j ≤ RE b Q u j := by
  unfold RE
  refine le_inf' _ _ fun k hk => (inf'_le _ hk).trans ?_
  have := lam_pos hb k
  gcongr

/-- Some grid point attains the radius. -/
lemma RE_exists (b Q T : ℝ) (j : ℕ) : ∃ k ≤ j, RE b Q T j = lam b k * Q + T / lam b k := by
  obtain ⟨k, hk, h⟩ := exists_mem_eq_inf' (s := range (j + 1)) ⟨0, by simp⟩
    (fun k => lam b k * Q + T / lam b k)
  exact ⟨k, Nat.lt_succ_iff.mp (mem_range.mp hk), h⟩

/-- A tuning parameter within a factor two below the unrestricted minimiser `√(T/Q)` loses at
most the factor `5/4`: `λ Q + T / λ ≤ (5/2) √(Q T)`. -/
lemma grid_point_le {l Q T : ℝ} (hl : 0 < l) (hQ : 0 ≤ Q) (hT : 0 ≤ T)
    (h1 : l ^ 2 * Q ≤ T) (h2 : T ≤ 4 * l ^ 2 * Q) :
    l * Q + T / l ≤ 5 / 2 * Real.sqrt (Q * T) := by
  have hs : Real.sqrt (Q * T) = Real.sqrt Q * Real.sqrt T := Real.sqrt_mul hQ T
  have hx : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ
  have hy : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
  have hx0 : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
  have hy0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  rw [hs]
  set x := Real.sqrt Q
  set y := Real.sqrt T
  have a1 : l * x ≤ y := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_nonneg hl.le hx0]
  have a2 : y ≤ 2 * (l * x) := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_nonneg hl.le hx0]
  have e : l * Q + T / l = (l ^ 2 * Q + T) / l := by
    field_simp
  rw [e, div_le_iff₀ hl, ← hx, ← hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr a2) (sub_nonneg.mpr a1), mul_nonneg hl.le hx0]

/-- **Finite grid approximation (`lem:c10-grid`, `eq:c10-radius-bound`).**  With
`1 / 2^j ≤ b ≤ 1` (the standing range `1/n_j ≤ b ≤ 1`, `n_j = 2^j`), `0 ≤ Q ≤ 2 b`
(`eq:c10-Q-range`) and `T ≥ 1`, the grid radius satisfies `R_E(T) ≤ (5/2) √(Q T) + 4 b T`. -/
theorem c10_grid {b Q T : ℝ} {j : ℕ} (hb : 0 < b) (hb1 : b ≤ 1) (hbj : 1 / 2 ^ j ≤ b)
    (hQ0 : 0 ≤ Q) (hQb : Q ≤ 2 * b) (hT : 1 ≤ T) :
    RE b Q T j ≤ 5 / 2 * Real.sqrt (Q * T) + 4 * b * T := by
  have hT0 : 0 ≤ T := by linarith
  have hsq : 0 ≤ Real.sqrt (Q * T) := Real.sqrt_nonneg _
  by_cases h : Q ≤ 4 * b ^ 2 * T
  · refine (RE_le b Q T (Nat.zero_le j)).trans ?_
    have e : lam b 0 * Q + T / lam b 0 = Q / (2 * b) + 2 * b * T := by
      unfold lam
      field_simp
    rw [e]
    have : Q / (2 * b) ≤ 2 * b * T := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_nonneg hb.le hT0]
  · rw [not_le] at h
    have hPj : lam b j ^ 2 * Q ≤ T := by
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      have hlj : lam b j ≤ 1 / 2 := by
        unfold lam
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 1 ≤ b * 2 ^ j := by
          rw [div_le_iff₀ h2j] at hbj
          exact hbj
        nlinarith
      have hl0 := lam_pos hb j
      have : lam b j ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hex : ∃ k, lam b k ^ 2 * Q ≤ T := ⟨j, hPj⟩
    classical
    set k := Nat.find hex with hk
    have hkP : lam b k ^ 2 * Q ≤ T := Nat.find_spec hex
    have hkj : k ≤ j := Nat.find_min' hex hPj
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0] at hkP
      have e : lam b 0 ^ 2 * Q = Q / (4 * b ^ 2) := by
        unfold lam
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)] at hkP
      nlinarith
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hnot : ¬ lam b k' ^ 2 * Q ≤ T := Nat.find_min hex (by omega)
    rw [not_le] at hnot
    have e2 : lam b k' = 2 * lam b k := by
      rw [hk', Nat.succ_eq_add_one, lam_succ]
      ring
    rw [e2] at hnot
    have := grid_point_le (lam_pos hb k) hQ0 hT0 hkP (by nlinarith)
    refine (RE_le b Q T hkj).trans ?_
    nlinarith [mul_nonneg hb.le hT0]

/-- **The range `eq:c10-Q-range`, `0 ≤ Q ≤ v ≤ 2 b`,** in raw-coefficient form: `a t` are the raw
signed coefficients `g_i / N_i` of the block (their absolute values sum to `∑_i |g_i| ≤ 2`),
bounded by `b`; observations and centres lie in `[0,1]`. -/
theorem c10_Q_range {n : ℕ} {a y c : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hab : ∀ t ∈ range n, |a t| ≤ b) (hsum : ∑ t ∈ range n, |a t| ≤ 2)
    (hy : ∀ t ∈ range n, y t ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ t ∈ range n, c t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ t ∈ range n, a t ^ 2 * (y t - c t) ^ 2 ∧
    ∑ t ∈ range n, a t ^ 2 * (y t - c t) ^ 2 ≤ ∑ t ∈ range n, a t ^ 2 ∧
    ∑ t ∈ range n, a t ^ 2 ≤ 2 * b := by
  refine ⟨sum_nonneg fun t _ => by positivity, sum_le_sum fun t ht => ?_, ?_⟩
  · have h1 := hy t ht
    have h2 := hc t ht
    have : (y t - c t) ^ 2 ≤ 1 := by
      have : |y t - c t| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      nlinarith [abs_nonneg (y t - c t), sq_abs (y t - c t)]
    nlinarith [sq_nonneg (a t)]
  · calc ∑ t ∈ range n, a t ^ 2 ≤ ∑ t ∈ range n, b * |a t| :=
          sum_le_sum fun t ht => by
            have := hab t ht
            nlinarith [abs_nonneg (a t), sq_abs (a t)]
      _ = b * ∑ t ∈ range n, |a t| := by rw [mul_sum]
      _ ≤ 2 * b := by nlinarith

/-! ## The scalar inequalities -/

/-- `exp (x - x²) ≤ 1 + x` for `x ≥ -1/2` (the inequality `log (1+x) ≥ x - x²` of the proof of
`lem:c10-empirical`). -/
lemma exp_sub_sq_le {x : ℝ} (hx : -(1 / 2) ≤ x) : Real.exp (x - x ^ 2) ≤ 1 + x := by
  have h := fan_exp_ineq (ξ := 2 * x) (l := 1 / 2) (by linarith) (by norm_num) (by norm_num)
  have hpsi : psiE (1 / 2) ≤ 1 / 4 := by
    unfold psiE
    have e : Real.log (1 - 1 / 2) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
    rw [e]
    have := Real.log_two_lt_d9
    linarith
  calc Real.exp (x - x ^ 2) ≤ Real.exp (1 / 2 * (2 * x) - psiE (1 / 2) * (2 * x) ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg x]
    _ ≤ 1 + 1 / 2 * (2 * x) := h
    _ = 1 + x := by ring

/-- Scalar Hoeffding lemma for a two-point law: `(1 - p) + p e^t ≤ exp (t p + t²/8)`. -/
lemma hoeffding_scalar {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (1 - p) + p * Real.exp t ≤ Real.exp (t * p + t ^ 2 / 8) := by
  set ν : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
    with hν
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp only [hν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [hp.2]) hp.1]
    simp
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = (1 - p) * f 0 + p * f 1 := by
    intro f
    rw [hν, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal (by linarith [hp.2]), ENNReal.toReal_ofReal hp.1]
    · simp [smul_eq_mul]
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hmean : ∫ x, x ∂ν = p := by
    have := hint fun x => x
    simpa using this
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun x : ℝ => x) (a := 0) (b := 1)
    measurable_id.aemeasurable (by
      show Set.Icc (0 : ℝ) 1 ∈ ae ν
      rw [mem_ae_iff, hν, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ measurableSet_Icc.compl,
        Measure.dirac_apply' _ measurableSet_Icc.compl]
      simp)
  have hm := hsub.mgf_le t
  rw [hmean] at hm
  simp only [mgf] at hm
  rw [hint] at hm
  have e1 : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = (1 / 4 : NNReal) := by
    simp
    norm_num
  rw [e1] at hm
  have e2 : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by push_cast; rfl
  rw [e2] at hm
  have h0 : Real.exp (t * p) * Real.exp (t * (0 - p)) = 1 := by
    rw [← Real.exp_add]
    have : t * p + t * (0 - p) = 0 := by ring
    rw [this, Real.exp_zero]
  have h1 : Real.exp (t * p) * Real.exp (t * (1 - p)) = Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  have key : (1 - p) + p * Real.exp t =
      Real.exp (t * p) * ((1 - p) * Real.exp (t * (0 - p)) + p * Real.exp (t * (1 - p))) := by
    calc (1 - p) + p * Real.exp t
        = (1 - p) * (Real.exp (t * p) * Real.exp (t * (0 - p))) +
            p * (Real.exp (t * p) * Real.exp (t * (1 - p))) := by rw [h0, h1]; ring
      _ = _ := by ring
  rw [key, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (hm.trans (le_of_eq ?_)) (Real.exp_pos _).le
  congr 1
  ring


/-- Convexity of the exponential on `[0,1]`: `exp (s y) ≤ 1 - y + y exp s`. -/
lemma exp_mul_le_affine {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    Real.exp (s * y) ≤ 1 - y + y * Real.exp s := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s) (sub_nonneg.mpr hy.2) hy.1
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rwa [mul_comm] at h

/-! ## Conditional kernels -/

section Kernel

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- One-step bound through an affine majorant: if `F ≤ A + B X` pointwise with `A`, `B`
`𝒢`-measurable and bounded, `X ∈ [0,1]` with `E[X | 𝒢] = m`, and `A + B m ≤ 1`, then
`E[F | 𝒢] ≤ 1`. -/
lemma condExp_le_one_of_affine [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0)
    {F A B X m : Ω → ℝ} {CF CA CB : ℝ}
    (hF : Measurable[m0] F) (hFC : ∀ ω, |F ω| ≤ CF)
    (hXm : Measurable[m0] X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : μ[X | 𝒢] =ᵐ[μ] m)
    (hA : Measurable[𝒢] A) (hB : Measurable[𝒢] B) (hAC : ∀ ω, |A ω| ≤ CA)
    (hBC : ∀ ω, |B ω| ≤ CB)
    (hle : ∀ ω, F ω ≤ A ω + B ω * X ω) (hfin : ∀ ω, A ω + B ω * m ω ≤ 1) :
    μ[F | 𝒢] ≤ᵐ[μ] fun _ => 1 := by
  have hXint : Integrable X μ :=
    Integrable.of_mem_Icc 0 1 hXm.aemeasurable (Filter.Eventually.of_forall hX)
  have hFint : Integrable F μ :=
    Integrable.of_mem_Icc (-CF) CF hF.aemeasurable
      (Filter.Eventually.of_forall fun ω => abs_le.mp (hFC ω))
  have hAint : Integrable A μ :=
    Integrable.of_mem_Icc (-CA) CA (hA.mono h𝒢 le_rfl).aemeasurable
      (Filter.Eventually.of_forall fun ω => abs_le.mp (hAC ω))
  have hBX : μ[B * X | 𝒢] =ᵐ[μ] B * μ[X | 𝒢] :=
    condExp_stronglyMeasurable_mul_of_bound h𝒢 hB.stronglyMeasurable hXint CB
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hBC ω)
  have hBXint : Integrable (B * X) μ := by
    refine Integrable.of_mem_Icc (-CB) CB
      ((hB.mono h𝒢 le_rfl).mul hXm).aemeasurable (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := hX ω
    have h3 : |B ω * X ω| ≤ CB := by
      rw [abs_mul, abs_of_nonneg h1.1]
      calc |B ω| * X ω ≤ |B ω| * 1 := mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)
        _ ≤ CB := by rw [mul_one]; exact hBC ω
    exact abs_le.mp h3
  have hmono := condExp_mono (m := 𝒢) hFint (hAint.add hBXint)
    (Filter.Eventually.of_forall hle)
  have hadd := condExp_add hAint hBXint 𝒢
  have hAc : μ[A | 𝒢] = A := condExp_of_stronglyMeasurable h𝒢 hA.stronglyMeasurable hAint
  filter_upwards [hmono, hadd, hBX, hmean] with ω h1 h2 h3 h4
  rw [h2] at h1
  simp only [Pi.add_apply, Pi.mul_apply] at h1 h3
  rw [h3, h4, hAc] at h1
  exact h1.trans (hfin ω)

/-- **Iterating one-step conditional bounds over a block.**  If the factors `F t ∈ [0, C]` are
`ℱ (t+1)`-measurable with `E[F t | ℱ t] ≤ 1`, then `E[∏_{t<n} F t | ℱ 0] ≤ 1`. -/
theorem condExp_prod_le_one [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {F : ℕ → Ω → ℝ} {C : ℝ}
    (hFm : ∀ t, Measurable[ℱ (t + 1)] (F t)) (hF0 : ∀ t ω, 0 ≤ F t ω)
    (hFC : ∀ t ω, F t ω ≤ C) (hstep : ∀ t, μ[F t | ℱ t] ≤ᵐ[μ] fun _ => 1) (n : ℕ) :
    μ[fun ω => ∏ t ∈ range n, F t ω | ℱ 0] ≤ᵐ[μ] fun _ => 1 := by
  have hPm : ∀ n, Measurable[ℱ n] fun ω => ∏ t ∈ range n, F t ω := by
    intro n
    refine Finset.measurable_prod _ fun t ht => ?_
    exact (hFm t).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.mp ht))) le_rfl
  have hP0 : ∀ n ω, 0 ≤ ∏ t ∈ range n, F t ω := fun n ω => prod_nonneg fun t _ => hF0 t ω
  have hPC : ∀ n ω, ∏ t ∈ range n, F t ω ≤ C ^ n := by
    intro n ω
    have hC : 0 ≤ C := (hF0 0 ω).trans (hFC 0 ω)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, pow_succ]
      exact mul_le_mul ih (hFC n ω) (hF0 n ω) (pow_nonneg hC n)
  have hPint : ∀ n, Integrable (fun ω => ∏ t ∈ range n, F t ω) μ := fun n =>
    Integrable.of_mem_Icc 0 (C ^ n) ((hPm n).mono (ℱ.le n) le_rfl).aemeasurable
      (Filter.Eventually.of_forall fun ω => ⟨hP0 n ω, hPC n ω⟩)
  have hFint : ∀ t, Integrable (F t) μ := fun t =>
    Integrable.of_mem_Icc 0 C ((hFm t).mono (ℱ.le (t + 1)) le_rfl).aemeasurable
      (Filter.Eventually.of_forall fun ω => ⟨hF0 t ω, hFC t ω⟩)
  induction n with
  | zero =>
    simp only [range_zero, prod_empty]
    rw [condExp_const (ℱ.le 0) (1 : ℝ)]
  | succ n ih =>
    have hsucc : (fun ω => ∏ t ∈ range (n + 1), F t ω) =
        (fun ω => ∏ t ∈ range n, F t ω) * F n := by
      funext ω
      simp [prod_range_succ]
    have hpull : μ[(fun ω => ∏ t ∈ range n, F t ω) * F n | ℱ n] =ᵐ[μ]
        (fun ω => ∏ t ∈ range n, F t ω) * μ[F n | ℱ n] :=
      condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) (hPm n).stronglyMeasurable (hFint n)
        (C ^ n) (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hP0 n ω)]
          exact hPC n ω)
    have hle : μ[fun ω => ∏ t ∈ range (n + 1), F t ω | ℱ n] ≤ᵐ[μ]
        fun ω => ∏ t ∈ range n, F t ω := by
      rw [hsucc]
      filter_upwards [hpull, hstep n] with ω h1 h2
      rw [h1, Pi.mul_apply]
      calc (∏ t ∈ range n, F t ω) * (μ[F n | ℱ n]) ω ≤ (∏ t ∈ range n, F t ω) * 1 :=
            mul_le_mul_of_nonneg_left h2 (hP0 n ω)
        _ = _ := mul_one _
    have htower : μ[μ[fun ω => ∏ t ∈ range (n + 1), F t ω | ℱ n] | ℱ 0] =ᵐ[μ]
        μ[fun ω => ∏ t ∈ range (n + 1), F t ω | ℱ 0] :=
      condExp_condExp_of_le (ℱ.mono (Nat.zero_le n)) (ℱ.le n)
    have hmono := condExp_mono (m := ℱ 0) integrable_condExp (hPint n) hle
    filter_upwards [htower, hmono, ih] with ω h1 h2 h3
    rw [← h1]
    exact h2.trans h3

/-- Conditional Markov step: if `E[Z | 𝒢] ≤ 1`, `Z ≥ 0` and `1 ≤ c Z` on `E`, then
`P(E | 𝒢) ≤ c`. -/
lemma condExp_indicator_le [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω}
    {Z : Ω → ℝ} (hZ : Integrable Z μ) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZ1 : μ[Z | 𝒢] ≤ᵐ[μ] fun _ => 1) {E : Set Ω} (hE : MeasurableSet[m0] E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ω ∈ E, 1 ≤ c * Z ω) :
    μ[E.indicator (fun _ => (1 : ℝ)) | 𝒢] ≤ᵐ[μ] fun _ => c := by
  have hle : E.indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] c • Z :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ E
      · simpa [Set.indicator_of_mem hω] using h ω hω
      · simpa [Set.indicator_of_notMem hω] using mul_nonneg hc (hZ0 ω)
  have hind : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have hmono := condExp_mono (m := 𝒢) hind (hZ.smul c) hle
  filter_upwards [hmono, condExp_smul c Z 𝒢, hZ1] with ω h1 h2 h3
  rw [h2] at h1
  refine h1.trans ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  calc c * (μ[Z | 𝒢]) ω ≤ c * 1 := mul_le_mul_of_nonneg_left h3 hc
    _ = c := mul_one c

/-- From a conditional probability bound to a bound on every event of the conditioning
history: `P(E ∩ H) ≤ c P(H)` for `H ∈ 𝒢`. -/
lemma measureReal_inter_le_of_condExp [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0)
    {E : Set Ω} (hE : MeasurableSet[m0] E) {c : ℝ}
    (h : μ[E.indicator (fun _ => (1 : ℝ)) | 𝒢] ≤ᵐ[μ] fun _ => c) {H : Set Ω}
    (hH : MeasurableSet[𝒢] H) : μ.real (E ∩ H) ≤ c * μ.real H := by
  have hind : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have h1 : ∫ ω in H, E.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (E ∩ H) := by
    rw [setIntegral_indicator hE]
    simp [Set.inter_comm]
  have h2 := setIntegral_condExp h𝒢 hind hH
  have h3 : ∫ ω in H, (μ[E.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω ∂μ ≤ ∫ _ω in H, c ∂μ :=
    integral_mono_ae integrable_condExp.integrableOn (integrable_const c) (ae_restrict_of_ae h)
  rw [h2, h1] at h3
  simpa [mul_comm] using h3

variable [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {Y m α c : ℕ → Ω → ℝ}

/-- **Predictably centred exponential bound (`lem:c10-empirical`, `eq:c10-exponential`).**
Observations `Y t ∈ [0,1]` are `ℱ (t+1)`-measurable with `E[Y t | ℱ t] = m t`; the scaled raw
coefficients `α t = λ a_t` (with `|α t| ≤ 1/2`, i.e. `0 < λ ≤ 1/(2b)`) and the centres
`c t ∈ [0,1]` are `ℱ t`-measurable (in particular they may be frozen, `ℱ 0`-measurable).  Then
`E[exp (∑ α_t (m_t - Y_t) - ∑ α_t² (Y_t - c_t)²) | ℱ 0] ≤ 1`, i.e.
`E[exp (λ (g·θ - μ̂) - λ² Q) | ℋ] ≤ 1`.  Either sign of each coefficient is allowed. -/
theorem c10_empirical_mgf
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hαm : ∀ t, Measurable[ℱ t] (α t)) (hα : ∀ t ω, |α t ω| ≤ 1 / 2)
    (hcm : ∀ t, Measurable[ℱ t] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    μ[fun ω => Real.exp (∑ t ∈ range n, α t ω * (m t ω - Y t ω) -
        ∑ t ∈ range n, α t ω ^ 2 * (Y t ω - c t ω) ^ 2) | ℱ 0] ≤ᵐ[μ] fun _ => 1 := by
  set F : ℕ → Ω → ℝ := fun t ω =>
    Real.exp (α t ω * (m t ω - Y t ω) - α t ω ^ 2 * (Y t ω - c t ω) ^ 2) with hF
  have hrew : (fun ω => Real.exp (∑ t ∈ range n, α t ω * (m t ω - Y t ω) -
      ∑ t ∈ range n, α t ω ^ 2 * (Y t ω - c t ω) ^ 2)) = fun ω => ∏ t ∈ range n, F t ω := by
    funext ω
    rw [← sum_sub_distrib, Real.exp_sum]
  rw [hrew]
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have hα' : ∀ t, Measurable (α t) := fun t => (hαm t).mono (ℱ.le t) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hc' : ∀ t, Measurable (c t) := fun t => (hcm t).mono (ℱ.le t) le_rfl
  have hα1 : ∀ t, Measurable[ℱ (t + 1)] (α t) := fun t =>
    (hαm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
  have hm1 : ∀ t, Measurable[ℱ (t + 1)] (m t) := fun t =>
    (hmm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
  have hc1 : ∀ t, Measurable[ℱ (t + 1)] (c t) := fun t =>
    (hcm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
  have hexp : ∀ t ω, α t ω * (m t ω - Y t ω) - α t ω ^ 2 * (Y t ω - c t ω) ^ 2 ≤ 1 := by
    intro t ω
    have h2 := hm t ω
    have h3 := hY t ω
    have h4 : α t ω * (m t ω - Y t ω) ≤ 1 / 2 := by
      have : |α t ω * (m t ω - Y t ω)| ≤ 1 / 2 * 1 := by
        rw [abs_mul]
        exact mul_le_mul (hα t ω) (abs_le.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩)
          (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp this).2]
    nlinarith [mul_nonneg (sq_nonneg (α t ω)) (sq_nonneg (Y t ω - c t ω))]
  refine condExp_prod_le_one ℱ (C := Real.exp 1)
    (fun t => (((hα1 t).mul ((hm1 t).sub (hYm t))).sub
      (((hα1 t).pow_const 2).mul (((hYm t).sub (hc1 t)).pow_const 2))).exp)
    (fun t ω => (Real.exp_pos _).le) (fun t ω => Real.exp_le_exp.mpr (hexp t ω)) (fun t => ?_) n
  -- one step
  set d : Ω → ℝ := fun ω => α t ω * (m t ω - c t ω) with hd
  have hdm : Measurable[ℱ t] d := (hαm t).mul ((hmm t).sub (hcm t))
  have hdb : ∀ ω, |d ω| ≤ 1 / 2 := by
    intro ω
    have h2 := hm t ω
    have h3 := hc t ω
    calc |d ω| = |α t ω| * |m t ω - c t ω| := abs_mul _ _
      _ ≤ 1 / 2 * 1 := mul_le_mul (hα t ω)
          (abs_le.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩) (abs_nonneg _)
          (by norm_num)
      _ = 1 / 2 := by norm_num
  have he : ∀ ω, 0 < Real.exp (d ω) ∧ Real.exp (d ω) ≤ Real.exp 1 := fun ω =>
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdb ω)).2])⟩
  refine condExp_le_one_of_affine (μ := μ) (ℱ.le t)
    (A := fun ω => Real.exp (d ω) * (1 + α t ω * c t ω))
    (B := fun ω => -(α t ω) * Real.exp (d ω)) (X := Y t) (m := m t)
    (CF := Real.exp 1) (CA := Real.exp 1 * 2) (CB := Real.exp 1)
    ((((hα' t).mul ((hm' t).sub (hY' t))).sub
      (((hα' t).pow_const 2).mul (((hY' t).sub (hc' t)).pow_const 2))).exp)
    (fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hexp t ω))
    (hY' t) (hY t) (hmean t)
    (hdm.exp.mul (((hαm t).mul (hcm t)).const_add 1)) ((hαm t).neg.mul hdm.exp)
    (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_)
  · obtain ⟨h1, h2⟩ := he ω
    have h4 := hc t ω
    have h5 : |1 + α t ω * c t ω| ≤ 2 := by
      have : |α t ω * c t ω| ≤ 1 / 2 * 1 := by
        rw [abs_mul]
        exact mul_le_mul (hα t ω) (abs_le.mpr ⟨by linarith [h4.1], h4.2⟩) (abs_nonneg _)
          (by norm_num)
      have := abs_le.mp this
      exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [abs_mul, abs_of_pos h1]
    exact mul_le_mul h2 h5 (abs_nonneg _) (Real.exp_pos _).le
  · obtain ⟨h1, h2⟩ := he ω
    rw [abs_mul, abs_neg, abs_of_pos h1]
    calc |α t ω| * Real.exp (d ω) ≤ 1 * Real.exp 1 :=
          mul_le_mul ((hα t ω).trans (by norm_num)) h2 h1.le (by norm_num)
      _ = Real.exp 1 := one_mul _
  · -- pointwise majorant
    have h3 := hY t ω
    have h4 := hc t ω
    have hxb : -(1 / 2) ≤ -(α t ω) * (Y t ω - c t ω) := by
      have : |-(α t ω) * (Y t ω - c t ω)| ≤ 1 / 2 * 1 := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (hα t ω)
          (abs_le.mpr ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩) (abs_nonneg _)
          (by norm_num)
      linarith [(abs_le.mp this).1]
    have h5 := exp_sub_sq_le hxb
    have e1 : F t ω = Real.exp (d ω) * Real.exp (-(α t ω) * (Y t ω - c t ω) -
        (-(α t ω) * (Y t ω - c t ω)) ^ 2) := by
      rw [← Real.exp_add]
      simp only [hF, hd]
      congr 1
      ring
    show F t ω ≤ _
    rw [e1]
    calc Real.exp (d ω) * Real.exp (-(α t ω) * (Y t ω - c t ω) -
          (-(α t ω) * (Y t ω - c t ω)) ^ 2)
        ≤ Real.exp (d ω) * (1 + -(α t ω) * (Y t ω - c t ω)) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = Real.exp (d ω) * (1 + α t ω * c t ω) + -(α t ω) * Real.exp (d ω) * Y t ω := by
          ring
  · have h5 := one_sub_mul_exp_le_one (d ω)
    have e : Real.exp (d ω) * (1 + α t ω * c t ω) + -(α t ω) * Real.exp (d ω) * m t ω =
        (1 - d ω) * Real.exp (d ω) := by
      simp only [hd]
      ring
    rw [e]
    exact h5

/-- **Conditional weighted Hoeffding bound (`lem:c9-hoeffding`, `eq:c9-mgf`), predictable form.**
With scaled coefficients `α t` (`ℱ t`-measurable, bounded),
`E[exp (∑ α_t (m_t - Y_t) - ∑ α_t²/8) | ℱ 0] ≤ 1`. -/
theorem hoeffding_mgf {Cα : ℝ} (hC : 0 ≤ Cα)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hαm : ∀ t, Measurable[ℱ t] (α t)) (hα : ∀ t ω, |α t ω| ≤ Cα) (n : ℕ) :
    μ[fun ω => Real.exp (∑ t ∈ range n, α t ω * (m t ω - Y t ω) -
        ∑ t ∈ range n, α t ω ^ 2 / 8) | ℱ 0] ≤ᵐ[μ] fun _ => 1 := by
  set F : ℕ → Ω → ℝ := fun t ω =>
    Real.exp (α t ω * (m t ω - Y t ω) - α t ω ^ 2 / 8) with hF
  have hrew : (fun ω => Real.exp (∑ t ∈ range n, α t ω * (m t ω - Y t ω) -
      ∑ t ∈ range n, α t ω ^ 2 / 8)) = fun ω => ∏ t ∈ range n, F t ω := by
    funext ω
    rw [← sum_sub_distrib, Real.exp_sum]
  rw [hrew]
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have hα' : ∀ t, Measurable (α t) := fun t => (hαm t).mono (ℱ.le t) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hα1 : ∀ t, Measurable[ℱ (t + 1)] (α t) := fun t =>
    (hαm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
  have hm1 : ∀ t, Measurable[ℱ (t + 1)] (m t) := fun t =>
    (hmm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
  have hprod : ∀ t ω (z : ℝ), |z| ≤ 1 → α t ω * z ≤ Cα := by
    intro t ω z hz
    have : |α t ω * z| ≤ Cα * 1 := by
      rw [abs_mul]
      exact mul_le_mul (hα t ω) hz (abs_nonneg _) hC
    linarith [(abs_le.mp this).2]
  have hexp : ∀ t ω, α t ω * (m t ω - Y t ω) - α t ω ^ 2 / 8 ≤ Cα := by
    intro t ω
    have h2 := hm t ω
    have h3 := hY t ω
    have h4 := hprod t ω (m t ω - Y t ω)
      (abs_le.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩)
    nlinarith [sq_nonneg (α t ω)]
  refine condExp_prod_le_one ℱ (C := Real.exp Cα)
    (fun t => (((hα1 t).mul ((hm1 t).sub (hYm t))).sub (((hα1 t).pow_const 2).div_const 8)).exp)
    (fun t ω => (Real.exp_pos _).le) (fun t ω => Real.exp_le_exp.mpr (hexp t ω)) (fun t => ?_) n
  set A : Ω → ℝ := fun ω => Real.exp (α t ω * m t ω - α t ω ^ 2 / 8) with hA
  have hAm : Measurable[ℱ t] A := (((hαm t).mul (hmm t)).sub (((hαm t).pow_const 2).div_const 8)).exp
  have hAb : ∀ ω, 0 < A ω ∧ A ω ≤ Real.exp Cα := by
    intro ω
    refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
    have h2 := hm t ω
    have h4 := hprod t ω (m t ω) (abs_le.mpr ⟨by linarith [h2.1], h2.2⟩)
    nlinarith [sq_nonneg (α t ω)]
  have hEb : ∀ ω, Real.exp (-(α t ω)) ≤ Real.exp Cα := fun ω =>
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hα t ω)).1])
  refine condExp_le_one_of_affine (μ := μ) (ℱ.le t)
    (A := A) (B := fun ω => A ω * (Real.exp (-(α t ω)) - 1)) (X := Y t) (m := m t)
    (CF := Real.exp Cα) (CA := Real.exp Cα) (CB := Real.exp Cα * (Real.exp Cα + 1))
    ((((hα' t).mul ((hm' t).sub (hY' t))).sub (((hα' t).pow_const 2).div_const 8)).exp)
    (fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hexp t ω))
    (hY' t) (hY t) (hmean t) hAm (hAm.mul ((hαm t).neg.exp.sub_const 1))
    (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_)
  · rw [abs_of_pos (hAb ω).1]
    exact (hAb ω).2
  · obtain ⟨h1, h2⟩ := hAb ω
    rw [abs_mul, abs_of_pos h1]
    have h3 : |Real.exp (-(α t ω)) - 1| ≤ Real.exp Cα + 1 :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (-(α t ω)), Real.exp_pos Cα], by linarith [hEb ω]⟩
    exact mul_le_mul h2 h3 (abs_nonneg _) (Real.exp_pos _).le
  · have h5 := exp_mul_le_affine (hY t ω) (-(α t ω))
    have e1 : F t ω = A ω * Real.exp (-(α t ω) * Y t ω) := by
      rw [← Real.exp_add]
      simp only [hF]
      congr 1
      ring
    show F t ω ≤ _
    rw [e1]
    calc A ω * Real.exp (-(α t ω) * Y t ω)
        ≤ A ω * (1 - Y t ω + Y t ω * Real.exp (-(α t ω))) :=
          mul_le_mul_of_nonneg_left h5 (hAb ω).1.le
      _ = A ω + A ω * (Real.exp (-(α t ω)) - 1) * Y t ω := by ring
  · have h5 := hoeffding_scalar (hm t ω) (-(α t ω))
    have e : A ω + A ω * (Real.exp (-(α t ω)) - 1) * m t ω =
        A ω * (1 - m t ω + m t ω * Real.exp (-(α t ω))) := by ring
    rw [e]
    calc A ω * (1 - m t ω + m t ω * Real.exp (-(α t ω)))
        ≤ A ω * Real.exp (-(α t ω) * m t ω + (-(α t ω)) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left h5 (hAb ω).1.le
      _ = 1 := by
          rw [← Real.exp_add]
          have : α t ω * m t ω - α t ω ^ 2 / 8 + (-(α t ω) * m t ω + (-(α t ω)) ^ 2 / 8) = 0 := by
            ring
          rw [this, Real.exp_zero]

/-- A bounded exponential of block sums is integrable. -/
lemma integrable_exp_of_le {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, f ω ≤ C) :
    Integrable (fun ω => Real.exp (f ω)) μ :=
  Integrable.of_mem_Icc 0 (Real.exp C) hf.exp.aemeasurable
    (Filter.Eventually.of_forall fun ω => ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (hC ω)⟩)

/-- **`lem:c10-empirical`, `eq:c10-one-radius`.**  With raw coefficients `a t` (predictable, in
particular frozen), a tuning parameter `λ > 0` fixed before the block (`ℱ 0`-measurable) with
`λ |a t| ≤ 1/2` (i.e. `λ ≤ 1/(2b)`), and `S = ∑ a_t (m_t - Y_t) = g·θ - μ̂`,
`Q = ∑ a_t² (Y_t - c_t)²`:
`P(g·θ - μ̂ ≥ λ Q + T/λ | ℋ) ≤ e^{-T}`. -/
theorem c10_empirical_tail {a : ℕ → Ω → ℝ} {lamb : Ω → ℝ}
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (ham : ∀ t, Measurable[ℱ t] (a t)) (hlm : Measurable[ℱ 0] lamb) (hl0 : ∀ ω, 0 < lamb ω)
    (hla : ∀ t ω, lamb ω * |a t ω| ≤ 1 / 2)
    (hcm : ∀ t, Measurable[ℱ t] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (T : ℝ) :
    μ[{ω | lamb ω * (∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2) + T / lamb ω ≤
        ∑ t ∈ range n, a t ω * (m t ω - Y t ω)}.indicator (fun _ => (1 : ℝ)) | ℱ 0]
      ≤ᵐ[μ] fun _ => Real.exp (-T) := by
  have hlt : ∀ t, Measurable[ℱ t] lamb := fun t => hlm.mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hmgf := c10_empirical_mgf (μ := μ) ℱ (α := fun t ω => lamb ω * a t ω) hYm hY hmm hm hmean
    (fun t => (hlt t).mul (ham t))
    (fun t ω => by rw [abs_mul, abs_of_pos (hl0 ω)]; exact hla t ω) hcm hc n
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le t) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hc' : ∀ t, Measurable (c t) := fun t => (hcm t).mono (ℱ.le t) le_rfl
  have hl' : Measurable lamb := hlm.mono (ℱ.le 0) le_rfl
  have hQm : Measurable fun ω => ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 :=
    Finset.measurable_sum _ fun t _ => ((ha' t).pow_const 2).mul (((hY' t).sub (hc' t)).pow_const 2)
  have hSm : Measurable fun ω => ∑ t ∈ range n, a t ω * (m t ω - Y t ω) :=
    Finset.measurable_sum _ fun t _ => (ha' t).mul ((hm' t).sub (hY' t))
  have hZeq : ∀ ω, ∑ t ∈ range n, lamb ω * a t ω * (m t ω - Y t ω) -
      ∑ t ∈ range n, (lamb ω * a t ω) ^ 2 * (Y t ω - c t ω) ^ 2 =
      lamb ω * (∑ t ∈ range n, a t ω * (m t ω - Y t ω)) -
      lamb ω ^ 2 * ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 := by
    intro ω
    rw [mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun t _ => by ring
    · exact sum_congr rfl fun t _ => by ring
  have hZb : ∀ ω, ∑ t ∈ range n, lamb ω * a t ω * (m t ω - Y t ω) -
      ∑ t ∈ range n, (lamb ω * a t ω) ^ 2 * (Y t ω - c t ω) ^ 2 ≤ n := by
    intro ω
    have h1 : ∑ t ∈ range n, lamb ω * a t ω * (m t ω - Y t ω) ≤ ∑ _t ∈ range n, (1 : ℝ) := by
      refine sum_le_sum fun t _ => ?_
      have h2 := hm t ω
      have h3 := hY t ω
      have : |lamb ω * a t ω * (m t ω - Y t ω)| ≤ 1 / 2 * 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (hl0 ω)]
        exact mul_le_mul (hla t ω)
          (abs_le.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩) (abs_nonneg _)
          (by norm_num)
      linarith [(abs_le.mp this).2]
    have h2 : 0 ≤ ∑ t ∈ range n, (lamb ω * a t ω) ^ 2 * (Y t ω - c t ω) ^ 2 :=
      sum_nonneg fun t _ => by positivity
    simp at h1
    linarith
  have hZm : Measurable fun ω => ∑ t ∈ range n, lamb ω * a t ω * (m t ω - Y t ω) -
      ∑ t ∈ range n, (lamb ω * a t ω) ^ 2 * (Y t ω - c t ω) ^ 2 :=
    (Finset.measurable_sum _ fun t _ => (hl'.mul (ha' t)).mul ((hm' t).sub (hY' t))).sub
      (Finset.measurable_sum _ fun t _ =>
        ((hl'.mul (ha' t)).pow_const 2).mul (((hY' t).sub (hc' t)).pow_const 2))
  refine condExp_indicator_le (integrable_exp_of_le hZm hZb) (fun ω => (Real.exp_pos _).le) hmgf
    (measurableSet_le ((hl'.mul hQm).add (measurable_const.div hl')) hSm) (Real.exp_pos _).le
    fun ω hω => ?_
  rw [hZeq, ← Real.exp_add]
  apply Real.one_le_exp
  have hl := hl0 ω
  have hω' : lamb ω * (∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2) + T / lamb ω ≤
      ∑ t ∈ range n, a t ω * (m t ω - Y t ω) := hω
  have h1 := mul_le_mul_of_nonneg_left hω' hl.le
  have h2 : lamb ω * (T / lamb ω) = T := by field_simp
  rw [mul_add, h2] at h1
  nlinarith

/-- Exponential Markov step in conditional form: if `E[exp f | 𝒢] ≤ 1` and `f ≥ T` on `E`, then
`P(E | 𝒢) ≤ e^{-T}`. -/
lemma tail_of_mgf {𝒢 : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable[m0] f) {C : ℝ}
    (hC : ∀ ω, f ω ≤ C) (h : μ[fun ω => Real.exp (f ω) | 𝒢] ≤ᵐ[μ] fun _ => 1) {E : Set Ω}
    (hE : MeasurableSet[m0] E) {T : ℝ} (hET : ∀ ω ∈ E, T ≤ f ω) :
    μ[E.indicator (fun _ => (1 : ℝ)) | 𝒢] ≤ᵐ[μ] fun _ => Real.exp (-T) := by
  refine condExp_indicator_le (integrable_exp_of_le hf hC) (fun ω => (Real.exp_pos _).le) h hE
    (Real.exp_pos _).le fun ω hω => ?_
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith [hET ω hω])

/-- **Conditional Hoeffding tail (`lem:c9-hoeffding`, `eq:c9-tail`) for a frozen contrast.**
The raw coefficients `a t` are frozen (`ℱ 0`-measurable), `v = ∑ a_t²`, `T ≥ 0`.  Then
`P(v > 0 and g·θ - μ̂ ≥ √(v T / 2) | ℋ) ≤ e^{-T}` (this is `eq:c9-tail` at `u = √(v T/2)`, for the
negated centred contrast). -/
theorem hoeffding_tail {a : ℕ → Ω → ℝ}
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (ham : ∀ t, Measurable[ℱ 0] (a t)) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    μ[{ω | 0 < ∑ t ∈ range n, a t ω ^ 2 ∧ RH (∑ t ∈ range n, a t ω ^ 2) T ≤
        ∑ t ∈ range n, a t ω * (m t ω - Y t ω)}.indicator (fun _ => (1 : ℝ)) | ℱ 0]
      ≤ᵐ[μ] fun _ => Real.exp (-T) := by
  have hvm : Measurable[ℱ 0] fun ω => ∑ t ∈ range n, a t ω ^ 2 :=
    Finset.measurable_sum _ fun t _ => (ham t).pow_const 2
  have hv0 : ∀ ω, 0 ≤ ∑ t ∈ range n, a t ω ^ 2 := fun ω => sum_nonneg fun t _ => sq_nonneg _
  have hRm : Measurable[ℱ 0] fun ω => RH (∑ t ∈ range n, a t ω ^ 2) T :=
    ((hvm.mul_const T).div_const 2).sqrt
  have hR0 : ∀ ω, 0 ≤ RH (∑ t ∈ range n, a t ω ^ 2) T := fun ω => Real.sqrt_nonneg _
  have hR2 : ∀ ω, RH (∑ t ∈ range n, a t ω ^ 2) T ^ 2 = (∑ t ∈ range n, a t ω ^ 2) * T / 2 :=
    fun ω => Real.sq_sqrt (div_nonneg (mul_nonneg (hv0 ω) hT) (by norm_num))
  -- the tuning parameter `4 u / v`
  have hlm : Measurable[ℱ 0] fun ω =>
      4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ :=
    (hRm.const_mul 4).mul hvm.inv
  have key : ∀ ω, 0 < ∑ t ∈ range n, a t ω ^ 2 →
      (4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹) ^ 2 *
        (∑ t ∈ range n, a t ω ^ 2) = 8 * T ∧
      (4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹) *
        RH (∑ t ∈ range n, a t ω ^ 2) T = 2 * T := by
    intro ω hpos
    have h2 := hR2 ω
    generalize RH (∑ t ∈ range n, a t ω ^ 2) T = R at h2 ⊢
    generalize (∑ t ∈ range n, a t ω ^ 2) = v at h2 hpos ⊢
    have hvw : v * v⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    constructor
    · calc (4 * R * v⁻¹) ^ 2 * v = 16 * R ^ 2 * v⁻¹ * (v * v⁻¹) := by ring
        _ = 16 * (v * T / 2) * v⁻¹ := by rw [hvw, h2, mul_one]
        _ = 8 * T * (v * v⁻¹) := by ring
        _ = 8 * T := by rw [hvw, mul_one]
    · calc 4 * R * v⁻¹ * R = 4 * R ^ 2 * v⁻¹ := by ring
        _ = 4 * (v * T / 2) * v⁻¹ := by rw [h2]
        _ = 2 * T * (v * v⁻¹) := by ring
        _ = 2 * T := by rw [hvw, mul_one]
  have hat : ∀ t, Measurable[ℱ t] (a t) := fun t => (ham t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  -- `β t = lamb * a t` for `t < n`, and `0` afterwards
  have hβm : ∀ t, Measurable[ℱ t] fun ω => if t < n then
      4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0 := by
    intro t
    by_cases ht : t < n
    · simp only [ht, ↓reduceIte]
      exact (hlm.mono (ℱ.mono (Nat.zero_le t)) le_rfl).mul (hat t)
    · simp only [ht, ↓reduceIte]
      exact measurable_const
  have hβb : ∀ t ω, |if t < n then
      4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0|
        ≤ 8 * T + 1 := by
    intro t ω
    by_cases ht : t < n
    · simp only [ht, ↓reduceIte]
      rcases (hv0 ω).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp only [inv_zero, mul_zero, zero_mul, abs_zero]
        linarith
      · have hav : a t ω ^ 2 ≤ ∑ t ∈ range n, a t ω ^ 2 :=
          single_le_sum (f := fun t => a t ω ^ 2) (fun t _ => sq_nonneg _) (mem_range.mpr ht)
        have h1 := (key ω hpos).1
        refine abs_le_of_sq_le_sq ?_ (by linarith)
        rw [mul_pow]
        have h3 : 0 ≤ (4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹) ^ 2 :=
          sq_nonneg _
        have h4 := mul_le_mul_of_nonneg_left hav h3
        rw [h1] at h4
        nlinarith
    · simp only [ht, ↓reduceIte, abs_zero]
      linarith
  have hmgf := hoeffding_mgf (μ := μ) ℱ (Cα := 8 * T + 1) (by linarith) hYm hY hmm hm hmean
    hβm hβb n
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le 0) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hv' : Measurable fun ω => ∑ t ∈ range n, a t ω ^ 2 := hvm.mono (ℱ.le 0) le_rfl
  have hR' : Measurable fun ω => RH (∑ t ∈ range n, a t ω ^ 2) T := hRm.mono (ℱ.le 0) le_rfl
  have hSm : Measurable fun ω => ∑ t ∈ range n, a t ω * (m t ω - Y t ω) :=
    Finset.measurable_sum _ fun t _ => (ha' t).mul ((hm' t).sub (hY' t))
  have hZeq : ∀ ω, ∑ t ∈ range n, (if t < n then
        4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0) *
          (m t ω - Y t ω) -
      ∑ t ∈ range n, (if t < n then
        4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0) ^ 2 / 8 =
      4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ *
          (∑ t ∈ range n, a t ω * (m t ω - Y t ω)) -
        (4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹) ^ 2 *
          (∑ t ∈ range n, a t ω ^ 2) / 8 := by
    intro ω
    rw [mul_sum, mul_sum, sum_div]
    congr 1
    · exact sum_congr rfl fun t ht => by simp only [mem_range.mp ht, ↓reduceIte]; ring
    · exact sum_congr rfl fun t ht => by simp only [mem_range.mp ht, ↓reduceIte]; ring
  have hZb : ∀ ω, ∑ t ∈ range n, (if t < n then
        4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0) *
          (m t ω - Y t ω) -
      ∑ t ∈ range n, (if t < n then
        4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0) ^ 2 / 8 ≤
      n * (8 * T + 1) := by
    intro ω
    have h1 : ∑ t ∈ range n, (if t < n then
        4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0) *
          (m t ω - Y t ω) ≤ ∑ _t ∈ range n, (8 * T + 1) := by
      refine sum_le_sum fun t _ => ?_
      have h2 := hm t ω
      have h3 := hY t ω
      have h4 : |m t ω - Y t ω| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
      have h5 := mul_le_mul (hβb t ω) h4 (abs_nonneg _) (by linarith : (0 : ℝ) ≤ 8 * T + 1)
      rw [← abs_mul, mul_one] at h5
      exact (le_abs_self _).trans h5
    have h2 : 0 ≤ ∑ t ∈ range n, (if t < n then
        4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0) ^ 2 / 8 :=
      sum_nonneg fun t _ => by positivity
    simp only [sum_const, card_range, nsmul_eq_mul] at h1
    linarith
  have hZm : Measurable fun ω => ∑ t ∈ range n, (if t < n then
        4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0) *
          (m t ω - Y t ω) -
      ∑ t ∈ range n, (if t < n then
        4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ * a t ω else 0) ^ 2 / 8 :=
    (Finset.measurable_sum _ fun t _ =>
        ((hβm t).mono (ℱ.le t) le_rfl).mul ((hm' t).sub (hY' t))).sub
      (Finset.measurable_sum _ fun t _ => (((hβm t).mono (ℱ.le t) le_rfl).pow_const 2).div_const 8)
  have hEm : MeasurableSet {ω | 0 < ∑ t ∈ range n, a t ω ^ 2 ∧
      RH (∑ t ∈ range n, a t ω ^ 2) T ≤ ∑ t ∈ range n, a t ω * (m t ω - Y t ω)} :=
    MeasurableSet.inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hv' :
        MeasurableSet {ω | (0 : ℝ) < ∑ t ∈ range n, a t ω ^ 2})
      (measurableSet_le hR' hSm)
  refine tail_of_mgf hZm hZb hmgf hEm fun ω hω => ?_
  obtain ⟨hpos, hS⟩ := hω
  have hpos' : 0 < ∑ t ∈ range n, a t ω ^ 2 := hpos
  have hS' : RH (∑ t ∈ range n, a t ω ^ 2) T ≤ ∑ t ∈ range n, a t ω * (m t ω - Y t ω) := hS
  rw [hZeq]
  obtain ⟨e2, e1⟩ := key ω hpos'
  have hl0 : 0 ≤ 4 * RH (∑ t ∈ range n, a t ω ^ 2) T * (∑ t ∈ range n, a t ω ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) (hR0 ω)) (inv_nonneg.mpr hpos'.le)
  have h1 := mul_le_mul_of_nonneg_left hS' hl0
  rw [e1] at h1
  rw [e2]
  linarith

/-- From conditional bounds for finitely many events to their union on an event of the
conditioning history. -/
lemma measureReal_iUnion_inter_le {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0) {ι : Type*}
    (s : Finset ι) {E : ι → Set Ω} (hE : ∀ i ∈ s, MeasurableSet[m0] (E i)) {c : ℝ}
    (h : ∀ i ∈ s, μ[(E i).indicator (fun _ => (1 : ℝ)) | 𝒢] ≤ᵐ[μ] fun _ => c) {H : Set Ω}
    (hH : MeasurableSet[𝒢] H) : μ.real ((⋃ i ∈ s, E i) ∩ H) ≤ s.card * c * μ.real H := by
  have e : (⋃ i ∈ s, E i) ∩ H = ⋃ i ∈ s, (E i ∩ H) := by
    rw [Set.iUnion₂_inter]
  rw [e]
  calc μ.real (⋃ i ∈ s, (E i ∩ H)) ≤ ∑ i ∈ s, μ.real (E i ∩ H) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, c * μ.real H :=
        sum_le_sum fun i hi => measureReal_inter_le_of_condExp h𝒢 (hE i hi) (h i hi) hH
    _ = s.card * c * μ.real H := by
        rw [sum_const, nsmul_eq_mul]
        ring

end Kernel

/-! ## Lower bounds at the deterministic instance (`thm:c10-lower`, `thm:c11-lower`)

Model: a randomised adaptive procedure on `{0,1}`-valued observations (`Rand.RSampler`, with a
seed-measurable answer `dec`).  A procedure accepting `[0,1]`-valued observations restricts to
such a procedure, and the proof only uses safety at the Bernoulli alternatives
(`altMu i (2 ε)`: terminal `i` has law Bernoulli`(2ε)`, all other terminals are identically
zero), which belong to the bounded i.i.d. class.  Under the all-zero instance the transcript is
the all-`false` path `zp`, determined by the seed. -/

section Lower

open _root_.JointRootCert.Stopped _root_.JointRootCert.Rand Filter Topology

variable {Z : Type*}

/-- The all-zero transcript after at most `n` further rounds from history `h`, frozen when the
sampler stops. -/
def zp (S : Sampler Z) : ℕ → List Bool → List Bool
  | 0, h => h
  | n + 1, h => if S.stop h then h else zp S n (false :: h)

lemma zp_of_stop (S : Sampler Z) (n : ℕ) {h : List Bool} (hs : S.stop h = true) :
    zp S (n + 1) h = h := by
  simp [zp, hs]

lemma zp_of_not_stop (S : Sampler Z) (n : ℕ) {h : List Bool} (hs : ¬ S.stop h = true) :
    zp S (n + 1) h = zp S n (false :: h) := by
  simp [zp, hs]

lemma zp_mem_leaves (S : Sampler Z) : ∀ (n : ℕ) (h : List Bool), zp S n h ∈ leaves S n h
  | 0, h => by simp [zp]
  | n + 1, h => by
      rw [leaves_succ]
      by_cases hs : S.stop h = true
      · rw [zp_of_stop S n hs]
        simp [hs]
      · rw [zp_of_not_stop S n hs]
        simp only [hs]
        exact mem_union_right _ (zp_mem_leaves S n _)

/-- One more round along the all-zero transcript. -/
lemma zp_step (S : Sampler Z) : ∀ (n : ℕ) (h : List Bool),
    zp S (n + 1) h = if S.stop (zp S n h) then zp S n h else false :: zp S n h
  | 0, h => rfl
  | n + 1, h => by
      by_cases hs : S.stop h = true
      · rw [zp_of_stop S (n + 1) hs, zp_of_stop S n hs]
        simp [hs]
      · rw [zp_of_not_stop S (n + 1) hs, zp_of_not_stop S n hs]
        exact zp_step S n (false :: h)

lemma zp_stop_mono (S : Sampler Z) {n k : ℕ} (hnk : n ≤ k) (h : List Bool)
    (hs : S.stop (zp S n h) = true) : zp S k h = zp S n h := by
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [zp_step, ih]
    simp [hs]

lemma zp_allFalse (S : Sampler Z) : ∀ (n : ℕ) (h : List Bool), (∀ b ∈ h, b = false) →
    ∀ b ∈ zp S n h, b = false
  | 0, h, hh => by simpa [zp] using hh
  | n + 1, h, hh => by
      by_cases hs : S.stop h = true
      · rw [zp_of_stop S n hs]
        exact hh
      · rw [zp_of_not_stop S n hs]
        refine zp_allFalse S n _ fun b hb => ?_
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact hh b hb

lemma lik_nonneg' (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z ∈ Set.Icc (0 : ℝ) 1) :
    ∀ l : List Bool, 0 ≤ lik S μ l
  | [] => by simp [lik]
  | b :: h => by
      have h1 := hμ (S.next h)
      refine mul_nonneg (lik_nonneg' S hμ h) ?_
      cases b
      · simp only [bern_false]
        linarith [h1.2]
      · simp only [bern_true]
        exact h1.1

/-- Under the all-zero instance the stopped history is the all-zero transcript. -/
lemma sum_leaves_zero (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z = 0) (g : List Bool → ℝ) :
    ∀ (n : ℕ) (h : List Bool),
      ∑ l ∈ leaves S n h, lik S μ l * g l = lik S μ h * g (zp S n h)
  | 0, h => by simp [zp]
  | n + 1, h => by
      rw [sum_leaves_succ]
      by_cases hs : S.stop h = true
      · simp only [hs, ↓reduceIte]
        rw [zp_of_stop S n hs]
      · simp only [hs]
        rw [sum_leaves_zero S hμ g n, sum_leaves_zero S hμ g n, zp_of_not_stop S n hs]
        simp [lik, hμ]

lemma expTime_zero (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z = 0) (n : ℕ) :
    expTime S μ n = ((zp S n []).length : ℝ) := by
  unfold expTime
  rw [sum_leaves_zero S hμ (fun l => (l.length : ℝ)) n []]
  simp [lik]

lemma prob_zero (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z = 0) (n : ℕ) (A : Set (List Bool)) :
    prob S μ n A = A.indicator (fun _ => (1 : ℝ)) (zp S n []) := by
  unfold prob
  have e : ∀ l, A.indicator (lik S μ) l = lik S μ l * A.indicator (fun _ => (1 : ℝ)) l := by
    intro l
    by_cases hl : l ∈ A
    · simp [Set.indicator_of_mem hl]
    · simp [Set.indicator_of_notMem hl]
  simp_rw [e]
  rw [sum_leaves_zero S hμ (fun l => A.indicator (fun _ => (1 : ℝ)) l) n []]
  simp [lik]

lemma prob_le_one' (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (A : Set (List Bool)) : prob S μ n A ≤ 1 := by
  unfold prob
  calc ∑ l ∈ leaves S n [], A.indicator (lik S μ) l ≤ ∑ l ∈ leaves S n [], lik S μ l :=
        sum_le_sum fun l _ => Set.indicator_le_self' (fun _ _ => lik_nonneg' S hμ l) l
    _ = 1 := sum_lik_leaves S μ n

lemma prob_nonneg' (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (A : Set (List Bool)) : 0 ≤ prob S μ n A :=
  sum_nonneg fun l _ => Set.indicator_nonneg (fun l _ => lik_nonneg' S hμ l) l

lemma probInf_nonneg' (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z ∈ Set.Icc (0 : ℝ) 1)
    (A : Set (List Bool)) : 0 ≤ probInf S μ A :=
  (prob_nonneg' S hμ 0 _).trans (le_ciSup (f := fun n => prob S μ n (A ∩ stopSet S))
    ⟨1, by rintro _ ⟨n, rfl⟩; exact prob_le_one' S hμ n _⟩ 0)

lemma probInf_le_one' (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z ∈ Set.Icc (0 : ℝ) 1)
    (A : Set (List Bool)) : probInf S μ A ≤ 1 :=
  ciSup_le fun n => prob_le_one' S hμ n _

lemma prob_le_probInf' (S : Sampler Z) {μ : Z → ℝ} (hμ : ∀ z, μ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (A : Set (List Bool)) : prob S μ n (A ∩ stopSet S) ≤ probInf S μ A :=
  le_ciSup (f := fun n => prob S μ n (A ∩ stopSet S))
    ⟨1, by rintro _ ⟨n, rfl⟩; exact prob_le_one' S hμ n _⟩ n

variable {Sd : Type*} [MeasurableSpace Sd]

/-! ### Measurability in the seed -/

lemma measurableSet_zp (R : RSampler Z Sd) : ∀ (n : ℕ) (h l : List Bool),
    MeasurableSet {s | zp (R.run s) n h = l}
  | 0, h, l => by
      simp only [zp]
      exact MeasurableSet.const _
  | n + 1, h, l => by
      have e : {s | zp (R.run s) (n + 1) h = l} =
          ({s | (R.run s).stop h = true} ∩ {_s | h = l}) ∪
          ({s | (R.run s).stop h = true}ᶜ ∩ {s | zp (R.run s) n (false :: h) = l}) := by
        ext s
        by_cases hs : (R.run s).stop h = true
        · simp [zp_of_stop _ n hs, hs]
        · simp [zp_of_not_stop _ n hs, hs]
      rw [e]
      exact ((R.meas_stop h).inter (MeasurableSet.const _)).union
        ((R.meas_stop h).compl.inter (measurableSet_zp R n _ l))

lemma measurableSet_fiber_comp {Y : Type*} [Countable Y] {p : Sd → Y}
    (hp : ∀ y, MeasurableSet {s | p s = y}) {P : Sd → Y → Prop}
    (hP : ∀ y, MeasurableSet {s | P s y}) : MeasurableSet {s | P s (p s)} := by
  have e : {s | P s (p s)} = ⋃ y, ({s | p s = y} ∩ {s | P s y}) := by
    ext s
    simp
  rw [e]
  exact MeasurableSet.iUnion fun y => (hp y).inter (hP y)

lemma measurable_fiber_comp {Y : Type*} [Countable Y] {p : Sd → Y}
    (hp : ∀ y, MeasurableSet {s | p s = y}) {f : Sd → Y → ℝ}
    (hf : ∀ y, Measurable fun s => f s y) : Measurable fun s => f s (p s) := by
  intro T hT
  exact measurableSet_fiber_comp hp (P := fun s y => f s y ∈ T) fun y => hf y hT

variable [DecidableEq Z]

/-- The alternative in which terminal `i` has mean `q` and every other terminal is identically
zero. -/
def altMu (i : Z) (q : ℝ) : Z → ℝ := fun z => if z = i then q else 0

lemma altMu_mem (i : Z) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (z : Z) :
    altMu i q z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold altMu
  split_ifs
  · exact hq
  · simp

/-- Likelihood of an all-zero transcript under the alternative: `(1 - q)^{N_i}`. -/
lemma lik_allFalse (S : Sampler Z) (i : Z) (q : ℝ) :
    ∀ l : List Bool, (∀ b ∈ l, b = false) → lik S (altMu i q) l = (1 - q) ^ cnt S i l
  | [], _ => by simp [lik, cnt]
  | b :: h, hl => by
      have hb : b = false := hl b (by simp)
      subst hb
      have ih := lik_allFalse S i q h fun b hb => hl b (by simp [hb])
      simp only [lik, cnt, bern_false, ih, altMu]
      by_cases hn : S.next h = i
      · simp [hn, pow_succ]
      · simp [hn]

/-- Probability, under the alternative, of the all-zero transcript stopped inside `A`. -/
lemma prob_alt_ge (S : Sampler Z) (i : Z) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (A : Set (List Bool)) (hA : zp S n [] ∈ A) :
    (1 - q) ^ cnt S i (zp S n []) ≤ prob S (altMu i q) n A := by
  unfold prob
  have h1 := single_le_sum (f := fun l => A.indicator (lik S (altMu i q)) l)
    (fun l _ => Set.indicator_nonneg (fun l _ => lik_nonneg' S (altMu_mem i hq) l) l)
    (zp_mem_leaves S n [])
  rw [Set.indicator_of_mem hA, lik_allFalse S i q _ (zp_allFalse S n [] (by simp))] at h1
  exact h1

/-! ### Analytic core -/

/-- `∑ q_i log (q_i / δ) ≥ S log (S / (K δ))` for `S = ∑ q_i` (convexity of `x log x`). -/
lemma sum_mul_log_ge {ι : Type*} (s : Finset ι) {q : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i) {δ : ℝ}
    (hδ : 0 < δ) :
    (∑ i ∈ s, q i) * Real.log ((∑ i ∈ s, q i) / (s.card * δ)) ≤
      ∑ i ∈ s, q i * Real.log (q i / δ) := by
  set Sm := ∑ i ∈ s, q i with hS
  have hS0 : 0 ≤ Sm := sum_nonneg hq
  rcases hS0.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (sum_eq_zero_iff_of_nonneg hq).mp h0.symm
    rw [← h0, zero_mul]
    exact le_of_eq (sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]).symm
  · have hcard : 0 < (s.card : ℝ) := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp [hS] at hpos
      · exact_mod_cast hne.card_pos
    set c := Sm / s.card with hc
    have hc0 : 0 < c := div_pos hpos hcard
    have hterm : ∀ i ∈ s, q i * Real.log (c / δ) + q i - c ≤ q i * Real.log (q i / δ) := by
      intro i hi
      rcases (hq i hi).eq_or_lt with h0 | hqi
      · rw [← h0]
        simp only [zero_mul, zero_add, zero_sub]
        linarith
      · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hqi hc0)
        rw [Real.log_div hqi.ne' hc0.ne', inv_div] at h1
        rw [Real.log_div hqi.ne' hδ.ne', Real.log_div hc0.ne' hδ.ne']
        have h2 : q i * (1 - c / q i) = q i - c := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left h1 hqi.le]
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at hsum
    have e1 : (s.card : ℝ) * c = Sm := by
      rw [hc]
      field_simp
    have e2 : Sm / (s.card * δ) = c / δ := by
      rw [hc]
      field_simp
    rw [e2]
    linarith

/-- Tangent-line form of the conditional Jensen step in the proof of `thm:c10-lower`: from
`E[1_A e^{-d N}] ≤ δ` one gets `P(A) log (P(A)/δ) ≤ d E[N]`. -/
lemma jensen_tangent (ν : Measure Sd) [IsProbabilityMeasure ν] {A : Set Sd}
    (hA : MeasurableSet A) {N : Sd → ℝ} (hN : Measurable N) (hN0 : ∀ s, 0 ≤ N s) {C : ℝ}
    (hNC : ∀ s, N s ≤ C) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (h : ∫ s, A.indicator (fun s => Real.exp (-(d * N s))) s ∂ν ≤ δ) :
    ν.real A * Real.log (ν.real A / δ) ≤ d * ∫ s, N s ∂ν := by
  have hNint : Integrable N ν :=
    Integrable.of_mem_Icc 0 C hN.aemeasurable (Filter.Eventually.of_forall fun s => ⟨hN0 s, hNC s⟩)
  have hINint : Integrable (A.indicator N) ν := hNint.indicator hA
  have hm_le : ∫ s, A.indicator N s ∂ν ≤ ∫ s, N s ∂ν :=
    integral_mono hINint hNint fun s => Set.indicator_le_self' (fun _ _ => hN0 s) s
  have hm0 : 0 ≤ ∫ s, A.indicator N s ∂ν :=
    integral_nonneg fun s => Set.indicator_nonneg (fun s _ => hN0 s) s
  have hq0 : 0 ≤ ν.real A := measureReal_nonneg
  rcases hq0.eq_or_lt with h0 | hq
  · rw [← h0, zero_mul]
    exact mul_nonneg hd.le (hm0.trans hm_le)
  · set mA := ∫ s, A.indicator N s ∂ν with hmA
    set x0 := d * mA / ν.real A with hx0
    have hone : Integrable (A.indicator (fun _ => (1 : ℝ))) ν :=
      (integrable_const (1 : ℝ)).indicator hA
    have hlow : ∫ s, Real.exp (-x0) *
        ((1 + x0) * A.indicator (fun _ => (1 : ℝ)) s - d * A.indicator N s) ∂ν ≤
        ∫ s, A.indicator (fun s => Real.exp (-(d * N s))) s ∂ν := by
      refine integral_mono ((((hone.const_mul (1 + x0)).sub (hINint.const_mul d))).const_mul _)
        ?_ fun s => ?_
      · refine Integrable.indicator ?_ hA
        exact Integrable.of_mem_Icc 0 1 (hN.const_mul d).neg.exp.aemeasurable
          (Filter.Eventually.of_forall fun s => ⟨(Real.exp_pos _).le, by
            rw [Real.exp_le_one_iff]
            have := mul_nonneg hd.le (hN0 s)
            linarith⟩)
      · by_cases hs : s ∈ A
        · simp only [Set.indicator_of_mem hs, mul_one]
          have h1 := Real.add_one_le_exp (x0 - d * N s)
          have e : Real.exp (-(d * N s)) = Real.exp (-x0) * Real.exp (x0 - d * N s) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        · simp [Set.indicator_of_notMem hs]
    have hval : ∫ s, Real.exp (-x0) *
        ((1 + x0) * A.indicator (fun _ => (1 : ℝ)) s - d * A.indicator N s) ∂ν =
        Real.exp (-x0) * ν.real A := by
      rw [integral_const_mul, integral_sub (hone.const_mul _) (hINint.const_mul _),
        integral_const_mul, integral_const_mul]
      have e1 : ∫ s, A.indicator (fun _ => (1 : ℝ)) s ∂ν = ν.real A := by
        exact integral_indicator_one (μ := ν) hA
      rw [e1, ← hmA]
      have e2 : x0 * ν.real A = d * mA := by
        rw [hx0]
        field_simp
      congr 1
      linarith
    have hδq : Real.exp (-x0) * ν.real A ≤ δ := by
      rw [← hval]
      exact hlow.trans h
    have hlog : Real.log (ν.real A / δ) ≤ x0 := by
      rw [Real.log_le_iff_le_exp (div_pos hq hδ), div_le_iff₀ hδ]
      have h1 : ν.real A = Real.exp x0 * (Real.exp (-x0) * ν.real A) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hδq (Real.exp_pos _).le
    have e2 : x0 * ν.real A = d * mA := by
      rw [hx0]
      field_simp
    calc ν.real A * Real.log (ν.real A / δ) ≤ ν.real A * x0 :=
          mul_le_mul_of_nonneg_left hlog hq.le
      _ = d * mA := by rw [mul_comm, e2]
      _ ≤ d * ∫ s, N s ∂ν := mul_le_mul_of_nonneg_left hm_le hd.le

/-- Counting: `∑_i P(E, a ≠ i) = (K - 1) P(E)`. -/
lemma sum_measureReal_ne [Fintype Z] (ν : Measure Sd) [IsFiniteMeasure ν] {E : Set Sd}
    (hE : MeasurableSet E) {a : Sd → Z} (ha : ∀ i, MeasurableSet {s | a s = i}) :
    ∑ i : Z, ν.real (E ∩ {s | a s ≠ i}) = ((Fintype.card Z : ℝ) - 1) * ν.real E := by
  have h1 : ∀ i : Z, ν.real (E ∩ {s | a s ≠ i}) = ν.real E - ν.real (E ∩ {s | a s = i}) := by
    intro i
    have hd : Disjoint (E ∩ {s | a s = i}) (E ∩ {s | a s ≠ i}) := by
      rw [Set.disjoint_left]
      rintro s ⟨_, h1⟩ ⟨_, h2⟩
      exact h2 h1
    have hu : (E ∩ {s | a s = i}) ∪ (E ∩ {s | a s ≠ i}) = E := by
      ext s
      by_cases h : a s = i <;> simp [h]
    have := measureReal_union (μ := ν) hd (hE.inter (ha i).compl)
    rw [hu] at this
    linarith
  have h2 : ∑ i : Z, ν.real (E ∩ {s | a s = i}) = ν.real E := by
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset Z)) fun i => E ∩ {s | a s = i} := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      rintro s ⟨_, h1⟩ ⟨_, h2⟩
      exact hij (h1.symm.trans h2)
    have := measureReal_biUnion_finset (μ := ν) hpd fun i _ => hE.inter (ha i)
    rw [← this]
    congr 1
    ext s
    simp
  simp_rw [h1]
  rw [sum_sub_distrib, h2]
  simp
  ring

variable [Fintype Z]

omit [DecidableEq Z] [Fintype Z] in
lemma measurableSet_stopAt (R : RSampler Z Sd) (n : ℕ) :
    MeasurableSet {s | (R.run s).stop (zp (R.run s) n []) = true} :=
  measurableSet_fiber_comp (p := fun s => zp (R.run s) n []) (measurableSet_zp R n [])
    (P := fun s l => (R.run s).stop l = true) fun l => R.meas_stop l

omit [DecidableEq Z] [Fintype Z] in
lemma stopAt_mono (R : RSampler Z Sd) :
    Monotone fun n => {s | (R.run s).stop (zp (R.run s) n []) = true} := by
  intro n k hnk s hs
  show (R.run s).stop (zp (R.run s) k []) = true
  rw [zp_stop_mono _ hnk [] hs]
  exact hs

omit [DecidableEq Z] [Fintype Z] in
/-- Under the all-zero instance, the probability of ever stopping is the indicator that the
all-zero transcript stops. -/
lemma probInf_zero_univ (S : Sampler Z) :
    probInf S (fun _ => (0 : ℝ)) Set.univ =
      {S' : Sampler Z | ∃ n, S'.stop (zp S' n []) = true}.indicator (fun _ => (1 : ℝ)) S := by
  have hμ : ∀ z : Z, (fun _ : Z => (0 : ℝ)) z ∈ Set.Icc (0 : ℝ) 1 := fun _ => by simp
  have hval : ∀ n, prob S (fun _ => (0 : ℝ)) n (Set.univ ∩ stopSet S) =
      if S.stop (zp S n []) = true then 1 else 0 := by
    intro n
    rw [prob_zero S (fun _ => rfl)]
    by_cases hs : S.stop (zp S n []) = true
    · rw [Set.indicator_of_mem (by exact ⟨trivial, hs⟩)]
      simp [hs]
    · rw [Set.indicator_of_notMem (by rintro ⟨_, h⟩; exact hs h)]
      simp [hs]
  unfold probInf
  by_cases hex : ∃ n, S.stop (zp S n []) = true
  · rw [Set.indicator_of_mem (by exact hex)]
    obtain ⟨n0, hn0⟩ := hex
    refine le_antisymm (ciSup_le fun n => prob_le_one' S hμ n _) ?_
    have h1 := prob_le_probInf' S hμ n0 Set.univ
    rw [hval n0] at h1
    simpa [hn0, probInf] using h1
  · rw [Set.indicator_of_notMem (by exact hex)]
    have : ∀ n, prob S (fun _ => (0 : ℝ)) n (Set.univ ∩ stopSet S) = 0 := by
      intro n
      rw [hval n]
      have : ¬ S.stop (zp S n []) = true := fun h => hex ⟨n, h⟩
      simp [this]
    simp_rw [this]
    simp

/-- The finite-horizon inequality behind `thm:c11-lower`: with `p_n` the probability that the
all-zero run has stopped by round `n`,
`(K-1) p_n log ((K-1) p_n / (K δ)) ≤ d E_0[τ ∧ n]`, `d = -log (1 - 2ε)`. -/
theorem c11_lower_step (ν : Measure Sd) [IsProbabilityMeasure ν] (R : RSampler Z Sd)
    {dec : Sd → List Bool → Z} (hdec : ∀ l a, MeasurableSet {s | dec s l = a})
    {ε δ B : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ)
    (hsafe : ∀ i : Z, rprobInf ν R (altMu i (2 * ε)) (fun s => {l | dec s l ≠ i}) ≤ δ)
    (n : ℕ) (hB : rexpTime ν R (fun _ => 0) n ≤ B) :
    ((Fintype.card Z : ℝ) - 1) * ν.real {s | (R.run s).stop (zp (R.run s) n []) = true} *
      Real.log (((Fintype.card Z : ℝ) - 1) *
        ν.real {s | (R.run s).stop (zp (R.run s) n []) = true} / (Fintype.card Z * δ)) ≤
      -Real.log (1 - 2 * ε) * B := by
  have hp0 : 0 < 1 - 2 * ε := by linarith
  have hp1 : 1 - 2 * ε < 1 := by linarith
  have hd : 0 < -Real.log (1 - 2 * ε) := by
    have := Real.log_neg hp0 hp1
    linarith
  have hq : (2 * ε) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hEm := measurableSet_stopAt R n
  have ham : ∀ i : Z, MeasurableSet {s | dec s (zp (R.run s) n []) = i} := fun i =>
    measurableSet_fiber_comp (p := fun s => zp (R.run s) n []) (measurableSet_zp R n [])
      (P := fun s l => dec s l = i) fun l => hdec l i
  have hNm : ∀ i : Z, Measurable fun s => (cnt (R.run s) i (zp (R.run s) n []) : ℝ) := fun i =>
    measurable_fiber_comp (p := fun s => zp (R.run s) n []) (measurableSet_zp R n [])
      (f := fun s l => (cnt (R.run s) i l : ℝ)) fun l => measurable_cnt R i l
  have hsumN : ∀ s, ∑ i : Z, (cnt (R.run s) i (zp (R.run s) n []) : ℝ) =
      ((zp (R.run s) n []).length : ℝ) := by
    intro s
    exact_mod_cast sum_cnt (R.run s) (zp (R.run s) n [])
  have hlen : ∀ s, ((zp (R.run s) n []).length : ℝ) ≤ n := by
    intro s
    have := length_le_of_mem_leaves (R.run s) n [] _ (zp_mem_leaves (R.run s) n [])
    simp only [List.length_nil, zero_add] at this
    exact_mod_cast this
  have hNb : ∀ (i : Z) s, (cnt (R.run s) i (zp (R.run s) n []) : ℝ) ≤ n := by
    intro i s
    refine le_trans ?_ (hlen s)
    rw [← hsumN s]
    exact single_le_sum (f := fun i => (cnt (R.run s) i (zp (R.run s) n []) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  have hNint : ∀ i : Z, Integrable (fun s => (cnt (R.run s) i (zp (R.run s) n []) : ℝ)) ν :=
    fun i => Integrable.of_mem_Icc 0 n (hNm i).aemeasurable
      (Filter.Eventually.of_forall fun s => ⟨Nat.cast_nonneg _, hNb i s⟩)
  -- safety at the alternative `i`
  have hstep : ∀ i : Z,
      ∫ s, ({s | (R.run s).stop (zp (R.run s) n []) = true} ∩
          {s | dec s (zp (R.run s) n []) = i}ᶜ).indicator
        (fun s => Real.exp (-(-Real.log (1 - 2 * ε) *
          (cnt (R.run s) i (zp (R.run s) n []) : ℝ)))) s ∂ν ≤ δ := by
    intro i
    have hμ := altMu_mem i hq
    have hint : Integrable
        (fun s => probInf (R.run s) (altMu i (2 * ε)) {l | dec s l ≠ i}) ν :=
      Integrable.of_mem_Icc 0 1
        (measurable_probInf R _ (seedEvent_dec hdec fun a => a ≠ i)).aemeasurable
        (Filter.Eventually.of_forall fun s =>
          ⟨probInf_nonneg' _ hμ _, probInf_le_one' _ hμ _⟩)
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun s =>
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s) hint
      (Filter.Eventually.of_forall fun s => ?_)) (hsafe i)
    by_cases hs : s ∈ {s | (R.run s).stop (zp (R.run s) n []) = true} ∩
        {s | dec s (zp (R.run s) n []) = i}ᶜ
    · rw [Set.indicator_of_mem hs]
      obtain ⟨hs1, hs2⟩ := hs
      have e : Real.exp (-(-Real.log (1 - 2 * ε) * (cnt (R.run s) i (zp (R.run s) n []) : ℝ))) =
          (1 - 2 * ε) ^ cnt (R.run s) i (zp (R.run s) n []) := by
        have : -(-Real.log (1 - 2 * ε) * (cnt (R.run s) i (zp (R.run s) n []) : ℝ)) =
            (cnt (R.run s) i (zp (R.run s) n []) : ℝ) * Real.log (1 - 2 * ε) := by ring
        rw [this, Real.exp_nat_mul, Real.exp_log hp0]
      rw [e]
      exact (prob_alt_ge (R.run s) i hq n ({l | dec s l ≠ i} ∩ stopSet (R.run s))
        ⟨hs2, hs1⟩).trans (prob_le_probInf' _ hμ n _)
    · rw [Set.indicator_of_notMem hs]
      exact probInf_nonneg' _ hμ _
  have hj : ∀ i : Z,
      ν.real ({s | (R.run s).stop (zp (R.run s) n []) = true} ∩
          {s | dec s (zp (R.run s) n []) ≠ i}) *
        Real.log (ν.real ({s | (R.run s).stop (zp (R.run s) n []) = true} ∩
          {s | dec s (zp (R.run s) n []) ≠ i}) / δ) ≤
      -Real.log (1 - 2 * ε) * ∫ s, (cnt (R.run s) i (zp (R.run s) n []) : ℝ) ∂ν := fun i =>
    jensen_tangent ν (hEm.inter (ham i).compl) (hNm i) (fun _ => Nat.cast_nonneg _) (hNb i) hd hδ
      (hstep i)
  have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset Z)) => hj i
  rw [← mul_sum, ← integral_finsetSum _ fun i _ => hNint i] at hsum
  simp_rw [hsumN] at hsum
  have htime : ∫ s, ((zp (R.run s) n []).length : ℝ) ∂ν = rexpTime ν R (fun _ => 0) n := by
    unfold rexpTime
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    exact (expTime_zero (R.run s) (fun _ => rfl) n).symm
  rw [htime] at hsum
  have hconv := sum_mul_log_ge (univ : Finset Z)
    (q := fun i => ν.real ({s | (R.run s).stop (zp (R.run s) n []) = true} ∩
      {s | dec s (zp (R.run s) n []) ≠ i})) (fun _ _ => measureReal_nonneg) hδ
  rw [sum_measureReal_ne ν hEm ham, card_univ] at hconv
  exact hconv.trans (hsum.trans (mul_le_mul_of_nonneg_left hB hd.le))

/-- **A `K`-terminal deterministic-instance lower bound (`thm:c11-lower`, `eq:c11-lower`).**
The actions are the `K ≥ 2` singleton retained sets (the answer `dec` is a terminal),
`0 < ε ≤ 1/4`, `0 < δ < 1/2`.  A randomised adaptive procedure that returns a wrong terminal with
probability at most `δ` at each alternative "terminal `i` is Bernoulli`(2ε)`, the others are
identically zero" (these alternatives belong to the bounded i.i.d. class, and every answer other
than `i` has regret `2ε > ε` there), and that returns almost surely at the all-zero instance,
has `E_0 τ ≥ (K-1) log ((K-1)/(K δ)) / (-log (1-2ε)) ≥ (K-1)/(4ε) · log (1/(2δ))`.
`E_0 τ ≤ B` is expressed as `E_0[τ ∧ n] ≤ B` for all `n`; all observations are counted. -/
theorem c11_lower (ν : Measure Sd) [IsProbabilityMeasure ν] (R : RSampler Z Sd)
    {dec : Sd → List Bool → Z} (hdec : ∀ l a, MeasurableSet {s | dec s l = a})
    {ε δ B : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hK : 2 ≤ Fintype.card Z)
    (hsafe : ∀ i : Z, rprobInf ν R (altMu i (2 * ε)) (fun s => {l | dec s l ≠ i}) ≤ δ)
    (hret : rprobInf ν R (fun _ => 0) (fun _ => Set.univ) = 1)
    (hB : ∀ n, rexpTime ν R (fun _ => 0) n ≤ B) :
    ((Fintype.card Z : ℝ) - 1) * Real.log (((Fintype.card Z : ℝ) - 1) / (Fintype.card Z * δ)) /
        (-Real.log (1 - 2 * ε)) ≤ B ∧
    ((Fintype.card Z : ℝ) - 1) / (4 * ε) * Real.log (1 / (2 * δ)) ≤
      ((Fintype.card Z : ℝ) - 1) * Real.log (((Fintype.card Z : ℝ) - 1) / (Fintype.card Z * δ)) /
        (-Real.log (1 - 2 * ε)) := by
  have hp0 : 0 < 1 - 2 * ε := by linarith
  have hp1 : 1 - 2 * ε < 1 := by linarith
  have hd : 0 < -Real.log (1 - 2 * ε) := by
    have := Real.log_neg hp0 hp1
    linarith
  have hK' : (2 : ℝ) ≤ Fintype.card Z := by exact_mod_cast hK
  have hc : 0 < (Fintype.card Z : ℝ) - 1 := by linarith
  constructor
  · rw [div_le_iff₀ hd, mul_comm B]
    -- the probability of having stopped by round `n` tends to one
    have hU : ν (⋃ n, {s | (R.run s).stop (zp (R.run s) n []) = true}) = 1 := by
      have hUm : MeasurableSet (⋃ n, {s | (R.run s).stop (zp (R.run s) n []) = true}) :=
        MeasurableSet.iUnion fun n => measurableSet_stopAt R n
      have h1 : rprobInf ν R (fun _ => 0) (fun _ => Set.univ) =
          ν.real (⋃ n, {s | (R.run s).stop (zp (R.run s) n []) = true}) := by
        unfold rprobInf
        rw [← integral_indicator_one hUm]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        show probInf (R.run s) (fun _ => (0 : ℝ)) Set.univ = _
        rw [probInf_zero_univ]
        by_cases hs : ∃ n, (R.run s).stop (zp (R.run s) n []) = true
        · rw [Set.indicator_of_mem (by exact hs), Set.indicator_of_mem (by simpa using hs)]
          rfl
        · rw [Set.indicator_of_notMem (by exact hs), Set.indicator_of_notMem (by simpa using hs)]
      rw [h1] at hret
      have := (ENNReal.toReal_eq_one_iff _).mp hret
      exact this
    have ht0 := tendsto_measure_iUnion_atTop (μ := ν) (stopAt_mono R)
    rw [hU] at ht0
    have ht : Tendsto (fun n => ν.real {s | (R.run s).stop (zp (R.run s) n []) = true}) atTop
        (𝓝 1) := by
      have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht0
      rw [ENNReal.toReal_one] at h2
      exact h2.congr fun _ => rfl
    have hlim : Tendsto (fun n =>
        ((Fintype.card Z : ℝ) - 1) * ν.real {s | (R.run s).stop (zp (R.run s) n []) = true} *
        Real.log (((Fintype.card Z : ℝ) - 1) *
          ν.real {s | (R.run s).stop (zp (R.run s) n []) = true} / (Fintype.card Z * δ))) atTop
        (𝓝 (((Fintype.card Z : ℝ) - 1) * 1 *
          Real.log (((Fintype.card Z : ℝ) - 1) * 1 / (Fintype.card Z * δ)))) := by
      have h1 := ht.const_mul ((Fintype.card Z : ℝ) - 1)
      refine h1.mul (Filter.Tendsto.log (h1.div_const _) ?_)
      have : 0 < ((Fintype.card Z : ℝ) - 1) * 1 / (Fintype.card Z * δ) := by positivity
      exact this.ne'
    rw [mul_one] at hlim
    exact le_of_tendsto' hlim fun n => c11_lower_step ν R hdec hε hε4 hδ hsafe n (hB n)
  · have hL0 : 0 ≤ Real.log (1 / (2 * δ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hLL : Real.log (1 / (2 * δ)) ≤
        Real.log (((Fintype.card Z : ℝ) - 1) / (Fintype.card Z * δ)) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hd4 : -Real.log (1 - 2 * ε) ≤ 4 * ε := by
      have h1 := Real.one_sub_inv_le_log_of_pos hp0
      have h2 : (1 - 2 * ε)⁻¹ ≤ 1 + 4 * ε := by
        rw [inv_le_iff_one_le_mul₀ hp0]
        nlinarith
      linarith
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg hc.le (hL0.trans hLL)) (mul_le_mul_of_nonneg_left hLL hc.le) hd hd4

/-- **A deterministic-instance lower bound (`thm:c10-lower`, `eq:c10-lower`).**  Two terminals and
the two singleton retained actions, `0 < ε ≤ 1/4`, `0 < δ < 1/2`.  A randomised adaptive procedure
that is `δ`-safe at the two alternatives "one terminal is Bernoulli`(2ε)`, the other identically
zero" and returns almost surely at the all-zero instance has
`E_0 τ ≥ log (1/(2δ)) / (8 ε)`. -/
theorem c10_lower (ν : Measure Sd) [IsProbabilityMeasure ν] (R : RSampler Bool Sd)
    {dec : Sd → List Bool → Bool} (hdec : ∀ l a, MeasurableSet {s | dec s l = a})
    {ε δ B : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hsafe : ∀ i : Bool, rprobInf ν R (altMu i (2 * ε)) (fun s => {l | dec s l ≠ i}) ≤ δ)
    (hret : rprobInf ν R (fun _ => 0) (fun _ => Set.univ) = 1)
    (hB : ∀ n, rexpTime ν R (fun _ => 0) n ≤ B) :
    Real.log (1 / (2 * δ)) / (8 * ε) ≤ B := by
  obtain ⟨h1, h2⟩ := c11_lower ν R hdec hε hε4 hδ hδ2 (by simp) hsafe hret hB
  have h3 := h2.trans h1
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  have hL0 : 0 ≤ Real.log (1 / (2 * δ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ h3
  have e : ((2 : ℝ) - 1) / (4 * ε) * Real.log (1 / (2 * δ)) = Real.log (1 / (2 * δ)) / (4 * ε) := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_left hL0 (by positivity) (by linarith)

end Lower

/-! ## Safety of the combined validator (`thm:c10-safety`) -/

section Safety

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The offending outsider of a wrong action.**  If the retained set `S` is not
`ε`-correct for `θ` (`max_i θ_i - max_{y ∈ S} θ_y > ε`), some outsider `z ∉ S` has true mixture
contrast `g_z·θ = θ_z - ∑_y p_y θ_y > ε` for every mixture `p ∈ Δ(S)`. -/
lemma offending_contrast {ι : Type*} [Fintype ι] {θ : ι → ℝ} {S : Finset ι} {ε : ℝ} (hε : 0 ≤ ε)
    (hwrong : ¬ ∀ i, ∃ y ∈ S, θ i ≤ θ y + ε) :
    ∃ z ∉ S, ∀ p : ι → ℝ, (∀ y, 0 ≤ p y) → (∀ y ∉ S, p y = 0) → ∑ y, p y = 1 →
      ε < θ z - ∑ y, p y * θ y := by
  simp only [not_forall, not_exists, not_and, not_le] at hwrong
  obtain ⟨z, hz⟩ := hwrong
  refine ⟨z, fun hzS => by linarith [hz z hzS], fun p hp0 hpS hp1 => ?_⟩
  have hterm : ∀ y, 0 ≤ p y * (θ z - ε - θ y) := by
    intro y
    by_cases hy : y ∈ S
    · exact mul_nonneg (hp0 y) (by linarith [hz y hy])
    · rw [hpS y hy, zero_mul]
  have hex : ∃ y ∈ (univ : Finset ι), 0 < p y * (θ z - ε - θ y) := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hp : ∀ y, p y = 0 := by
      intro y
      by_cases hy : y ∈ S
      · have h1 := hcon y (mem_univ y)
        have h2 : 0 < θ z - ε - θ y := by linarith [hz y hy]
        have h3 := le_antisymm h1 (hterm y)
        rcases mul_eq_zero.mp h3 with h | h
        · exact h
        · linarith
      · exact hpS y hy
    simp [hp] at hp1
  have hpos := sum_pos' (fun y _ => hterm y) hex
  have e : ∑ y, p y * (θ z - ε - θ y) = (θ z - ε) * ∑ y, p y - ∑ y, p y * θ y := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [hp1, mul_one] at e
  linarith

lemma measure_le_of_measureReal_le [IsFiniteMeasure μ] {X H : Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (h : μ.real X ≤ c * μ.real H) : μ X ≤ ENNReal.ofReal c * μ H :=
  calc μ X = ENNReal.ofReal (μ.real X) := (ofReal_measureReal (measure_ne_top μ X)).symm
    _ ≤ ENNReal.ofReal (c * μ.real H) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal c * μ H := by
        rw [ENNReal.ofReal_mul hc, ofReal_measureReal (measure_ne_top μ H)]

/-- Additivity over the (frozen) block length: a bound on every cell `{len = k}` of an event `W`
gives the bound on `W`.  No error budget is spent on the cells. -/
lemma measure_inter_le_of_cells {W A : Set Ω} (hW : MeasurableSet[m0] W) {κ : Type*}
    [Countable κ] {len : Ω → κ} (hlen : ∀ k, MeasurableSet[m0] {ω | len ω = k}) {c : ℝ≥0∞}
    (h : ∀ k, μ ((W ∩ {ω | len ω = k}) ∩ A) ≤ c * μ (W ∩ {ω | len ω = k})) :
    μ (W ∩ A) ≤ c * μ W := by
  have e1 : W ∩ A = ⋃ k, (W ∩ {ω | len ω = k}) ∩ A := by
    ext ω
    simp
  have e2 : W = ⋃ k, W ∩ {ω | len ω = k} := by
    ext ω
    simp
  calc μ (W ∩ A) = μ (⋃ k, (W ∩ {ω | len ω = k}) ∩ A) := congrArg μ e1
    _ ≤ ∑' k, μ ((W ∩ {ω | len ω = k}) ∩ A) := measure_iUnion_le _
    _ ≤ ∑' k, c * μ (W ∩ {ω | len ω = k}) := tsum_le_tsum h
    _ = c * ∑' k, μ (W ∩ {ω | len ω = k}) := ENNReal.tsum_mul_left
    _ = c * μ (⋃ k, W ∩ {ω | len ω = k}) := by
        rw [measure_iUnion (fun i j hij => Set.disjoint_left.mpr
          fun ω (h1 : ω ∈ W ∩ {ω | len ω = i}) (h2 : ω ∈ W ∩ {ω | len ω = j}) =>
            hij (h1.2.symm.trans h2.2)) fun k => hW.inter (hlen k)]
    _ = c * μ W := by rw [← e2]

variable [IsFiniteMeasure μ]

/-- `hoeffding_tail` on events of the conditioning history. -/
theorem hoeffding_tail_measure (ℱ : Filtration ℕ m0) {Y m a : ℕ → Ω → ℝ}
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (ham : ∀ t, Measurable[ℱ 0] (a t)) (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {H : Set Ω} (hH : MeasurableSet[ℱ 0] H) :
    μ.real ({ω | 0 < ∑ t ∈ range n, a t ω ^ 2 ∧ RH (∑ t ∈ range n, a t ω ^ 2) T ≤
        ∑ t ∈ range n, a t ω * (m t ω - Y t ω)} ∩ H) ≤ Real.exp (-T) * μ.real H := by
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le 0) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hv' : Measurable fun ω => ∑ t ∈ range n, a t ω ^ 2 :=
    Finset.measurable_sum _ fun t _ => (ha' t).pow_const 2
  have hR' : Measurable fun ω => RH (∑ t ∈ range n, a t ω ^ 2) T :=
    ((hv'.mul_const T).div_const 2).sqrt
  have hSm : Measurable fun ω => ∑ t ∈ range n, a t ω * (m t ω - Y t ω) :=
    Finset.measurable_sum _ fun t _ => (ha' t).mul ((hm' t).sub (hY' t))
  have hEm : MeasurableSet {ω | 0 < ∑ t ∈ range n, a t ω ^ 2 ∧
      RH (∑ t ∈ range n, a t ω ^ 2) T ≤ ∑ t ∈ range n, a t ω * (m t ω - Y t ω)} :=
    MeasurableSet.inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hv' :
        MeasurableSet {ω | (0 : ℝ) < ∑ t ∈ range n, a t ω ^ 2})
      (measurableSet_le hR' hSm)
  exact measureReal_inter_le_of_condExp (ℱ.le 0) hEm
    (hoeffding_tail ℱ hYm hY hmm hm hmean ham n hT) hH

/-- `lem:c10-empirical`, `eq:c10-one-radius`, on events of the conditioning history: for every
`H ∈ ℋ = ℱ 0`, `P({g·θ - μ̂ ≥ λ Q + T/λ} ∩ H) ≤ e^{-T} P(H)`. -/
theorem c10_empirical_tail_measure (ℱ : Filtration ℕ m0) {Y m a c : ℕ → Ω → ℝ} {lamb : Ω → ℝ}
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (ham : ∀ t, Measurable[ℱ t] (a t)) (hlm : Measurable[ℱ 0] lamb) (hl0 : ∀ ω, 0 < lamb ω)
    (hla : ∀ t ω, lamb ω * |a t ω| ≤ 1 / 2)
    (hcm : ∀ t, Measurable[ℱ t] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (T : ℝ)
    {H : Set Ω} (hH : MeasurableSet[ℱ 0] H) :
    μ.real ({ω | lamb ω * (∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2) + T / lamb ω ≤
        ∑ t ∈ range n, a t ω * (m t ω - Y t ω)} ∩ H) ≤ Real.exp (-T) * μ.real H := by
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le t) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hc' : ∀ t, Measurable (c t) := fun t => (hcm t).mono (ℱ.le t) le_rfl
  have hl' : Measurable lamb := hlm.mono (ℱ.le 0) le_rfl
  have hQm : Measurable fun ω => ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 :=
    Finset.measurable_sum _ fun t _ => ((ha' t).pow_const 2).mul (((hY' t).sub (hc' t)).pow_const 2)
  have hSm : Measurable fun ω => ∑ t ∈ range n, a t ω * (m t ω - Y t ω) :=
    Finset.measurable_sum _ fun t _ => (ha' t).mul ((hm' t).sub (hY' t))
  exact measureReal_inter_le_of_condExp (ℱ.le 0)
    (measurableSet_le ((hl'.mul hQm).add (measurable_const.div hl')) hSm)
    (c10_empirical_tail ℱ hYm hY hmm hm hmean ham hlm hl0 hla hcm hc n T) hH

/-- **A false combined upper bound for one frozen contrast.**  `W ∈ ℋ = ℱ 0` is an event of the
planning history on which the frozen contrast with raw coefficients `a t` (block length `len`,
both frozen) has positive `v` and range bound `|a t| ≤ b`.  Then the probability of `W` and
`g·θ - μ̂ > min {R_H(T), R_E(T)}` is at most `(j+2) e^{-T} P(W)`: one Hoeffding choice and `j+1`
grid choices (`lem:c9-hoeffding`, `lem:c10-empirical`). -/
theorem c10_block_tail (ℱ : Filtration ℕ m0) {Y m a c : ℕ → Ω → ℝ} {b : Ω → ℝ} {len : Ω → ℕ}
    {W : Set Ω} {T : ℝ} (j : ℕ)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (ham : ∀ t, Measurable[ℱ 0] (a t))
    (hcm : ∀ t, Measurable[ℱ 0] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hbm : Measurable[ℱ 0] b) (hlen : ∀ k, MeasurableSet[ℱ 0] {ω | len ω = k})
    (hW : MeasurableSet[ℱ 0] W) (hT : 0 ≤ T)
    (hWb : ∀ ω ∈ W, 0 < b ω ∧ ∀ t < len ω, |a t ω| ≤ b ω)
    (hWv : ∀ ω ∈ W, 0 < ∑ t ∈ range (len ω), a t ω ^ 2) :
    μ (W ∩ {ω | min (RH (∑ t ∈ range (len ω), a t ω ^ 2) T)
          (RE (b ω) (∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j) <
        ∑ t ∈ range (len ω), a t ω * (m t ω - Y t ω)}) ≤
      ENNReal.ofReal ((j + 2) * Real.exp (-T)) * μ W := by
  refine measure_inter_le_of_cells (ℱ.le 0 _ hW) (fun k => ℱ.le 0 _ (hlen k)) fun k => ?_
  have hH : MeasurableSet[ℱ 0] (W ∩ {ω | len ω = k}) := hW.inter (hlen k)
  refine measure_le_of_measureReal_le (by positivity) ?_
  -- clipped coefficients and the grid, defined for every `ω`
  set a' : ℕ → Ω → ℝ := fun t ω => if 0 < b ω then max (-b ω) (min (b ω) (a t ω)) else 0 with ha'
  set l' : ℕ → Ω → ℝ := fun i ω => if 0 < b ω then lam (b ω) i else 1 with hl'
  have hbpos : MeasurableSet[ℱ 0] {ω | 0 < b ω} := measurableSet_lt measurable_const hbm
  have ha'm : ∀ t, Measurable[ℱ 0] (a' t) := fun t =>
    Measurable.ite hbpos (hbm.neg.max (hbm.min (ham t))) measurable_const
  have hl'm : ∀ i, Measurable[ℱ 0] (l' i) := by
    intro i
    refine Measurable.ite hbpos ?_ measurable_const
    show Measurable[ℱ 0] fun ω => 1 / (2 * b ω * 2 ^ i)
    exact ((hbm.const_mul 2).mul_const (2 ^ i)).const_div 1
  have hl'0 : ∀ i ω, 0 < l' i ω := by
    intro i ω
    simp only [hl']
    split_ifs with h
    · exact lam_pos h i
    · exact one_pos
  have hl'a : ∀ i t ω, l' i ω * |a' t ω| ≤ 1 / 2 := by
    intro i t ω
    simp only [hl', ha']
    split_ifs with h
    · have h1 : |max (-b ω) (min (b ω) (a t ω))| ≤ b ω :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have h2 : lam (b ω) i * b ω = 1 / (2 * 2 ^ i) := by
        unfold lam
        field_simp
      have h3 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      calc lam (b ω) i * |max (-b ω) (min (b ω) (a t ω))| ≤ lam (b ω) i * b ω :=
            mul_le_mul_of_nonneg_left h1 (lam_pos h i).le
        _ = 1 / (2 * 2 ^ i) := h2
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    · simp
  have hsub : (W ∩ {ω | len ω = k}) ∩ {ω | min (RH (∑ t ∈ range (len ω), a t ω ^ 2) T)
          (RE (b ω) (∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j) <
        ∑ t ∈ range (len ω), a t ω * (m t ω - Y t ω)} ⊆
      ({ω | 0 < ∑ t ∈ range k, a t ω ^ 2 ∧ RH (∑ t ∈ range k, a t ω ^ 2) T ≤
          ∑ t ∈ range k, a t ω * (m t ω - Y t ω)} ∩ (W ∩ {ω | len ω = k})) ∪
      (⋃ i ∈ range (j + 1),
        ({ω | l' i ω * (∑ t ∈ range k, a' t ω ^ 2 * (Y t ω - c t ω) ^ 2) + T / l' i ω ≤
          ∑ t ∈ range k, a' t ω * (m t ω - Y t ω)} ∩ (W ∩ {ω | len ω = k}))) := by
    rintro ω ⟨⟨hωW, hωk⟩, hacc⟩
    have hk : len ω = k := hωk
    obtain ⟨hb0, hab⟩ := hWb ω hωW
    have hv := hWv ω hωW
    have hacc' : min (RH (∑ t ∈ range (len ω), a t ω ^ 2) T)
          (RE (b ω) (∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j) <
        ∑ t ∈ range (len ω), a t ω * (m t ω - Y t ω) := hacc
    rw [hk] at hv hacc' hab
    have haeq : ∀ t ∈ range k, a' t ω = a t ω := by
      intro t ht
      have h1 := abs_le.mp (hab t (mem_range.mp ht))
      simp only [ha', hb0, ↓reduceIte]
      rw [min_eq_right h1.2, max_eq_right h1.1]
    rcases le_total (RH (∑ t ∈ range k, a t ω ^ 2) T)
        (RE (b ω) (∑ t ∈ range k, a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j) with hle | hle
    · rw [min_eq_left hle] at hacc'
      exact Or.inl ⟨⟨hv, hacc'.le⟩, hωW, hωk⟩
    · rw [min_eq_right hle] at hacc'
      obtain ⟨i, hi, hRE⟩ := RE_exists (b ω) (∑ t ∈ range k, a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j
      refine Or.inr (Set.mem_biUnion (mem_range.mpr (Nat.lt_succ_of_le hi)) ⟨?_, hωW, hωk⟩)
      show l' i ω * (∑ t ∈ range k, a' t ω ^ 2 * (Y t ω - c t ω) ^ 2) + T / l' i ω ≤
          ∑ t ∈ range k, a' t ω * (m t ω - Y t ω)
      have e1 : ∑ t ∈ range k, a' t ω ^ 2 * (Y t ω - c t ω) ^ 2 =
          ∑ t ∈ range k, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 :=
        sum_congr rfl fun t ht => by rw [haeq t ht]
      have e2 : ∑ t ∈ range k, a' t ω * (m t ω - Y t ω) =
          ∑ t ∈ range k, a t ω * (m t ω - Y t ω) :=
        sum_congr rfl fun t ht => by rw [haeq t ht]
      have e3 : l' i ω = lam (b ω) i := by simp only [hl', hb0, ↓reduceIte]
      rw [e1, e2, e3, ← hRE]
      exact hacc'.le
  have hct : ∀ t, Measurable[ℱ t] (c t) := fun t => (hcm t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have ha't : ∀ t, Measurable[ℱ t] (a' t) := fun t =>
    (ha'm t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have h1 := hoeffding_tail_measure (μ := μ) ℱ hYm hY hmm hm hmean ham k hT hH
  have h2 : ∀ i ∈ range (j + 1),
      μ.real ({ω | l' i ω * (∑ t ∈ range k, a' t ω ^ 2 * (Y t ω - c t ω) ^ 2) + T / l' i ω ≤
          ∑ t ∈ range k, a' t ω * (m t ω - Y t ω)} ∩ (W ∩ {ω | len ω = k})) ≤
        Real.exp (-T) * μ.real (W ∩ {ω | len ω = k}) := fun i _ =>
    c10_empirical_tail_measure (μ := μ) ℱ hYm hY hmm hm hmean ha't (hl'm i) (hl'0 i) (hl'a i)
      hct hc k T hH
  calc μ.real ((W ∩ {ω | len ω = k}) ∩ {ω | min (RH (∑ t ∈ range (len ω), a t ω ^ 2) T)
          (RE (b ω) (∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j) <
        ∑ t ∈ range (len ω), a t ω * (m t ω - Y t ω)})
      ≤ μ.real (({ω | 0 < ∑ t ∈ range k, a t ω ^ 2 ∧ RH (∑ t ∈ range k, a t ω ^ 2) T ≤
          ∑ t ∈ range k, a t ω * (m t ω - Y t ω)} ∩ (W ∩ {ω | len ω = k})) ∪
        (⋃ i ∈ range (j + 1),
          ({ω | l' i ω * (∑ t ∈ range k, a' t ω ^ 2 * (Y t ω - c t ω) ^ 2) + T / l' i ω ≤
            ∑ t ∈ range k, a' t ω * (m t ω - Y t ω)} ∩ (W ∩ {ω | len ω = k})))) :=
        measureReal_mono hsub
    _ ≤ Real.exp (-T) * μ.real (W ∩ {ω | len ω = k}) +
        ∑ _i ∈ range (j + 1), Real.exp (-T) * μ.real (W ∩ {ω | len ω = k}) :=
        (measureReal_union_le _ _).trans (add_le_add h1
          ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum h2)))
    _ = (j + 2) * Real.exp (-T) * μ.real (W ∩ {ω | len ω = k}) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **One validation block of the combined validator** (the conditional step in the proof of
`thm:c10-safety`).  If moreover the frozen contrast has true value `g·θ = ∑ a_t m_t > ε` on `W`,
the probability of `W` and acceptance `μ̂ + min {R_H(T), R_E(T)} ≤ ε` is at most
`(j+2) e^{-T} P(W)`. -/
theorem c10_block_error (ℱ : Filtration ℕ m0) {Y m a c : ℕ → Ω → ℝ} {b : Ω → ℝ} {len : Ω → ℕ}
    {W : Set Ω} {ε T : ℝ} (j : ℕ)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (ham : ∀ t, Measurable[ℱ 0] (a t))
    (hcm : ∀ t, Measurable[ℱ 0] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hbm : Measurable[ℱ 0] b) (hlen : ∀ k, MeasurableSet[ℱ 0] {ω | len ω = k})
    (hW : MeasurableSet[ℱ 0] W) (hT : 0 ≤ T)
    (hWb : ∀ ω ∈ W, 0 < b ω ∧ ∀ t < len ω, |a t ω| ≤ b ω)
    (hWv : ∀ ω ∈ W, 0 < ∑ t ∈ range (len ω), a t ω ^ 2)
    (hWε : ∀ ω ∈ W, ε < ∑ t ∈ range (len ω), a t ω * m t ω) :
    μ (W ∩ {ω | ∑ t ∈ range (len ω), a t ω * Y t ω +
        min (RH (∑ t ∈ range (len ω), a t ω ^ 2) T)
          (RE (b ω) (∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j) ≤ ε}) ≤
      ENNReal.ofReal ((j + 2) * Real.exp (-T)) * μ W := by
  refine le_trans (measure_mono ?_) (c10_block_tail (μ := μ) ℱ j hYm hY hmm hm hmean ham hcm hc hbm
    hlen hW hT hWb hWv)
  rintro ω ⟨hωW, hacc⟩
  refine ⟨hωW, ?_⟩
  have hε := hWε ω hωW
  have hacc' : ∑ t ∈ range (len ω), a t ω * Y t ω +
      min (RH (∑ t ∈ range (len ω), a t ω ^ 2) T)
        (RE (b ω) (∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j) ≤ ε := hacc
  have hS : ∑ t ∈ range (len ω), a t ω * (m t ω - Y t ω) =
      ∑ t ∈ range (len ω), a t ω * m t ω - ∑ t ∈ range (len ω), a t ω * Y t ω := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  show min (RH (∑ t ∈ range (len ω), a t ω ^ 2) T)
      (RE (b ω) (∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j) <
    ∑ t ∈ range (len ω), a t ω * (m t ω - Y t ω)
  rw [hS]
  linarith

/-- The epoch budget pays for the `j+2` radius choices: `(j+2) e^{-T_j} ≤ α_j` when
`T_j ≥ log ((j+2)/α_j)`, `α_j = δ / ((j+1)(j+2))` (`eq:c10-budget`). -/
lemma c10_budget {δ T : ℝ} (hδ : 0 < δ) (j : ℕ)
    (hT : Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) ≤ T) :
    ((j : ℝ) + 2) * Real.exp (-T) ≤ δ / ((j + 1) * (j + 2)) := by
  have hα : 0 < δ / (((j : ℝ) + 1) * (j + 2)) := by positivity
  have hx : 0 < ((j : ℝ) + 2) / (δ / ((j + 1) * (j + 2))) := by positivity
  have h1 : Real.exp (-T) ≤ ((j + 2) / (δ / ((j + 1) * (j + 2))))⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr hx), Real.log_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ((j : ℝ) + 2) * Real.exp (-T) ≤ (j + 2) * ((j + 2) / (δ / ((j + 1) * (j + 2))))⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = δ / ((j + 1) * (j + 2)) := by
        field_simp

/-- **Ever-error safety with observed-residual tuning (`thm:c10-safety`).**

Model.  Epoch `j` has its validation-block filtration `ℱ j` (`ℱ j 0` is the complete planning
history of the block; `Y j t` are its fresh raw observations, with the bounded conditional-mean
contract `E[Y j t | ℱ j t] = m j t = θ_{I_t}`).  `W j ∈ ℱ j 0` is the event that block `j` is
reached and its frozen action is wrong; on it `a j t` are the frozen raw coefficients
`g_i / N_i` of the offending outsider's contrast (`offending_contrast`), so that
`∑ a_t m_t = g·θ > ε`, `v = ∑ a_t² > 0`, and `b j` bounds the raw coefficients; `c j t` is the
frozen pilot centre of observation `t`; the block length `len j` is frozen but otherwise an
arbitrary function of the history.  `T j ≥ log ((j+2)/α_j)`.  The action is returned at epoch
`j` only if this contrast passes `μ̂ + min {R_H(T_j), R_E(T_j)} ≤ ε` (`eq:c10-test`).

Conclusion: the probability of ever returning an incorrect action is at most `δ`.  No union
over outsiders is taken, and nothing is assumed about dependence between blocks. -/
theorem c10_safety [IsProbabilityMeasure μ] (ℱ : ℕ → Filtration ℕ m0)
    {Y m a c : ℕ → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {len : ℕ → Ω → ℕ} {W : ℕ → Set Ω} {ε δ : ℝ}
    {T : ℕ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : ∀ j : ℕ, Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) ≤ T j)
    (hYm : ∀ j t, Measurable[ℱ j (t + 1)] (Y j t)) (hY : ∀ j t ω, Y j t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ j t, Measurable[ℱ j t] (m j t)) (hm : ∀ j t ω, m j t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ j t, μ[Y j t | ℱ j t] =ᵐ[μ] m j t)
    (ham : ∀ j t, Measurable[ℱ j 0] (a j t))
    (hcm : ∀ j t, Measurable[ℱ j 0] (c j t)) (hc : ∀ j t ω, c j t ω ∈ Set.Icc (0 : ℝ) 1)
    (hbm : ∀ j, Measurable[ℱ j 0] (b j)) (hlen : ∀ j k, MeasurableSet[ℱ j 0] {ω | len j ω = k})
    (hW : ∀ j, MeasurableSet[ℱ j 0] (W j))
    (hWb : ∀ j, ∀ ω ∈ W j, 0 < b j ω ∧ ∀ t < len j ω, |a j t ω| ≤ b j ω)
    (hWv : ∀ j, ∀ ω ∈ W j, 0 < ∑ t ∈ range (len j ω), a j t ω ^ 2)
    (hWε : ∀ j, ∀ ω ∈ W j, ε < ∑ t ∈ range (len j ω), a j t ω * m j t ω) :
    μ (⋃ j, W j ∩ {ω | ∑ t ∈ range (len j ω), a j t ω * Y j t ω +
        min (RH (∑ t ∈ range (len j ω), a j t ω ^ 2) (T j))
          (RE (b j ω) (∑ t ∈ range (len j ω), a j t ω ^ 2 * (Y j t ω - c j t ω) ^ 2) (T j) j)
        ≤ ε}) ≤ ENNReal.ofReal δ := by
  refine restart_correct μ hδ.le _ _ subset_rfl fun j => ?_
  have hT0 : 0 ≤ T j := by
    refine le_trans (Real.log_nonneg ?_) (hT j)
    rw [le_div_iff₀ (by positivity), one_mul, div_le_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) * (j + 2) := by nlinarith
    have h2 : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith
    exact hδ1.trans (one_le_mul_of_one_le_of_one_le h2 h1)
  refine (c10_block_error (μ := μ) (ℱ j) j (hYm j) (hY j) (hmm j) (hm j) (hmean j) (ham j)
    (hcm j) (hc j) (hbm j) (hlen j) (hW j) hT0 (hWb j) (hWv j) (hWε j)).trans ?_
  calc ENNReal.ofReal ((j + 2) * Real.exp (-T j)) * μ (W j)
      ≤ ENNReal.ofReal (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * 1 :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (c10_budget hδ j (hT j))) prob_le_one
    _ = ENNReal.ofReal (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := mul_one _

end Safety

/-! ## The adaptive coordinate-precision routine (`lem:c11-single-safety`, `thm:c11-safety`) -/

section C11

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Evaluation mean `c_ℓ = n_ℓ⁻¹ ∑_{k<n_ℓ} Y_k`, `n_ℓ = 2^ℓ` (`eq:c11-single-stats`). -/
noncomputable def stageMean (Y : ℕ → Ω → ℝ) (ℓ : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ range (2 ^ ℓ), Y k ω) / 2 ^ ℓ

/-- Residual sum `Q_ℓ = n_ℓ⁻² ∑_{k<n_ℓ} (Y_k - a_ℓ)²` around the calibration mean
(`eq:c11-single-stats`). -/
noncomputable def stageQ (Y : ℕ → Ω → ℝ) (cal : Ω → ℝ) (ℓ : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ range (2 ^ ℓ), (Y k ω - cal ω) ^ 2) / (2 ^ ℓ) ^ 2

/-- The stage radius `R_ℓ` of `eq:c11-radius` (`b_ℓ = v_ℓ = 1/n_ℓ`). -/
noncomputable def stageR (Y : ℕ → Ω → ℝ) (cal : Ω → ℝ) (T : ℝ) (ℓ : ℕ) (ω : Ω) : ℝ :=
  min (RH (1 / 2 ^ ℓ) T) (RE (1 / 2 ^ ℓ) (stageQ Y cal ℓ ω) T ℓ)

lemma stage_sums (Y : ℕ → Ω → ℝ) (cal : Ω → ℝ) (ℓ : ℕ) (ω : Ω) (θ : ℝ) {s : ℝ}
    (hs : s ^ 2 = 1) :
    ∑ _t ∈ range (2 ^ ℓ), (s / 2 ^ ℓ) ^ 2 = (1 : ℝ) / 2 ^ ℓ ∧
    ∑ t ∈ range (2 ^ ℓ), (s / 2 ^ ℓ) ^ 2 * (Y t ω - cal ω) ^ 2 = stageQ Y cal ℓ ω ∧
    ∑ t ∈ range (2 ^ ℓ), s / 2 ^ ℓ * (θ - Y t ω) = s * (θ - stageMean Y ℓ ω) := by
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_const, card_range, nsmul_eq_mul, div_pow, hs]
    push_cast
    field_simp
  · unfold stageQ
    rw [div_pow, hs, ← mul_sum]
    field_simp
  · unfold stageMean
    rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp

lemma exp_neg_le_inv {x T : ℝ} (hx : 0 < x) (h : Real.log x ≤ T) : Real.exp (-T) ≤ x⁻¹ := by
  rw [← Real.exp_log (inv_pos.mpr hx), Real.log_inv]
  exact Real.exp_le_exp.mpr (by linarith)

section Stage

variable [IsFiniteMeasure μ]

/-- **One stage of `Estimate(i, r, η)` (`lem:c11-single-safety`, the per-stage step).**
Conditional on the stage's calibration block (`ℱ 0`), with `2^ℓ` fresh evaluation observations
of conditional mean `θ`, the two-sided evaluated interval `c_ℓ ± R_ℓ` is false with conditional
probability at most `2 (ℓ+2) e^{-T}`: the `ℓ+1` empirical choices and the one Hoeffding choice,
in each direction. -/
theorem c11_stage_coverage (ℱ : Filtration ℕ m0) {Y : ℕ → Ω → ℝ} {cal : Ω → ℝ} {θ : ℝ} (ℓ : ℕ)
    {T : ℝ} (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] fun _ => θ)
    (hcalm : Measurable[ℱ 0] cal) (hcal : ∀ ω, cal ω ∈ Set.Icc (0 : ℝ) 1) (hT : 0 ≤ T)
    {H : Set Ω} (hH : MeasurableSet[ℱ 0] H) :
    μ (H ∩ {ω | stageR Y cal T ℓ ω < |stageMean Y ℓ ω - θ|}) ≤
      ENNReal.ofReal (2 * ((ℓ + 2) * Real.exp (-T))) * μ H := by
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  have key : ∀ s : ℝ, s ^ 2 = 1 → |s| = 1 →
      μ (H ∩ {ω | stageR Y cal T ℓ ω < s * (θ - stageMean Y ℓ ω)}) ≤
        ENNReal.ofReal ((ℓ + 2) * Real.exp (-T)) * μ H := by
    intro s hs hsa
    have h := c10_block_tail (μ := μ) ℱ (Y := Y) (m := fun _ _ => θ)
      (a := fun _ _ => s / 2 ^ ℓ) (c := fun _ => cal) (b := fun _ => 1 / 2 ^ ℓ)
      (len := fun _ => 2 ^ ℓ) (W := H) (T := T) ℓ hYm hY (fun _ => measurable_const)
      (fun _ _ => hθ) hmean (fun _ => measurable_const) (fun _ => hcalm) (fun _ => hcal)
      measurable_const (fun k => MeasurableSet.const _) hH hT
      (fun ω _ => ⟨by positivity, fun t _ => by
        rw [abs_div, hsa, abs_of_pos h2]⟩)
      (fun ω _ => by
        rw [(stage_sums Y cal ℓ ω θ hs).1]
        positivity)
    refine le_trans (measure_mono ?_) h
    rintro ω ⟨hωH, hω⟩
    refine ⟨hωH, ?_⟩
    obtain ⟨e1, e2, e3⟩ := stage_sums Y cal ℓ ω θ hs
    show min (RH (∑ _t ∈ range (2 ^ ℓ), (s / 2 ^ ℓ) ^ 2) T)
        (RE (1 / 2 ^ ℓ) (∑ t ∈ range (2 ^ ℓ), (s / 2 ^ ℓ) ^ 2 * (Y t ω - cal ω) ^ 2) T ℓ) <
      ∑ t ∈ range (2 ^ ℓ), s / 2 ^ ℓ * (θ - Y t ω)
    rw [e1, e2, e3]
    exact hω
  have hsub : H ∩ {ω | stageR Y cal T ℓ ω < |stageMean Y ℓ ω - θ|} ⊆
      (H ∩ {ω | stageR Y cal T ℓ ω < (1 : ℝ) * (θ - stageMean Y ℓ ω)}) ∪
      (H ∩ {ω | stageR Y cal T ℓ ω < (-1 : ℝ) * (θ - stageMean Y ℓ ω)}) := by
    rintro ω ⟨hωH, hω⟩
    have hω' : stageR Y cal T ℓ ω < |stageMean Y ℓ ω - θ| := hω
    rcases lt_abs.mp hω' with h | h
    · exact Or.inr ⟨hωH,
        (by linarith : stageR Y cal T ℓ ω < (-1 : ℝ) * (θ - stageMean Y ℓ ω))⟩
    · exact Or.inl ⟨hωH,
        (by linarith : stageR Y cal T ℓ ω < (1 : ℝ) * (θ - stageMean Y ℓ ω))⟩
  calc μ (H ∩ {ω | stageR Y cal T ℓ ω < |stageMean Y ℓ ω - θ|})
      ≤ μ (H ∩ {ω | stageR Y cal T ℓ ω < (1 : ℝ) * (θ - stageMean Y ℓ ω)}) +
        μ (H ∩ {ω | stageR Y cal T ℓ ω < (-1 : ℝ) * (θ - stageMean Y ℓ ω)}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((ℓ + 2) * Real.exp (-T)) * μ H +
        ENNReal.ofReal ((ℓ + 2) * Real.exp (-T)) * μ H :=
        add_le_add (key 1 (by norm_num) (by norm_num)) (key (-1) (by norm_num) (by norm_num))
    _ = ENNReal.ofReal (2 * ((ℓ + 2) * Real.exp (-T))) * μ H := by
        rw [← add_mul, ← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat]

/-- **Validity of the precision routine (`lem:c11-single-safety`, coverage).**
Stage `ℓ` has its evaluation filtration `ℱ ℓ` (`ℱ ℓ 0` contains the entry history and the stage's
calibration block), fresh observations `Y ℓ t` of conditional mean `θ`, calibration mean `cal ℓ`,
and `T ℓ ≥ log (2(ℓ+2)/η_ℓ)`, `η_ℓ = η/((ℓ+1)(ℓ+2))`.  `H` is any event of the entry history and
`stop` any stage at which the routine returns, so that `R_stop ≤ r`.  Then the returned centre
misses `θ` by more than `r` with probability at most `η P(H)`; on the complement the returned
interval covers and has the stated width (`c11_interval`). -/
theorem c11_single_safety (ℱ : ℕ → Filtration ℕ m0) {Y : ℕ → ℕ → Ω → ℝ} {cal : ℕ → Ω → ℝ}
    {θ r η : ℝ} {T : ℕ → ℝ} {stop : Ω → ℕ} {H : Set Ω} (hη : 0 < η) (hη1 : η ≤ 1)
    (hT : ∀ ℓ : ℕ, Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) ≤ T ℓ)
    (hYm : ∀ ℓ t, Measurable[ℱ ℓ (t + 1)] (Y ℓ t)) (hY : ∀ ℓ t ω, Y ℓ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ ℓ t, μ[Y ℓ t | ℱ ℓ t] =ᵐ[μ] fun _ => θ)
    (hcalm : ∀ ℓ, Measurable[ℱ ℓ 0] (cal ℓ)) (hcal : ∀ ℓ ω, cal ℓ ω ∈ Set.Icc (0 : ℝ) 1)
    (hH : ∀ ℓ, MeasurableSet[ℱ ℓ 0] H)
    (hstop : ∀ ω ∈ H, stageR (Y (stop ω)) (cal (stop ω)) (T (stop ω)) (stop ω) ω ≤ r) :
    μ (H ∩ {ω | r < |stageMean (Y (stop ω)) (stop ω) ω - θ|}) ≤ ENNReal.ofReal η * μ H := by
  have hT0 : ∀ ℓ : ℕ, 0 ≤ T ℓ := by
    intro ℓ
    refine le_trans (Real.log_nonneg ?_) (hT ℓ)
    have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    rw [le_div_iff₀ (by positivity), one_mul, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) * (ℓ + 2) := by nlinarith
    have h2 : (1 : ℝ) ≤ 2 * ((ℓ : ℝ) + 2) := by linarith
    exact hη1.trans (one_le_mul_of_one_le_of_one_le h2 h1)
  have hbud : ∀ ℓ : ℕ, 2 * (((ℓ : ℝ) + 2) * Real.exp (-T ℓ)) ≤ η / (((ℓ : ℝ) + 1) * (ℓ + 2)) := by
    intro ℓ
    have hx : 0 < 2 * ((ℓ : ℝ) + 2) / (η / ((ℓ + 1) * (ℓ + 2))) := by positivity
    have h1 := exp_neg_le_inv hx (hT ℓ)
    calc 2 * (((ℓ : ℝ) + 2) * Real.exp (-T ℓ))
        ≤ 2 * (((ℓ : ℝ) + 2) * (2 * ((ℓ : ℝ) + 2) / (η / ((ℓ + 1) * (ℓ + 2))))⁻¹) := by
          gcongr
      _ = η / (((ℓ : ℝ) + 1) * (ℓ + 2)) := by field_simp
  have hsub : H ∩ {ω | r < |stageMean (Y (stop ω)) (stop ω) ω - θ|} ⊆
      ⋃ ℓ, H ∩ {ω | stageR (Y ℓ) (cal ℓ) (T ℓ) ℓ ω < |stageMean (Y ℓ) ℓ ω - θ|} := by
    rintro ω ⟨hωH, hω⟩
    exact Set.mem_iUnion.mpr ⟨stop ω, hωH, lt_of_le_of_lt (hstop ω hωH) hω⟩
  calc μ (H ∩ {ω | r < |stageMean (Y (stop ω)) (stop ω) ω - θ|})
      ≤ ∑' ℓ, μ (H ∩ {ω | stageR (Y ℓ) (cal ℓ) (T ℓ) ℓ ω < |stageMean (Y ℓ) ℓ ω - θ|}) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' ℓ : ℕ, ENNReal.ofReal (η / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2))) * μ H :=
        tsum_le_tsum fun ℓ => (c11_stage_coverage (μ := μ) (ℱ ℓ) ℓ (hYm ℓ) (hY ℓ) hθ (hmean ℓ)
          (hcalm ℓ) (hcal ℓ) (hT0 ℓ) (hH ℓ)).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (hbud ℓ)) le_rfl)
    _ = (∑' ℓ : ℕ, ENNReal.ofReal (η / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)))) * μ H :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal η * μ H := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
          (hasSum_restart_conf η).summable, (hasSum_restart_conf η).tsum_eq]

end Stage

/-- **`lem:c11-single-safety`, the returned interval.**  On coverage `|c - θ_i| ≤ r`, the
clipped interval `[L, U] = [max 0 (c - r), min 1 (c + r)]` contains `θ_i`, `U ≤ θ_i + 2r` and
`L ≥ θ_i - 2r`. -/
lemma c11_interval {c θ r : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : |c - θ| ≤ r) :
    θ ∈ Set.Icc (max 0 (c - r)) (min 1 (c + r)) ∧ min 1 (c + r) ≤ θ + 2 * r ∧
      θ - 2 * r ≤ max 0 (c - r) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨⟨max_le hθ.1 (by linarith), le_min hθ.2 (by linarith)⟩,
    (min_le_right _ _).trans (by linarith), le_max_of_le_right (by linarith)⟩

/-- Exponential growth eventually exceeds a linear bound. -/
lemma exists_pow_ge_linear (c1 c2 : ℝ) : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ c1 + c2 * ℓ ≤ 2 ^ ℓ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|c1| + 2 * |c2| + 1) (one_lt_two : (1 : ℝ) < 2)
  have h1 : |c1| + 2 * |c2| ≤ (2 : ℝ) ^ (k + 1) := by
    have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    linarith
  have h2 : ((k + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k + 1)
    exact_mod_cast this
  refine ⟨2 * (k + 1), by omega, ?_⟩
  have hm0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : (2 : ℝ) ^ (2 * (k + 1)) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
    rw [two_mul, pow_add]
  rw [e]
  have h3 : c1 + c2 * ((2 * (k + 1) : ℕ) : ℝ) ≤ (|c1| + 2 * |c2|) * (((k + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    have ha := le_abs_self c1
    have hb := le_abs_self c2
    nlinarith [abs_nonneg c1, abs_nonneg c2, mul_nonneg (abs_nonneg c1) (by positivity : (0:ℝ) ≤ (k:ℝ) + 1),
      mul_nonneg (sub_nonneg.mpr hb) (by positivity : (0:ℝ) ≤ (k:ℝ) + 1)]
  exact h3.trans (mul_le_mul h1 h2 (by positivity) (by positivity))

lemma succ_mul_sq_le (ℓ : ℕ) : ((ℓ : ℝ) + 1) * (ℓ + 2) ^ 2 ≤ 2 ^ (3 * ℓ + 2) := by
  have h1 : (ℓ : ℝ) + 1 ≤ 2 ^ ℓ := by
    have := Nat.lt_two_pow_self (n := ℓ)
    exact_mod_cast this
  have h2 : (ℓ : ℝ) + 2 ≤ 2 ^ (ℓ + 1) := by
    have := Nat.lt_two_pow_self (n := ℓ + 1)
    have h : ℓ + 2 ≤ 2 ^ (ℓ + 1) := by omega
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  calc ((ℓ : ℝ) + 1) * (ℓ + 2) ^ 2 ≤ 2 ^ ℓ * (2 ^ (ℓ + 1)) ^ 2 :=
        mul_le_mul h1 (pow_le_pow_left₀ (by linarith) h2 2) (by positivity) (by positivity)
    _ = 2 ^ (3 * ℓ + 2) := by ring

/-- **`eq:c11-T-linear`:** `T_ℓ ≤ A(η) + 3 ℓ log 2`, `A(η) = log (8/η) + 1`. -/
theorem c11_T_linear {η T : ℝ} (hη : 0 < η) (ℓ : ℕ)
    (hT : T ≤ Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) + 1) :
    T ≤ Real.log (8 / η) + 1 + 3 * ℓ * Real.log 2 := by
  have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hx : 0 < 2 * ((ℓ : ℝ) + 2) / (η / ((ℓ + 1) * (ℓ + 2))) := by positivity
  have hle : 2 * ((ℓ : ℝ) + 2) / (η / ((ℓ + 1) * (ℓ + 2))) ≤ 8 / η * 2 ^ (3 * ℓ) := by
    have e : 2 * ((ℓ : ℝ) + 2) / (η / ((ℓ + 1) * (ℓ + 2))) = 2 * ((ℓ + 1) * (ℓ + 2) ^ 2) / η := by
      field_simp
    have e2 : 8 / η * (2 : ℝ) ^ (3 * ℓ) = 2 * 2 ^ (3 * ℓ + 2) / η := by
      rw [pow_add]
      ring
    rw [e, e2]
    have := succ_mul_sq_le ℓ
    gcongr
  have hlog := Real.log_le_log hx hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **`lem:c11-single-safety`, termination.**  There is a stage `L₀`, depending only on `r`, `η`
and the enclosure `T`, not on the data, at which the Hoeffding radius alone is at most `r`:
whatever the observations, the routine stops by stage `L₀`, after at most
`∑_{ℓ ≤ L₀} 2·2^ℓ < 4·2^{L₀}` observations. -/
theorem c11_termination {η r : ℝ} (hη : 0 < η) (hr : 0 < r) {T : ℕ → ℝ}
    (hTup : ∀ ℓ : ℕ, T ℓ ≤ Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) + 1) :
    ∃ L0 : ℕ, ∀ (Y : ℕ → Ω → ℝ) (cal : Ω → ℝ) (ω : Ω), stageR Y cal (T L0) L0 ω ≤ r := by
  obtain ⟨L0, -, hL0⟩ := exists_pow_ge_linear ((Real.log (8 / η) + 1) / (2 * r ^ 2))
    (3 * Real.log 2 / (2 * r ^ 2))
  refine ⟨L0, fun Y cal ω => (min_le_left _ _).trans ?_⟩
  have hlin := c11_T_linear hη L0 (hTup L0)
  have h2 : (0 : ℝ) < 2 ^ L0 := by positivity
  have hr2 : 0 < 2 * r ^ 2 := by positivity
  have hT2 : T L0 ≤ 2 * r ^ 2 * 2 ^ L0 := by
    have e : (Real.log (8 / η) + 1) / (2 * r ^ 2) + 3 * Real.log 2 / (2 * r ^ 2) * L0 =
        (Real.log (8 / η) + 1 + 3 * L0 * Real.log 2) / (2 * r ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ hr2] at hL0
    linarith
  unfold RH
  rw [Real.sqrt_le_iff]
  refine ⟨hr.le, ?_⟩
  rw [div_le_iff₀ (by norm_num), one_div, inv_mul_le_iff₀ h2]
  linarith

/-- **Safety with adaptive coordinate counts and witness selection (`thm:c11-safety`).**

Model.  `W j` is the event that attempt `j` is reached and its frozen action is wrong; on it
`zst j` is the offending outsider, `θ_{z*} > ε + max_{y ∈ S_a} θ_y`, and `Uset j ⊆ S_a` is the
frozen set of retained terminals to be measured (`hwrong`).  `U j z` and `L j y` are the interval
endpoints returned by the fresh calls of the precision routine.  `hcovU`, `hcovL` are the
conclusions of `lem:c11-single-safety` (`c11_single_safety`, `c11_interval`) for these calls at
confidence levels `α_j/2` and `α_j/(2|U|)`, on events of the planning history (the smaller
levels `min {·, 1/(16K)}` of `eq:c11-validation-budgets` only strengthen them).

The action is returned only if `U_{z*} ≤ ε + max_{y ∈ U} L_y`; the maximising witness is selected
after all validation data are seen, and a validation-selected mixture test
`U_z - ∑ p_y L_y ≤ ε` implies this one (`mixture_test_le`).  Conclusion: the ever-error
probability is at most `δ`.  Only the one offending outsider and the retained set enter the union
bound. -/
theorem c11_safety [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {θ : ι → ℝ} {ε δ : ℝ}
    (hδ : 0 < δ) {W : ℕ → Set Ω} {zst : ℕ → Ω → ι} {Uset : ℕ → Ω → Finset ι}
    {U L : ℕ → ι → Ω → ℝ} (hW : ∀ j, MeasurableSet (W j))
    (hz : ∀ j z, MeasurableSet {ω | zst j ω = z}) (hU : ∀ j V, MeasurableSet {ω | Uset j ω = V})
    (hwrong : ∀ j, ∀ ω ∈ W j, ∀ y ∈ Uset j ω, θ y + ε < θ (zst j ω))
    (hcovU : ∀ (j : ℕ) (z : ι), μ ((W j ∩ {ω | zst j ω = z}) ∩ {ω | U j z ω < θ z}) ≤
      ENNReal.ofReal (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / 2) * μ (W j ∩ {ω | zst j ω = z}))
    (hcovL : ∀ (j : ℕ) (V : Finset ι), ∀ y ∈ V,
      μ ((W j ∩ {ω | Uset j ω = V}) ∩ {ω | θ y < L j y ω}) ≤
        ENNReal.ofReal (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / (2 * V.card)) *
          μ (W j ∩ {ω | Uset j ω = V})) :
    μ (⋃ j, W j ∩ {ω | ∃ y ∈ Uset j ω, U j (zst j ω) ω ≤ ε + L j y ω}) ≤ ENNReal.ofReal δ := by
  refine restart_correct μ hδ.le _ _ subset_rfl fun j => ?_
  set α : ℝ := δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) with hα
  have hα0 : 0 ≤ α := by positivity
  have h1 : μ (W j ∩ {ω | U j (zst j ω) ω < θ (zst j ω)}) ≤ ENNReal.ofReal (α / 2) * μ (W j) := by
    refine measure_inter_le_of_cells (hW j) (hz j) fun z => ?_
    refine le_trans (measure_mono ?_) (hcovU j z)
    rintro ω ⟨⟨hωW, hωz⟩, hω⟩
    have hz' : zst j ω = z := hωz
    refine ⟨⟨hωW, hωz⟩, ?_⟩
    have hω' : U j (zst j ω) ω < θ (zst j ω) := hω
    rw [hz'] at hω'
    exact hω'
  have h2 : μ (W j ∩ {ω | ∃ y ∈ Uset j ω, θ y < L j y ω}) ≤ ENNReal.ofReal (α / 2) * μ (W j) := by
    refine measure_inter_le_of_cells (hW j) (hU j) fun V => ?_
    have hsub : (W j ∩ {ω | Uset j ω = V}) ∩ {ω | ∃ y ∈ Uset j ω, θ y < L j y ω} ⊆
        ⋃ y ∈ V, (W j ∩ {ω | Uset j ω = V}) ∩ {ω | θ y < L j y ω} := by
      rintro ω ⟨⟨hωW, hωV⟩, y, hy, hω⟩
      have hV : Uset j ω = V := hωV
      rw [hV] at hy
      exact Set.mem_biUnion hy ⟨⟨hωW, hωV⟩, hω⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (sum_le_sum fun y hy => hcovL j V y hy).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rcases V.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hc : (0 : ℝ) < V.card := by exact_mod_cast hne.card_pos
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hα]
      field_simp
  have hsub : W j ∩ {ω | ∃ y ∈ Uset j ω, U j (zst j ω) ω ≤ ε + L j y ω} ⊆
      (W j ∩ {ω | U j (zst j ω) ω < θ (zst j ω)}) ∪
      (W j ∩ {ω | ∃ y ∈ Uset j ω, θ y < L j y ω}) := by
    rintro ω ⟨hωW, y, hy, hω⟩
    by_cases hcase : U j (zst j ω) ω < θ (zst j ω)
    · exact Or.inl ⟨hωW, hcase⟩
    · refine Or.inr ⟨hωW, y, hy, ?_⟩
      have := hwrong j ω hωW y hy
      rw [not_lt] at hcase
      linarith
  calc μ (W j ∩ {ω | ∃ y ∈ Uset j ω, U j (zst j ω) ω ≤ ε + L j y ω})
      ≤ ENNReal.ofReal (α / 2) * μ (W j) + ENNReal.ofReal (α / 2) * μ (W j) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
    _ = ENNReal.ofReal α * μ (W j) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ ≤ ENNReal.ofReal α * 1 := mul_le_mul' le_rfl prob_le_one
    _ = ENNReal.ofReal α := mul_one _

/-- A convex mixture of retained lower endpoints does not exceed the largest one, so the
validation-selected mixture test of `thm:c11-safety` implies the witness test. -/
lemma mixture_test_le {ι : Type*} {V : Finset ι} {p Lw : ι → ℝ} {Uz ε : ℝ}
    (hp0 : ∀ y ∈ V, 0 ≤ p y) (hp1 : ∑ y ∈ V, p y = 1)
    (h : Uz - ∑ y ∈ V, p y * Lw y ≤ ε) : ∃ y ∈ V, Uz ≤ ε + Lw y := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hne : V.Nonempty := by
    rcases V.eq_empty_or_nonempty with rfl | hne
    · simp at hp1
    · exact hne
  have hlt : ∑ y ∈ V, p y * Lw y < ∑ y ∈ V, p y * (Uz - ε) := by
    have hle : ∀ y ∈ V, p y * Lw y ≤ p y * (Uz - ε) := fun y hy =>
      mul_le_mul_of_nonneg_left (by linarith [hcon y hy]) (hp0 y hy)
    refine sum_lt_sum hle ?_
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hz : ∀ y ∈ V, p y = 0 := by
      intro y hy
      have h1 := le_antisymm (hall y hy) (hle y hy)
      have h2 : p y * (Uz - ε - Lw y) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · linarith [hcon y hy]
    rw [sum_eq_zero hz] at hp1
    exact zero_ne_one hp1
  rw [← sum_mul, hp1, one_mul] at hlt
  linarith

end C11

/-! ## Deterministic parts of the power and completion arguments -/

/-- **`lem:c10-power`, deterministic step (`eq:c10-power-error`).**  On the event of
`lem:c10-bernstein` (`eq:c10-mean-upper`, `eq:c10-Q-upper`, with `V ≤ W`), for `1 ≤ T ≤ u` and the
grid of `lem:c10-grid`: `μ̂ - g·θ + R_E(T) ≤ 5 √(W u) + 7 b u`. -/
theorem c10_power_det {b Q T u V Wv D : ℝ} {j : ℕ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hbj : 1 / 2 ^ j ≤ b) (hQ0 : 0 ≤ Q) (hQb : Q ≤ 2 * b) (hT : 1 ≤ T) (hTu : T ≤ u)
    (hV0 : 0 ≤ V) (hVW : V ≤ Wv)
    (hmean : D ≤ Real.sqrt (2 * V * u) + b * u / 3)
    (hQ : Q ≤ 2 * Wv + 5 / 6 * b ^ 2 * u) :
    D + RE b Q T j ≤ 5 * Real.sqrt (Wv * u) + 7 * b * u := by
  have hu : 1 ≤ u := hT.trans hTu
  have hW0 : 0 ≤ Wv := hV0.trans hVW
  have hWu : 0 ≤ Wv * u := mul_nonneg hW0 (by linarith)
  have hs0 := Real.sqrt_nonneg (Wv * u)
  have hs2 : Real.sqrt (Wv * u) ^ 2 = Wv * u := Real.sq_sqrt hWu
  have hbu : 0 ≤ b * u := mul_nonneg hb.le (by linarith)
  have hA : Real.sqrt (2 * V * u) ≤ 10 / 7 * Real.sqrt (Wv * u) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hs2]
    nlinarith [mul_le_mul_of_nonneg_right hVW (by linarith : (0 : ℝ) ≤ u)]
  have hB : Real.sqrt (Q * u) ≤ 10 / 7 * Real.sqrt (Wv * u) + b * u := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : Q * u ≤ (2 * Wv + 5 / 6 * b ^ 2 * u) * u :=
      mul_le_mul_of_nonneg_right hQ (by linarith)
    nlinarith [mul_nonneg hs0 hbu, sq_nonneg (b * u)]
  have hR := (RE_mono hb Q hTu j).trans (c10_grid hb hb1 hbj hQ0 hQb hu)
  nlinarith

/-- `(j+1)(j+2)² ≤ 2^{3j+2}` and hence `T_j ≤ A₀ + 3 j log 2`, `A₀ = log (4/δ) + 1`, for the
budget `eq:c10-budget` (proof of `thm:c10-completion`). -/
theorem c10_T_linear {δ T : ℝ} (hδ : 0 < δ) (j : ℕ)
    (hT : T ≤ Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) + 1) :
    T ≤ Real.log (4 / δ) + 1 + 3 * j * Real.log 2 := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx : 0 < ((j : ℝ) + 2) / (δ / ((j + 1) * (j + 2))) := by positivity
  have hle : ((j : ℝ) + 2) / (δ / ((j + 1) * (j + 2))) ≤ 4 / δ * 2 ^ (3 * j) := by
    have e : ((j : ℝ) + 2) / (δ / ((j + 1) * (j + 2))) = ((j + 1) * (j + 2) ^ 2) / δ := by
      field_simp
    have e2 : 4 / δ * (2 : ℝ) ^ (3 * j) = 2 ^ (3 * j + 2) / δ := by
      rw [pow_add]
      ring
    rw [e, e2]
    have := succ_mul_sq_le j
    gcongr
  have hlog := Real.log_le_log hx hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-! ## From reach probabilities to expected cost (`thm:c10-completion`, `thm:c11-single-cost`) -/

section Cost

/-- One dyadic term: `2^r e^{-u 2^r} ≤ (2/u) (e^{-u 2^r / 2} - e^{-u 2^r})`. -/
lemma dyadic_term {u : ℝ} (hu : 0 < u) (r : ℕ) :
    (2 : ℝ) ^ r * Real.exp (-(u * 2 ^ r)) ≤
      2 / u * (Real.exp (-(u * 2 ^ r) / 2) - Real.exp (-(u * 2 ^ r))) := by
  have hx : 0 < u * 2 ^ r := by positivity
  have h1 := Real.add_one_le_exp (u * 2 ^ r / 2)
  have e : Real.exp (-(u * 2 ^ r) / 2) = Real.exp (-(u * 2 ^ r)) * Real.exp (u * 2 ^ r / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  have h2 : ∀ E : ℝ, (2 : ℝ) ^ r * E = 2 / u * (E * (u * 2 ^ r / 2)) := fun E => by
    field_simp
  have hpos := Real.exp_pos (-(u * 2 ^ r))
  calc (2 : ℝ) ^ r * Real.exp (-(u * 2 ^ r))
      = 2 / u * (Real.exp (-(u * 2 ^ r)) * (u * 2 ^ r / 2)) := h2 _
    _ ≤ 2 / u * (Real.exp (-(u * 2 ^ r)) * (Real.exp (u * 2 ^ r / 2) - 1)) := by
        have : 0 ≤ 2 / u := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hpos.le) this
    _ = _ := by ring

/-- **The dyadic sums `eq:c9-dyadic-sums`** (partial sums):
`∑_r 2^r e^{-u 2^r} ≤ (2/u) e^{-u/2}` and `∑_r e^{-u 2^r} ≤ (2/u) e^{-u/2}`. -/
theorem dyadic_sums {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ∑ r ∈ range n, (2 : ℝ) ^ r * Real.exp (-(u * 2 ^ r)) ≤ 2 / u * Real.exp (-u / 2) ∧
    ∑ r ∈ range n, Real.exp (-(u * 2 ^ r)) ≤ 2 / u * Real.exp (-u / 2) := by
  have htel : ∀ n : ℕ, ∑ r ∈ range n, (Real.exp (-(u * 2 ^ r) / 2) - Real.exp (-(u * 2 ^ r))) =
      Real.exp (-u / 2) - Real.exp (-(u * 2 ^ n) / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      have : -(u * 2 ^ (n + 1)) / 2 = -(u * 2 ^ n) := by
        rw [pow_succ]
        ring
      rw [this]
      ring
  have h1 : ∑ r ∈ range n, (2 : ℝ) ^ r * Real.exp (-(u * 2 ^ r)) ≤ 2 / u * Real.exp (-u / 2) := by
    calc ∑ r ∈ range n, (2 : ℝ) ^ r * Real.exp (-(u * 2 ^ r))
        ≤ ∑ r ∈ range n, 2 / u * (Real.exp (-(u * 2 ^ r) / 2) - Real.exp (-(u * 2 ^ r))) :=
          sum_le_sum fun r _ => dyadic_term hu r
      _ = 2 / u * (Real.exp (-u / 2) - Real.exp (-(u * 2 ^ n) / 2)) := by rw [← mul_sum, htel]
      _ ≤ 2 / u * Real.exp (-u / 2) := by
          have : 0 ≤ 2 / u := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(u * 2 ^ n) / 2)]) this
  refine ⟨h1, le_trans (sum_le_sum fun r _ => ?_) h1⟩
  have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  nlinarith [Real.exp_pos (-(u * 2 ^ r))]

lemma geom_two_le (n : ℕ) : ∑ j ∈ range n, (2 : ℝ) ^ j ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith

/-- Real majorant behind `reach_cost_bound`: epochs up to `j₀` are charged in full, later epochs
`j₀+1+r` with their reach bound `e^{-γ 2^{j₀+r}}`. -/
lemma reach_majorant {γ A C : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A) (hC : 0 ≤ C) (j0 n : ℕ) :
    ∑ j ∈ range n, (if j ≤ j0 then A * 2 ^ j + C
      else (A * 2 ^ j + C) * Real.exp (-(γ * 2 ^ (j - 1)))) ≤
    2 * A * 2 ^ j0 + C * (j0 + 1) +
      (4 * A / γ + 2 * C / (γ * 2 ^ j0)) * Real.exp (-(γ * 2 ^ j0) / 2) := by
  have hnn : ∀ j : ℕ, 0 ≤ (if j ≤ j0 then A * 2 ^ j + C
      else (A * 2 ^ j + C) * Real.exp (-(γ * 2 ^ (j - 1)))) := by
    intro j
    split_ifs <;> positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n (j0 + 1)))
    fun j _ _ => hnn j) ?_
  rw [sum_range_add]
  have hfirst : ∑ j ∈ range (j0 + 1), (if j ≤ j0 then A * 2 ^ j + C
      else (A * 2 ^ j + C) * Real.exp (-(γ * 2 ^ (j - 1)))) ≤ 2 * A * 2 ^ j0 + C * (j0 + 1) := by
    have e : ∑ j ∈ range (j0 + 1), (if j ≤ j0 then A * 2 ^ j + C
        else (A * 2 ^ j + C) * Real.exp (-(γ * 2 ^ (j - 1)))) =
        ∑ j ∈ range (j0 + 1), (A * 2 ^ j + C) :=
      sum_congr rfl fun j hj => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_succ_iff.mp (mem_range.mp hj)))]
    rw [e, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have := geom_two_le (j0 + 1)
    rw [pow_succ] at this
    push_cast
    nlinarith
  have hu : 0 < γ * 2 ^ j0 := by positivity
  obtain ⟨hd1, hd2⟩ := dyadic_sums hu n
  have hsecond : ∑ r ∈ range n, (if j0 + 1 + r ≤ j0 then A * 2 ^ (j0 + 1 + r) + C
      else (A * 2 ^ (j0 + 1 + r) + C) * Real.exp (-(γ * 2 ^ (j0 + 1 + r - 1)))) ≤
      (4 * A / γ + 2 * C / (γ * 2 ^ j0)) * Real.exp (-(γ * 2 ^ j0) / 2) := by
    have e : ∑ r ∈ range n, (if j0 + 1 + r ≤ j0 then A * 2 ^ (j0 + 1 + r) + C
        else (A * 2 ^ (j0 + 1 + r) + C) * Real.exp (-(γ * 2 ^ (j0 + 1 + r - 1)))) =
        ∑ r ∈ range n, (2 * A * 2 ^ j0 * (2 ^ r * Real.exp (-(γ * 2 ^ j0 * 2 ^ r))) +
          C * Real.exp (-(γ * 2 ^ j0 * 2 ^ r))) :=
      sum_congr rfl fun r _ => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        have h1 : j0 + 1 + r - 1 = j0 + r := by omega
        have e3 : (2 : ℝ) ^ (j0 + 1 + r) = 2 * 2 ^ j0 * 2 ^ r := by
          rw [pow_add, pow_add, pow_one]
          ring
        have e4 : γ * 2 ^ (j0 + r) = γ * 2 ^ j0 * 2 ^ r := by
          rw [pow_add]
          ring
        rw [h1, e3, e4]
        ring
    rw [e, sum_add_distrib, ← mul_sum, ← mul_sum]
    have h3 : 2 * A * 2 ^ j0 * (2 / (γ * 2 ^ j0) * Real.exp (-(γ * 2 ^ j0) / 2)) +
        C * (2 / (γ * 2 ^ j0) * Real.exp (-(γ * 2 ^ j0) / 2)) =
        (4 * A / γ + 2 * C / (γ * 2 ^ j0)) * Real.exp (-(γ * 2 ^ j0) / 2) := by
      field_simp
      ring
    rw [← h3]
    exact add_le_add (mul_le_mul_of_nonneg_left hd1 (by positivity))
      (mul_le_mul_of_nonneg_left hd2 hC)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **From reach bounds to expected cost** (the summation step in the proofs of
`thm:c10-completion` and `thm:c11-single-cost`).  `R j` is the event that epoch (stage) `j` is
reached, reaching epoch `j+1` has probability at most `e^{-γ 2^j}` for `j ≥ j₀`, and a reached
epoch `j` costs at most `A 2^j + C`.  Then, with `t₀ = 2^{j₀}` and `e₀ = e^{-γ t₀/2}`,
`E[cost] ≤ 2 A t₀ + C (j₀+1) + (4A/γ + 2C/(γ t₀)) e₀`.  No independence between reach events is
used.

* `A = 2`, `C = 2K`: `eq:c10-total`, `4 t₀ + 2K (j₀+1) + (8/γ + 4K/(γ t₀)) e₀`;
* `A = 0`, `C = 1`: `eq:c10-epochs`, `j₀ + 1 + 2 e₀/(γ t₀)`;
* `A = 2`, `C = 0`: `eq:c11-single-cost`, `4 t_i + (8/γ_i) e_i`. -/
theorem reach_cost_bound (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Set Ω)
    (hR : ∀ j, MeasurableSet (R j)) (j0 : ℕ) {γ A C : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hreach : ∀ j, j0 ≤ j → P (R (j + 1)) ≤ ENNReal.ofReal (Real.exp (-(γ * 2 ^ j))))
    (τ : Ω → ℝ≥0∞)
    (hτ : ∀ ω, τ ω ≤ ∑' j : ℕ, (R j).indicator (fun _ => ENNReal.ofReal (A * 2 ^ j + C)) ω) :
    ∫⁻ ω, τ ω ∂P ≤ ENNReal.ofReal (2 * A * 2 ^ j0 + C * (j0 + 1) +
      (4 * A / γ + 2 * C / (γ * 2 ^ j0)) * Real.exp (-(γ * 2 ^ j0) / 2)) := by
  have hw : ∀ j : ℕ, 0 ≤ A * 2 ^ j + C := fun j => by positivity
  have hterm : ∀ j : ℕ, ENNReal.ofReal (A * 2 ^ j + C) * P (R j) ≤
      ENNReal.ofReal (if j ≤ j0 then A * 2 ^ j + C
        else (A * 2 ^ j + C) * Real.exp (-(γ * 2 ^ (j - 1)))) := by
    intro j
    by_cases hj : j ≤ j0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
      calc ENNReal.ofReal (A * 2 ^ j + C) * P (R j) ≤ ENNReal.ofReal (A * 2 ^ j + C) * 1 :=
            mul_le_mul' le_rfl prob_le_one
        _ = _ := mul_one _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ENNReal.ofReal_mul (hw j)]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have := hreach j' (by omega)
      simp only [Nat.add_sub_cancel]
      exact mul_le_mul' le_rfl this
  calc ∫⁻ ω, τ ω ∂P
      ≤ ∫⁻ ω, ∑' j : ℕ, (R j).indicator (fun _ => ENNReal.ofReal (A * 2 ^ j + C)) ω ∂P :=
        lintegral_mono hτ
    _ = ∑' j : ℕ, ENNReal.ofReal (A * 2 ^ j + C) * P (R j) := by
        rw [lintegral_tsum fun j => (measurable_const.indicator (hR j)).aemeasurable]
        exact tsum_congr fun j => lintegral_indicator_const (hR j) _
    _ ≤ _ := by
        refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
        refine (sum_le_sum fun j _ => hterm j).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs <;> positivity]
        exact ENNReal.ofReal_le_ofReal (reach_majorant hγ hA hC j0 n)

/-- **The tail bound `eq:c10-tail`.**  If the reach events are decreasing and the cost is at most
the sum of the costs `2·2^i + 2K` of the reached epochs, then exceeding `4·2^j + 2K(j+1)`
requires reaching epoch `j+1`; hence `P(τ - N_init > 4·2^j + 2K(j+1)) ≤ e^{-γ 2^j}` for
`j ≥ j₀`. -/
theorem reach_tail_bound (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Set Ω)
    (hanti : ∀ j, R (j + 1) ⊆ R j) (j0 : ℕ) {γ K : ℝ} (hK : 0 ≤ K)
    (hreach : ∀ j, j0 ≤ j → P (R (j + 1)) ≤ ENNReal.ofReal (Real.exp (-(γ * 2 ^ j))))
    (τ : Ω → ℝ≥0∞)
    (hτ : ∀ ω, τ ω ≤ ∑' j : ℕ, (R j).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ j + 2 * K)) ω)
    (j : ℕ) (hj : j0 ≤ j) :
    P {ω | ENNReal.ofReal (4 * 2 ^ j + 2 * K * (j + 1)) < τ ω} ≤
      ENNReal.ofReal (Real.exp (-(γ * 2 ^ j))) := by
  refine le_trans (measure_mono fun ω hω => ?_) (hreach j hj)
  by_contra hnot
  have hanti' : ∀ i, j + 1 ≤ i → ω ∉ R i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hnot
    | succ i _ ih => exact fun h => ih (hanti i h)
  have hle : τ ω ≤ ENNReal.ofReal (4 * 2 ^ j + 2 * K * (j + 1)) := by
    refine (hτ ω).trans ?_
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    have h1 : ∑ i ∈ range n, (R i).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ i + 2 * K)) ω ≤
        ∑ i ∈ range n, ENNReal.ofReal (if i ≤ j then 2 * 2 ^ i + 2 * K else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ≤ j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
        exact Set.indicator_le_self' (fun _ _ => zero_le) ω
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), Set.indicator_of_notMem (hanti' i (by omega))]
        simp
    refine h1.trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnn : ∀ i : ℕ, 0 ≤ (if i ≤ j then 2 * (2 : ℝ) ^ i + 2 * K else 0) := by
      intro i
      split_ifs <;> positivity
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n (j + 1)))
      fun i _ _ => hnn i) ?_
    rw [sum_range_add]
    have e1 : ∑ i ∈ range (j + 1), (if i ≤ j then 2 * (2 : ℝ) ^ i + 2 * K else 0) =
        ∑ i ∈ range (j + 1), (2 * (2 : ℝ) ^ i + 2 * K) :=
      sum_congr rfl fun i hi => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_succ_iff.mp (mem_range.mp hi)))]
    have e2 : ∑ x ∈ range n, (if j + 1 + x ≤ j then 2 * (2 : ℝ) ^ (j + 1 + x) + 2 * K else 0) = 0 :=
      sum_eq_zero fun x _ => by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rw [e1, e2, add_zero, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have := geom_two_le (j + 1)
    rw [pow_succ] at this
    push_cast
    nlinarith
  exact absurd hω (not_lt.mpr hle)

end Cost

end JointRootCert.NewC10
