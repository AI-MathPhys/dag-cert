/-
Audit round 3: new manuscript results, block "Statistical Validity and Model
Misspecification" / "Decision-Directed Discovery in Growing Implicit Search DAGs".

* `thm:summed-tail-qp`: `gaussianReal_Ioi_eq` (the tail `q_ε` is the Gaussian exceedance
  probability), (a) `summed_tail_posterior`, `summed_tail_stopping`,
  `summed_tail_stopping_cond`; (b) `summed_tail_weak_dominance`; (c) `mixTail_eq_qeps`,
  `qp_zero_tail_iff`, `qp_zero_tail_example`, `qp_tail_ge_half`, `qp_attains`,
  `qp_minimizer_optimal`.
* `thm:projected-score-nuisance`: (a) `projected_score_coverage`,
  `projected_support_exact`, `projected_support_unbounded`, `projA_facts`;
  (b) `nuisance_floor`, `schur_block_inverse`, `schur_hybrid_union`.
* `thm:v8-estimability`: `estimable_iff`, `gls_min_variance`, `gls_error_gaussian`,
  `no_unbiased_estimator`, `no_finite_ucl`.
* `prop:v8-schur`: `schur_estimable_iff`, `schur_variance`, `schur_inv_order`.
* `thm:lipschitz-impossibility`: (a) `lipschitz_propagation`, `lipschitz_error_budget`;
  (b) `spike_discovery_lower_bound` (coupling form).
* `thm:observable-completeness-v12`: (a) `info_floor_terminal`, `info_floor_logdet`,
  `info_floor_terminates`; (b) `v12_reserve`.
* `thm:ev9-ev12-symbolic`: (a) `joint_residual_flow_bound`, `partial_identification`;
  (b) `dual_capacity_envelope`, `dual_envelope_refine`, `capacity_swap_legal`,
  `capacity_swap_regret`.
* `prop:v12-composition`: `composition_sound`, `composition_complete`.

Pseudoinverses are handled through generalised inverses: the statements hold for every
`G` with `M G M = M` (symmetric where stated), of which the Moore--Penrose inverse is one.
-/
import Mathlib
import JointRootCert.SelfNormalized
import JointRootCert.Potential

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

namespace JointRootCert.NewST

/-! ## The standard normal distribution function -/

/-- The standard normal distribution function `Φ`. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1 (Set.Iic x)).toReal

lemma Phi_mono : Monotone Phi := fun _ _ hxy =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr hxy))

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := ENNReal.toReal_nonneg

lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := by
  have h : gaussianReal 0 1 (Set.Iic x) ≤ 1 := prob_le_one
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa [Phi] using h'

lemma ofReal_Phi (x : ℝ) : ENNReal.ofReal (Phi x) = gaussianReal 0 1 (Set.Iic x) :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma Phi_pos (x : ℝ) : 0 < Phi x := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h0
  have h := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := (1 : ℝ≥0)) one_ne_zero h0
  simp at h

lemma stdGaussian_singleton (x : ℝ) : gaussianReal 0 1 ({x} : Set ℝ) = 0 :=
  gaussianReal_absolutelyContinuous (0 : ℝ) (v := (1 : ℝ≥0)) one_ne_zero (by simp)

lemma stdGaussian_Ioi (x : ℝ) : gaussianReal 0 1 (Set.Ioi x) = gaussianReal 0 1 (Set.Iic (-x)) := by
  have hneg : (gaussianReal 0 (1 : ℝ≥0)).map (fun y : ℝ => -y) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have h1 : gaussianReal 0 1 (Set.Iio (-x)) = gaussianReal 0 1 (Set.Ioi x) := by
    conv_lhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  rw [← h1]
  exact measure_congr Iio_ae_eq_Iic

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have h1 : gaussianReal 0 1 (Set.Iic (0 : ℝ)) + gaussianReal 0 1 (Set.Ioi (0 : ℝ)) = 1 := by
    rw [← measure_union (Set.disjoint_left.mpr fun x hx hx' => not_lt.mpr hx hx')
      measurableSet_Ioi, Set.Iic_union_Ioi, measure_univ]
  rw [stdGaussian_Ioi, neg_zero] at h1
  have h2 : Phi 0 + Phi 0 = 1 := by
    unfold Phi
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]
    simp
  linarith

/-- The Gaussian exceedance tail `q_ε(c, v)` of `eq:summed-tail-def`, including the
deterministic zero-variance branch. -/
noncomputable def qeps (ε c v : ℝ) : ℝ :=
  if v = 0 then (if ε < c then 1 else 0) else Phi (-(ε - c) / Real.sqrt v)

lemma qeps_nonneg (ε c v : ℝ) : 0 ≤ qeps ε c v := by
  unfold qeps
  split_ifs <;> first | exact Phi_nonneg _ | norm_num

/-- `q_ε(c, v)` is exactly the probability that an `N(c, v)` variable exceeds `ε`
(both branches of `eq:summed-tail-def`). -/
theorem gaussianReal_Ioi_eq (ε c : ℝ) (v : ℝ≥0) :
    gaussianReal c v (Set.Ioi ε) = ENNReal.ofReal (qeps ε c v) := by
  unfold qeps
  by_cases hv : v = 0
  · subst hv
    simp only [NNReal.coe_zero, ite_true, gaussianReal_zero_var]
    rw [Measure.dirac_apply' _ measurableSet_Ioi]
    by_cases h : ε < c <;> simp [h]
  · have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.2 (Ne.symm hv')
    have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
    simp only [hv', ite_false]
    rw [ofReal_Phi]
    have hmap : (gaussianReal 0 (1 : ℝ≥0)).map (fun x : ℝ => Real.sqrt v * x + c) =
        gaussianReal c v := by
      have hcomp : (fun x : ℝ => Real.sqrt v * x + c) =
          (fun x : ℝ => x + c) ∘ (fun x : ℝ => Real.sqrt v * x) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_add_const]
      congr 1
      · simp
      · apply NNReal.coe_injective
        simp
    rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    have hset : (fun x : ℝ => Real.sqrt v * x + c) ⁻¹' Set.Ioi ε =
        Set.Ioi ((ε - c) / Real.sqrt v) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi]
      rw [div_lt_iff₀ hs]
      constructor <;> intro h <;> linarith
    rw [hset, stdGaussian_Ioi, neg_div]

/-! ## `thm:summed-tail-qp` (c): the homogeneous convex QP -/

section QP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Feasibility for the homogeneous QP `eq:homogeneous-qp` restricted to a support `S`:
`y ≥ 0`, `y` vanishes off `S`, and `aᵀ y = 1`. -/
def QPFeas (a : ι → ℝ) (S : Finset ι) (y : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ i, i ∉ S → y i = 0) ∧ a ⬝ᵥ y = 1

lemma isClosed_nonneg_supp (S : Finset ι) :
    IsClosed {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ (∀ i, i ∉ S → y i = 0)} := by
  have h1 : IsClosed {y : ι → ℝ | ∀ i, 0 ≤ y i} := by
    have e : {y : ι → ℝ | ∀ i, 0 ≤ y i} = ⋂ i, {y : ι → ℝ | 0 ≤ y i} := by
      ext y
      simp
    rw [e]
    exact isClosed_iInter fun i => isClosed_le (f := fun _ : ι → ℝ => (0 : ℝ))
      (g := fun y : ι → ℝ => y i) continuous_const (continuous_apply i)
  have h2 : IsClosed {y : ι → ℝ | ∀ i, i ∉ S → y i = 0} := by
    have e : {y : ι → ℝ | ∀ i, i ∉ S → y i = 0} =
        ⋂ i, ⋂ (_ : i ∉ S), {y : ι → ℝ | y i = 0} := by
      ext y
      simp
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (f := fun y : ι → ℝ => y i) (g := fun _ => (0 : ℝ)) (continuous_apply i)
        continuous_const
  have e : {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ (∀ i, i ∉ S → y i = 0)} =
      {y : ι → ℝ | ∀ i, 0 ≤ y i} ∩ {y : ι → ℝ | ∀ i, i ∉ S → y i = 0} := by
    ext y
    exact Iff.rfl
  rw [e]
  exact h1.inter h2

lemma continuous_quad (K : Matrix ι ι ℝ) : Continuous fun y : ι → ℝ => y ⬝ᵥ K *ᵥ y :=
  Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)

lemma continuous_lin (a : ι → ℝ) : Continuous fun y : ι → ℝ => a ⬝ᵥ y :=
  Continuous.dotProduct continuous_const continuous_id

lemma psd_quad_nonneg {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (y : ι → ℝ) :
    0 ≤ y ⬝ᵥ K *ᵥ y := by
  simpa using hK.dotProduct_mulVec_nonneg y

lemma psd_quad_zero_iff {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (y : ι → ℝ) :
    y ⬝ᵥ K *ᵥ y = 0 ↔ K *ᵥ y = 0 := by
  simpa using hK.dotProduct_mulVec_zero_iff (x := y)

lemma psd_symm {K : Matrix ι ι ℝ} (hK : K.PosSemidef) : Kᵀ = K := by
  have h := hK.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Attainment for the homogeneous QP on every support, by induction on the support:
either there is a recession direction in `ker K` (then one coordinate can be removed
without changing the objective), or the objective is coercive on the feasible set. -/
lemma qp_attain_aux {a : ι → ℝ} {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    ∀ S : Finset ι, (∃ y, QPFeas a S y) →
      ∃ y, QPFeas a S y ∧ ∀ y', QPFeas a S y' → y ⬝ᵥ K *ᵥ y ≤ y' ⬝ᵥ K *ᵥ y' := by
  have hsym := psd_symm hK
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  rintro ⟨y0, hy0⟩
  by_cases hd : ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, i ∉ S → d i = 0) ∧ d ≠ 0 ∧
      a ⬝ᵥ d = 0 ∧ K *ᵥ d = 0
  · obtain ⟨d, hd0, hdS, hdne, had, hKd⟩ := hd
    have hred : ∀ y, QPFeas a S y → ∃ j ∈ S, 0 < d j ∧ ∃ y', QPFeas a (S.erase j) y' ∧
        y' ⬝ᵥ K *ᵥ y' = y ⬝ᵥ K *ᵥ y := by
      intro y hy
      have hP : (S.filter fun j => 0 < d j).Nonempty := by
        by_contra hne
        apply hdne
        funext i
        by_cases hi : i ∈ S
        · have : ¬ 0 < d i := fun h => hne ⟨i, by simp [hi, h]⟩
          exact le_antisymm (not_lt.mp this) (hd0 i)
        · exact hdS i hi
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun j => y j / d j) hP
      rw [Finset.mem_filter] at hj
      refine ⟨j, hj.1, hj.2, y - (y j / d j) • d, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : 0 < d i
        · have hiS : i ∈ S := by
            by_contra h
            rw [hdS i h] at hi
            exact lt_irrefl _ hi
          have h1 := hmin i (by simp [hiS, hi])
          have h2 := (le_div_iff₀ hi).mp h1
          linarith
        · have h0 : d i = 0 := le_antisymm (not_lt.mp hi) (hd0 i)
          rw [h0]
          simpa using hy.1 i
      · intro i hi
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          rw [div_mul_cancel₀ _ hj.2.ne']
          ring
        · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩)
          rw [hy.2.1 i hiS, hdS i hiS]
          simp
      · rw [dotProduct_sub, dotProduct_smul, had, hy.2.2]
        simp
      · rw [mulVec_sub, mulVec_smul, hKd, smul_zero, sub_zero, sub_dotProduct, smul_dotProduct,
          dotProduct_mulVec_symm hsym y d, hKd]
        simp
    classical
    let J := S.filter fun j => 0 < d j ∧ ∃ y', QPFeas a (S.erase j) y'
    have hJ : J.Nonempty := by
      obtain ⟨j, hjS, hdj, y', hy', _⟩ := hred y0 hy0
      exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hdj, y', hy'⟩⟩
    have hex : ∀ j, j ∈ J → ∃ y, QPFeas a (S.erase j) y ∧
        ∀ y', QPFeas a (S.erase j) y' → y ⬝ᵥ K *ᵥ y ≤ y' ⬝ᵥ K *ᵥ y' := fun j hj =>
      ih (S.erase j) (Finset.erase_ssubset (Finset.mem_filter.mp hj).1)
        (Finset.mem_filter.mp hj).2.2
    choose! ys hys using hex
    obtain ⟨j, hjJ, hjmin⟩ := Finset.exists_min_image J (fun j => ys j ⬝ᵥ K *ᵥ ys j) hJ
    refine ⟨ys j, ⟨(hys j hjJ).1.1, fun i hi => (hys j hjJ).1.2.1 i
      (fun h => hi (Finset.mem_of_mem_erase h)), (hys j hjJ).1.2.2⟩, ?_⟩
    intro y hy
    obtain ⟨j', hj'S, hdj', y', hy', hval⟩ := hred y hy
    have hj'J : j' ∈ J := Finset.mem_filter.mpr ⟨hj'S, hdj', y', hy'⟩
    calc ys j ⬝ᵥ K *ᵥ ys j ≤ ys j' ⬝ᵥ K *ᵥ ys j' := hjmin j' hj'J
      _ ≤ y' ⬝ᵥ K *ᵥ y' := (hys j' hj'J).2 y' hy'
      _ = y ⬝ᵥ K *ᵥ y := hval
  · -- coercive case
    set Δ : Set (ι → ℝ) := {d | ((∀ i, 0 ≤ d i) ∧ (∀ i, i ∉ S → d i = 0)) ∧ ∑ i, d i = 1}
      with hΔ
    have hΔc : IsCompact Δ := by
      refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => 1))
        ((isClosed_nonneg_supp S).inter
          (isClosed_eq (f := fun d : ι → ℝ => ∑ i, d i) (g := fun _ => (1 : ℝ)) (by fun_prop)
            continuous_const))
        ?_
      intro d hd
      refine ⟨fun i => hd.1.1 i, fun i => ?_⟩
      have := Finset.single_le_sum (f := d) (fun i _ => hd.1.1 i) (Finset.mem_univ i)
      rw [hd.2] at this
      exact this
    have hs0 : 0 < ∑ i, y0 i := by
      rcases (Finset.sum_nonneg fun i _ => hy0.1 i : 0 ≤ ∑ i, y0 i).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz : ∀ i, y0 i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy0.1 i).mp h.symm i (Finset.mem_univ i)
        have : y0 = 0 := funext hz
        have h1 := hy0.2.2
        rw [this, dotProduct_zero] at h1
        exact zero_ne_one h1
    have hΔne : Δ.Nonempty := by
      refine ⟨(∑ i, y0 i)⁻¹ • y0, ⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hs0.le) (hy0.1 i)
      · simp [hy0.2.1 i hi]
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum, inv_mul_cancel₀ hs0.ne']
    have hcont : Continuous fun d : ι → ℝ => d ⬝ᵥ K *ᵥ d + (a ⬝ᵥ d) ^ 2 :=
      (continuous_quad K).add ((continuous_lin a).pow 2)
    obtain ⟨d0, hd0Δ, hd0min⟩ := hΔc.exists_isMinOn hΔne hcont.continuousOn
    set c := d0 ⬝ᵥ K *ᵥ d0 + (a ⬝ᵥ d0) ^ 2 with hc
    have hcpos : 0 < c := by
      rcases (add_nonneg (psd_quad_nonneg hK d0) (sq_nonneg (a ⬝ᵥ d0)) : 0 ≤ c).lt_or_eq
        with h | h
      · exact h
      · exfalso
        have h1 : d0 ⬝ᵥ K *ᵥ d0 = 0 := by
          nlinarith [psd_quad_nonneg hK d0, sq_nonneg (a ⬝ᵥ d0)]
        have h2 : a ⬝ᵥ d0 = 0 := by
          have : (a ⬝ᵥ d0) ^ 2 = 0 := by nlinarith [psd_quad_nonneg hK d0, sq_nonneg (a ⬝ᵥ d0)]
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        refine hd ⟨d0, hd0Δ.1.1, hd0Δ.1.2, ?_, h2, (psd_quad_zero_iff hK d0).mp h1⟩
        intro h0
        have := hd0Δ.2
        rw [h0] at this
        simp at this
    set M := y0 ⬝ᵥ K *ᵥ y0 with hM
    set R := Real.sqrt ((M + 1) / c) with hR
    set C : Set (ι → ℝ) := {y | (((∀ i, 0 ≤ y i) ∧ (∀ i, i ∉ S → y i = 0)) ∧ a ⬝ᵥ y = 1) ∧
      y ⬝ᵥ K *ᵥ y ≤ M} with hC
    have hbound : ∀ y, QPFeas a S y → y ⬝ᵥ K *ᵥ y ≤ M → ∀ i, y i ≤ R := by
      intro y hy hyM i
      have hs : 0 < ∑ i, y i := by
        rcases (Finset.sum_nonneg fun i _ => hy.1 i : 0 ≤ ∑ i, y i).lt_or_eq with h | h
        · exact h
        · exfalso
          have hz : ∀ i, y i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy.1 i).mp h.symm i (Finset.mem_univ i)
          have : y = 0 := funext hz
          have h1 := hy.2.2
          rw [this, dotProduct_zero] at h1
          exact zero_ne_one h1
      set s := ∑ i, y i with hsdef
      have hmem : s⁻¹ • y ∈ Δ := by
        refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hs.le) (hy.1 i)
        · simp [hy.2.1 i hi]
        · simp only [Pi.smul_apply, smul_eq_mul]
          rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
      have h1 : c ≤ (s⁻¹ • y) ⬝ᵥ K *ᵥ (s⁻¹ • y) + (a ⬝ᵥ (s⁻¹ • y)) ^ 2 := hd0min hmem
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul, hy.2.2] at h1
      simp only [smul_eq_mul, mul_one] at h1
      have h2 : c * s ^ 2 ≤ M + 1 := by
        have h3 : s⁻¹ * (s⁻¹ * y ⬝ᵥ K *ᵥ y) + s⁻¹ ^ 2 = (y ⬝ᵥ K *ᵥ y + 1) / s ^ 2 := by
          field_simp
        rw [h3, le_div_iff₀ (pow_pos hs 2)] at h1
        linarith
      have h4 : s ^ 2 ≤ (M + 1) / c := by
        rw [le_div_iff₀ hcpos]
        linarith
      have h5 : s ≤ R := by
        rw [hR]
        exact Real.le_sqrt_of_sq_le h4
      exact (Finset.single_le_sum (f := y) (fun i _ => hy.1 i) (Finset.mem_univ i)).trans h5
    have hCc : IsCompact C := by
      refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => R))
        ((((isClosed_nonneg_supp S).inter (isClosed_eq (continuous_lin a) continuous_const))).inter
          (isClosed_le (continuous_quad K) continuous_const)) ?_
      intro y hy
      exact ⟨fun i => hy.1.1.1 i, fun i => hbound y ⟨hy.1.1.1, hy.1.1.2, hy.1.2⟩ hy.2 i⟩
    have hCne : C.Nonempty := ⟨y0, ⟨⟨hy0.1, hy0.2.1⟩, hy0.2.2⟩, le_refl _⟩
    obtain ⟨ys, hysC, hysmin⟩ := hCc.exists_isMinOn hCne (continuous_quad K).continuousOn
    refine ⟨ys, ⟨hysC.1.1.1, hysC.1.1.2, hysC.1.2⟩, ?_⟩
    intro y hy
    by_cases hyM : y ⬝ᵥ K *ᵥ y ≤ M
    · exact hysmin (show y ∈ C from ⟨⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩, hyM⟩)
    · exact hysC.2.trans (not_le.mp hyM).le

/-- The Gaussian tail of the mixture `p` for an outsider with margins `a` and contrast
covariance `K`: `q_ε(c, v)` with `ε - c = aᵀ p` and `v = pᵀ K p`. -/
noncomputable def mixTail (a : ι → ℝ) (K : Matrix ι ι ℝ) (p : ι → ℝ) : ℝ :=
  qeps (a ⬝ᵥ p) 0 (p ⬝ᵥ K *ᵥ p)

/-- The simplex `Δ(S)` over the retained pool. -/
def IsMix (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- `mixTail` is the tail `q_ε(c_z, v_z)` of `eq:summed-tail-def` for the contrast
`g = e_z - p`: with posterior mean `m`, covariance `Sig`, pool `y : ι → Z`, margins
`a_i = ε - m_z + m_{y_i}` and `K_ij = Σ_zz - Σ_{z y_j} - Σ_{y_i z} + Σ_{y_i y_j}`, one has
`ε - c_z = aᵀ p` and `v_z = pᵀ K p` for every `p` in the simplex. -/
theorem mixTail_eq_qeps {Z : Type*} [Fintype Z] [DecidableEq Z] (m : Z → ℝ)
    (Sig : Matrix Z Z ℝ) (z : Z) (y : ι → Z) (ε : ℝ) {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    let g : Z → ℝ := Pi.single z 1 - ∑ i, p i • Pi.single (y i) 1
    mixTail (fun i => ε - m z + m (y i))
        (Matrix.of fun i j => Sig z z - Sig z (y j) - Sig (y i) z + Sig (y i) (y j)) p =
      qeps ε (g ⬝ᵥ m) (g ⬝ᵥ Sig *ᵥ g) := by
  intro g
  have hgm : g ⬝ᵥ m = m z - ∑ i, p i * m (y i) := by
    simp [g, sub_dotProduct, sum_dotProduct, smul_dotProduct]
  have hgdot : ∀ x : Z → ℝ, g ⬝ᵥ x = x z - ∑ i, p i * x (y i) := by
    intro x
    simp [g, sub_dotProduct, sum_dotProduct, smul_dotProduct]
  have hSg : ∀ w, (Sig *ᵥ g) w = Sig w z - ∑ j, p j * Sig w (y j) := by
    intro w
    simp only [g, mulVec_sub, Pi.sub_apply, mulVec_single_one, mulVec_sum, mulVec_smul]
    simp [Finset.sum_apply]
  have hgS : g ⬝ᵥ Sig *ᵥ g = Sig z z - ∑ j, p j * Sig z (y j) -
      ∑ i, p i * (Sig (y i) z - ∑ j, p j * Sig (y i) (y j)) := by
    rw [hgdot]
    simp only [hSg]
  have ha : (fun i => ε - m z + m (y i)) ⬝ᵥ p = ε - g ⬝ᵥ m := by
    rw [hgm]
    simp only [dotProduct]
    have : ∑ i, (ε - m z + m (y i)) * p i = (ε - m z) * ∑ i, p i + ∑ i, p i * m (y i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hp]
    ring
  have hK : p ⬝ᵥ (Matrix.of fun i j => Sig z z - Sig z (y j) - Sig (y i) z + Sig (y i) (y j))
      *ᵥ p = g ⬝ᵥ Sig *ᵥ g := by
    rw [hgS]
    simp only [dotProduct, mulVec, of_apply]
    have h1 : ∀ i, ∑ j, (Sig z z - Sig z (y j) - Sig (y i) z + Sig (y i) (y j)) * p j =
        Sig z z - ∑ j, p j * Sig z (y j) - Sig (y i) z + ∑ j, p j * Sig (y i) (y j) := by
      intro i
      have : ∑ j, (Sig z z - Sig z (y j) - Sig (y i) z + Sig (y i) (y j)) * p j =
          (Sig z z - Sig (y i) z) * ∑ j, p j - ∑ j, p j * Sig z (y j) +
            ∑ j, p j * Sig (y i) (y j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hp]
      ring
    simp only [h1]
    have h2 : ∑ i, p i * (Sig z z - ∑ j, p j * Sig z (y j) - Sig (y i) z +
        ∑ j, p j * Sig (y i) (y j)) =
        (Sig z z - ∑ j, p j * Sig z (y j)) * ∑ i, p i -
          ∑ i, p i * (Sig (y i) z - ∑ j, p j * Sig (y i) (y j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hp]
    ring
  unfold mixTail qeps
  rw [ha, hK]
  have : (ε - g ⬝ᵥ m < 0) ↔ (ε < g ⬝ᵥ m) := by constructor <;> intro h <;> linarith
  simp only [this, sub_zero]

variable {a : ι → ℝ} {K : Matrix ι ι ℝ}

lemma mixTail_of_zero {p : ι → ℝ} (h : p ⬝ᵥ K *ᵥ p = 0) :
    mixTail a K p = if a ⬝ᵥ p < 0 then 1 else 0 := by
  simp [mixTail, qeps, h]

lemma mixTail_of_pos {p : ι → ℝ} (h : p ⬝ᵥ K *ᵥ p ≠ 0) :
    mixTail a K p = Phi (-(a ⬝ᵥ p) / Real.sqrt (p ⬝ᵥ K *ᵥ p)) := by
  simp [mixTail, qeps, h]

/-- **`thm:summed-tail-qp` (c)(i).** For a mixture `p ∈ Δ(S)`, the tail is zero exactly when
`K p = 0` and `aᵀ p ≥ 0`; hence a zero-tail witness exists iff the linear system
`p ≥ 0, 1ᵀ p = 1, K p = 0, aᵀ p ≥ 0` is feasible. -/
theorem qp_zero_tail_iff (hK : K.PosSemidef) :
    (∃ p, IsMix p ∧ mixTail a K p = 0) ↔
      ∃ p, IsMix p ∧ K *ᵥ p = 0 ∧ 0 ≤ a ⬝ᵥ p := by
  constructor
  · rintro ⟨p, hp, h0⟩
    refine ⟨p, hp, ?_⟩
    by_cases hv : p ⬝ᵥ K *ᵥ p = 0
    · refine ⟨(psd_quad_zero_iff hK p).mp hv, ?_⟩
      rw [mixTail_of_zero hv] at h0
      by_contra hneg
      rw [ite_eq_left (not_le.mp hneg)] at h0
      exact one_ne_zero h0
    · rw [mixTail_of_pos hv] at h0
      exact absurd h0 (Phi_pos _).ne'
  · rintro ⟨p, hp, hKp, hap⟩
    refine ⟨p, hp, ?_⟩
    rw [mixTail_of_zero ((psd_quad_zero_iff hK p).mpr hKp), ite_eq_right (not_lt.mpr hap)]

/-- The example of `thm:summed-tail-qp` (c)(i): for `K = [[1,-1],[-1,1]]`, `a = (1,-1)`
the singular zero-margin mixture `p = (1/2, 1/2)` is a zero-tail witness. -/
theorem qp_zero_tail_example :
    (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ∃ p : Fin 2 → ℝ, IsMix p ∧ (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ p = 0 ∧
        (0 : ℝ) ≤ ![1, -1] ⬝ᵥ p := by
  refine ⟨?_, ![1 / 2, 1 / 2], ⟨fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_two]; norm_num⟩, ?_, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [conjTranspose]
    · intro x
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Pi.star_apply]
      simp
      nlinarith [sq_nonneg (x 0 - x 1)]
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]

/-- **`thm:summed-tail-qp` (c)(ii).** If the system (i) is infeasible and `max_i a_i ≤ 0`,
every mixture has tail at least `1/2`. -/
theorem qp_tail_ge_half (hK : K.PosSemidef)
    (hinf : ¬ ∃ p, IsMix p ∧ K *ᵥ p = 0 ∧ 0 ≤ a ⬝ᵥ p) (ha : ∀ i, a i ≤ 0)
    {p : ι → ℝ} (hp : IsMix p) : 1 / 2 ≤ mixTail a K p := by
  have hap : a ⬝ᵥ p ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (ha i) (hp.1 i)
  by_cases hv : p ⬝ᵥ K *ᵥ p = 0
  · rw [mixTail_of_zero hv]
    have : a ⬝ᵥ p < 0 := by
      by_contra h
      exact hinf ⟨p, hp, (psd_quad_zero_iff hK p).mp hv, not_lt.mp h⟩
    rw [ite_eq_left this]
    norm_num
  · rw [mixTail_of_pos hv, ← Phi_zero]
    exact Phi_mono (div_nonneg (by linarith) (Real.sqrt_nonneg _))

/-- **`thm:summed-tail-qp` (c)(iii), feasibility and attainment.** If `max_i a_i > 0` the
homogeneous QP `min {yᵀ K y : y ≥ 0, aᵀ y = 1}` is feasible and attains its minimum, also
for singular `K`. -/
theorem qp_attains (hK : K.PosSemidef) {i : ι} (hi : 0 < a i) :
    ∃ y, QPFeas a Finset.univ y ∧
      ∀ y', QPFeas a Finset.univ y' → y ⬝ᵥ K *ᵥ y ≤ y' ⬝ᵥ K *ᵥ y' := by
  refine qp_attain_aux hK Finset.univ ⟨Pi.single i (a i)⁻¹, fun j => ?_, fun j hj => ?_, ?_⟩
  · by_cases h : j = i
    · subst h
      simpa using (inv_pos.mpr hi).le
    · simp [h]
  · exact absurd (Finset.mem_univ j) hj
  · rw [dotProduct_single, mul_inv_cancel₀ hi.ne']

/-- **`thm:summed-tail-qp` (c)(iii), the minimiser.** Any minimiser `y⋆` of the homogeneous
QP has `1ᵀ y⋆ > 0`, so `p⋆ = y⋆ / (1ᵀ y⋆) ∈ Δ(S)`; if the system (i) is infeasible then
`v⋆ = y⋆ᵀ K y⋆ > 0`, the tail of `p⋆` is `Φ(-1/√v⋆)`, and `p⋆` minimises the Gaussian
tail over the whole simplex. -/
theorem qp_minimizer_optimal (hK : K.PosSemidef) {ys : ι → ℝ}
    (hys : QPFeas a Finset.univ ys)
    (hmin : ∀ y', QPFeas a Finset.univ y' → ys ⬝ᵥ K *ᵥ ys ≤ y' ⬝ᵥ K *ᵥ y') :
    0 < ∑ i, ys i ∧ IsMix ((∑ i, ys i)⁻¹ • ys) ∧
      ((¬ ∃ p, IsMix p ∧ K *ᵥ p = 0 ∧ 0 ≤ a ⬝ᵥ p) →
        0 < ys ⬝ᵥ K *ᵥ ys ∧
        mixTail a K ((∑ i, ys i)⁻¹ • ys) = Phi (-1 / Real.sqrt (ys ⬝ᵥ K *ᵥ ys)) ∧
        ∀ p, IsMix p → mixTail a K ((∑ i, ys i)⁻¹ • ys) ≤ mixTail a K p) := by
  have hs : 0 < ∑ i, ys i := by
    rcases (Finset.sum_nonneg fun i _ => hys.1 i : 0 ≤ ∑ i, ys i).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ i, ys i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hys.1 i).mp h.symm i (Finset.mem_univ i)
      have : ys = 0 := funext hz
      have h1 := hys.2.2
      rw [this, dotProduct_zero] at h1
      exact zero_ne_one h1
  set s := ∑ i, ys i with hsdef
  have hmix : IsMix (s⁻¹ • ys) := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs.le) (hys.1 i)
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
  refine ⟨hs, hmix, fun hinf => ?_⟩
  set v := ys ⬝ᵥ K *ᵥ ys with hv
  have hap : a ⬝ᵥ (s⁻¹ • ys) = s⁻¹ := by rw [dotProduct_smul, hys.2.2]; simp
  have hKp : (s⁻¹ • ys) ⬝ᵥ K *ᵥ (s⁻¹ • ys) = v / s ^ 2 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    field_simp
    rfl
  have hvpos : 0 < v := by
    rcases (psd_quad_nonneg hK ys).lt_or_eq with h | h
    · exact h
    · exfalso
      refine hinf ⟨s⁻¹ • ys, hmix, ?_, ?_⟩
      · rw [mulVec_smul, (psd_quad_zero_iff hK ys).mp h.symm, smul_zero]
      · rw [hap]
        exact (inv_pos.mpr hs).le
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
  have htail : mixTail a K (s⁻¹ • ys) = Phi (-1 / Real.sqrt v) := by
    have hne : (s⁻¹ • ys) ⬝ᵥ K *ᵥ (s⁻¹ • ys) ≠ 0 := by
      rw [hKp]
      positivity
    rw [mixTail_of_pos hne, hap, hKp, Real.sqrt_div hvpos.le, Real.sqrt_sq hs.le]
    congr 1
    field_simp
  refine ⟨hvpos, htail, fun p hp => ?_⟩
  rw [htail]
  have hhalf : Phi (-1 / Real.sqrt v) ≤ 1 / 2 := by
    rw [← Phi_zero]
    exact Phi_mono (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_one hsv.le))
  by_cases hpv : p ⬝ᵥ K *ᵥ p = 0
  · rw [mixTail_of_zero hpv]
    have : a ⬝ᵥ p < 0 := by
      by_contra h
      exact hinf ⟨p, hp, (psd_quad_zero_iff hK p).mp hpv, not_lt.mp h⟩
    rw [ite_eq_left this]
    linarith
  · rw [mixTail_of_pos hpv]
    have hw : 0 < p ⬝ᵥ K *ᵥ p := lt_of_le_of_ne (psd_quad_nonneg hK p) (Ne.symm hpv)
    have hsw : 0 < Real.sqrt (p ⬝ᵥ K *ᵥ p) := Real.sqrt_pos.mpr hw
    rcases le_or_gt (a ⬝ᵥ p) 0 with hle | hgt
    · refine hhalf.trans ?_
      rw [← Phi_zero]
      exact Phi_mono (div_nonneg (by linarith) hsw.le)
    · -- `y = p / (aᵀ p)` is QP-feasible
      set t := a ⬝ᵥ p with ht
      have hfeas : QPFeas a Finset.univ (t⁻¹ • p) := by
        refine ⟨fun i => ?_, fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hgt.le) (hp.1 i)
        · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hgt.ne']
      have h1 := hmin _ hfeas
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at h1
      simp only [smul_eq_mul] at h1
      have h2 : v * t ^ 2 ≤ p ⬝ᵥ K *ᵥ p := by
        have h3 : t⁻¹ * (t⁻¹ * p ⬝ᵥ K *ᵥ p) = p ⬝ᵥ K *ᵥ p / t ^ 2 := by field_simp
        rw [h3, le_div_iff₀ (pow_pos hgt 2)] at h1
        exact h1
      apply Phi_mono
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hsw hsv, one_mul]
      have h4 : Real.sqrt v * t ≤ Real.sqrt (p ⬝ᵥ K *ᵥ p) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, Real.sq_sqrt hvpos.le]
        exact h2
      linarith

end QP

/-! ## `thm:summed-tail-qp` (a), (b): Bayesian validity and weak dominance -/

lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have h1 : gaussianReal 0 1 (Set.Iic x) + gaussianReal 0 1 (Set.Ioi x) = 1 := by
    rw [← measure_union (Set.disjoint_left.mpr fun y hy hy' => not_lt.mpr hy hy')
      measurableSet_Ioi, Set.Iic_union_Ioi, measure_univ]
  rw [stdGaussian_Ioi] at h1
  have h2 : Phi x + Phi (-x) = 1 := by
    unfold Phi
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]
    simp
  linarith

/-- **`thm:summed-tail-qp` (b), weak dominance over equal-budget normal-quantile stopping.**
If `β` is a normal quantile at level `1 - δ/|O_a|` (any `β` with `Φ(β) ≥ 1 - δ/|O_a|`, in
particular `β = Φ⁻¹(1 - δ/|O_a|)`) and `c_z + β √v_z ≤ ε` for every outsider `z`, then the
summed tail `Q_t(a) = ∑_z q_ε(c_z, v_z)` is at most `δ`. -/
theorem summed_tail_weak_dominance {Z : Type*} (O : Finset Z) (c v : Z → ℝ)
    (hv : ∀ z ∈ O, 0 ≤ v z) {δ ε β : ℝ} (hδ : 0 ≤ δ) (hβ : 1 - δ / (O.card : ℝ) ≤ Phi β)
    (h : ∀ z ∈ O, c z + β * Real.sqrt (v z) ≤ ε) :
    ∑ z ∈ O, qeps ε (c z) (v z) ≤ δ := by
  have hterm : ∀ z ∈ O, qeps ε (c z) (v z) ≤ δ / (O.card : ℝ) := by
    intro z hz
    unfold qeps
    by_cases hvz : v z = 0
    · have := h z hz
      rw [hvz, Real.sqrt_zero, mul_zero, add_zero] at this
      rw [ite_eq_left hvz, ite_eq_right (not_lt.mpr this)]
      positivity
    · rw [ite_eq_right hvz]
      have hs : 0 < Real.sqrt (v z) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (hv z hz) (Ne.symm hvz))
      have h1 : -(ε - c z) / Real.sqrt (v z) ≤ -β := by
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hs]
        linarith [h z hz]
      calc Phi (-(ε - c z) / Real.sqrt (v z)) ≤ Phi (-β) := Phi_mono h1
        _ = 1 - Phi β := Phi_neg β
        _ ≤ δ / (O.card : ℝ) := by linarith
  rcases O.eq_empty_or_nonempty with h0 | hne
  · simp [h0, hδ]
  · have hcard : (0 : ℝ) < O.card := by exact_mod_cast hne.card_pos
    calc ∑ z ∈ O, qeps ε (c z) (v z) ≤ ∑ _z ∈ O, δ / (O.card : ℝ) := Finset.sum_le_sum hterm
      _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp

section Posterior

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The regret-exceedance event `max_{z ∈ O_a} μ_z - max_{y ∈ S(a)} μ_y > ε`, written
without maxima so that it also makes sense for an empty outsider set. -/
def exceedSet (O S : Finset Z) (ε : ℝ) : Set (Z → ℝ) :=
  {x | ∃ z ∈ O, ∀ y ∈ S, ε < x z - x y}

lemma exceedSet_eq_sup' {O S : Finset Z} (hO : O.Nonempty) (hS : S.Nonempty) (ε : ℝ) :
    exceedSet O S ε = {x | ε < O.sup' hO x - S.sup' hS x} := by
  ext x
  simp only [exceedSet, Set.mem_ofPred_eq]
  rw [show (ε < O.sup' hO x - S.sup' hS x) ↔ (S.sup' hS x + ε < O.sup' hO x) by
    constructor <;> intro h <;> linarith, Finset.lt_sup'_iff]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [show (S.sup' hS x + ε < x z) ↔ (S.sup' hS x < x z - ε) by
    constructor <;> intro h <;> linarith, Finset.sup'_lt_iff]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  constructor <;> intro h <;> linarith

lemma measurableSet_exceedSet (O S : Finset Z) (ε : ℝ) : MeasurableSet (exceedSet O S ε) := by
  have h : exceedSet O S ε = ⋃ z ∈ O, ⋂ y ∈ S, {x : Z → ℝ | ε < x z - x y} := by
    ext x
    simp [exceedSet]
  rw [h]
  exact Finset.measurableSet_biUnion _ fun z _ => Finset.measurableSet_biInter _ fun y _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply z).sub (measurable_pi_apply y))

/-- The contrast `g_z = e_z - p_z`. -/
def wit (z : Z) (q : Z → ℝ) : Z → ℝ := Pi.single z 1 - q

lemma wit_dotProduct (z : Z) (q x : Z → ℝ) : wit z q ⬝ᵥ x = x z - ∑ y, q y * x y := by
  rw [wit, sub_dotProduct, single_one_dotProduct]
  rfl

/-- The summed tail `Q_t(a) = ∑_{z ∈ O_a} q_ε(c_z, v_z)` of `eq:summed-tail-def`, with
`c_z = g_zᵀ m` and `v_z = g_zᵀ Σ g_z`. -/
noncomputable def Qsum (O : Finset Z) (ε : ℝ) (m : Z → ℝ) (Sig : Matrix Z Z ℝ)
    (p : Z → Z → ℝ) : ℝ :=
  ∑ z ∈ O, qeps ε (wit z (p z) ⬝ᵥ m) (wit z (p z) ⬝ᵥ Sig *ᵥ wit z (p z))

lemma Qsum_nonneg (O : Finset Z) (ε : ℝ) (m : Z → ℝ) (Sig : Matrix Z Z ℝ) (p : Z → Z → ℝ) :
    0 ≤ Qsum O ε m Sig p := Finset.sum_nonneg fun _ _ => qeps_nonneg _ _ _

/-- **`thm:summed-tail-qp` (a), posterior bound.** If under the posterior `ν` every
witness contrast `g_zᵀ μ`, `g_z = e_z - p_z` with `p_z ∈ Δ(S(a))`, is `N(g_zᵀ m, g_zᵀ Σ g_z)`
(as is the case when `ν = N(m, Σ)`), then
`ν(max_{O_a} μ - max_{S(a)} μ > ε) ≤ min(1, Q_t(a))`.  No independence across contrasts
is used. -/
theorem summed_tail_posterior (ν : Measure (Z → ℝ)) [IsProbabilityMeasure ν]
    (O S : Finset Z) (ε : ℝ) (m : Z → ℝ) (Sig : Matrix Z Z ℝ) (p : Z → Z → ℝ)
    (hp0 : ∀ z ∈ O, ∀ y, 0 ≤ p z y) (hpS : ∀ z ∈ O, ∀ y, y ∉ S → p z y = 0)
    (hp1 : ∀ z ∈ O, ∑ y, p z y = 1)
    (hvar : ∀ z ∈ O, 0 ≤ wit z (p z) ⬝ᵥ Sig *ᵥ wit z (p z))
    (hG : ∀ z ∈ O, ν.map (fun x => wit z (p z) ⬝ᵥ x) =
      gaussianReal (wit z (p z) ⬝ᵥ m) (wit z (p z) ⬝ᵥ Sig *ᵥ wit z (p z)).toNNReal) :
    ν (exceedSet O S ε) ≤ min 1 (ENNReal.ofReal (Qsum O ε m Sig p)) := by
  refine le_min prob_le_one ?_
  have hsub : exceedSet O S ε ⊆ ⋃ z ∈ O, (fun x => wit z (p z) ⬝ᵥ x) ⁻¹' Set.Ioi ε := by
    rintro x ⟨z, hz, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioi, exists_prop]
    refine ⟨z, hz, ?_⟩
    rw [wit_dotProduct]
    have h1 : x z - ∑ y, p z y * x y - ε = ∑ y, p z y * (x z - x y - ε) := by
      have : ∑ y, p z y * (x z - x y - ε) = (x z - ε) * ∑ y, p z y - ∑ y, p z y * x y := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [this, hp1 z hz]
      ring
    have hex : ∃ y, 0 < p z y := by
      by_contra hne
      have hz0 : ∀ y, p z y = 0 := fun y =>
        le_antisymm (not_lt.mp fun h => hne ⟨y, h⟩) (hp0 z hz y)
      have := hp1 z hz
      simp [hz0] at this
    have h2 : 0 < ∑ y, p z y * (x z - x y - ε) := by
      refine Finset.sum_pos' (fun y _ => ?_) ?_
      · by_cases hy : y ∈ S
        · exact mul_nonneg (hp0 z hz y) (by linarith [hx y hy])
        · rw [hpS z hz y hy, zero_mul]
      · obtain ⟨y, hy⟩ := hex
        have hyS : y ∈ S := by
          by_contra h
          rw [hpS z hz y h] at hy
          exact lt_irrefl _ hy
        exact ⟨y, Finset.mem_univ y, mul_pos hy (by linarith [hx y hyS])⟩
    linarith
  have hmeas : ∀ z, Measurable fun x : Z → ℝ => wit z (p z) ⬝ᵥ x := fun z => by
    simp only [wit_dotProduct]
    fun_prop
  calc ν (exceedSet O S ε) ≤ ν (⋃ z ∈ O, (fun x => wit z (p z) ⬝ᵥ x) ⁻¹' Set.Ioi ε) :=
        measure_mono hsub
    _ ≤ ∑ z ∈ O, ν ((fun x => wit z (p z) ⬝ᵥ x) ⁻¹' Set.Ioi ε) := measure_biUnion_finset_le _ _
    _ = ∑ z ∈ O, ENNReal.ofReal
          (qeps ε (wit z (p z) ⬝ᵥ m) (wit z (p z) ⬝ᵥ Sig *ᵥ wit z (p z))) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [← Measure.map_apply (hmeas z) measurableSet_Ioi, hG z hz, gaussianReal_Ioi_eq,
          Real.coe_toNNReal _ (hvar z hz)]
    _ = ENNReal.ofReal (Qsum O ε m Sig p) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => qeps_nonneg _ _ _).symm

/-- **`thm:summed-tail-qp` (a), stopping validity without a time-union charge**
(`eq:summed-tail-valid`).  `κ t ω` is a version of the posterior of `μ` given `ℱ_t`
(`hκ`), Gaussian `N(mean t ω, Sig t ω)` in the sense that every linear functional has the
corresponding real Gaussian law (`hGauss`).  The action `ahat t` is `ℱ_t`-measurable, the
witnesses `p t ω a z ∈ Δ(S(a))` are arbitrary functions of the history, and the rule stops
at a time `τ` (with `{τ = t} ∈ ℱ_t`) only when `Q_τ(ahat) ≤ δ` (`hstop`; in particular the
first time `min_a Q_t(a) ≤ δ` with `ahat ∈ argmin`).  Then
`P(τ < ∞, r(ahat_τ) > ε) ≤ δ P(τ < ∞)`, with no union bound over check times. -/
theorem summed_tail_stopping {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ m0)
    {A : Type*} [Fintype A] (O S : A → Finset Z) (ε δ : ℝ)
    (μ : Ω → Z → ℝ)
    (τ : Ω → ℕ∞) (hτ : ∀ t : ℕ, MeasurableSet[ℱ t] {ω | τ ω = t})
    (ahat : ℕ → Ω → A) (hahat : ∀ t a, MeasurableSet[ℱ t] {ω | ahat t ω = a})
    (κ : ℕ → Ω → Measure (Z → ℝ)) [∀ t ω, IsProbabilityMeasure (κ t ω)]
    (hκ : ∀ t (B : Set Ω), MeasurableSet[ℱ t] B → ∀ D : Set (Z → ℝ), MeasurableSet D →
      P (B ∩ μ ⁻¹' D) = ∫⁻ ω in B, κ t ω D ∂P)
    (mean : ℕ → Ω → Z → ℝ) (Sig : ℕ → Ω → Matrix Z Z ℝ)
    (hSig : ∀ t ω (g : Z → ℝ), 0 ≤ g ⬝ᵥ Sig t ω *ᵥ g)
    (hGauss : ∀ t ω (g : Z → ℝ), (κ t ω).map (fun x => g ⬝ᵥ x) =
      gaussianReal (g ⬝ᵥ mean t ω) (g ⬝ᵥ Sig t ω *ᵥ g).toNNReal)
    (p : ℕ → Ω → A → Z → Z → ℝ)
    (hp0 : ∀ t ω a, ∀ z ∈ O a, ∀ y, 0 ≤ p t ω a z y)
    (hpS : ∀ t ω a, ∀ z ∈ O a, ∀ y, y ∉ S a → p t ω a z y = 0)
    (hp1 : ∀ t ω a, ∀ z ∈ O a, ∑ y, p t ω a z y = 1)
    (hstop : ∀ (t : ℕ) ω, τ ω = t →
      Qsum (O (ahat t ω)) ε (mean t ω) (Sig t ω) (p t ω (ahat t ω)) ≤ δ) :
    P {ω | ∃ t : ℕ, τ ω = t ∧ μ ω ∈ exceedSet (O (ahat t ω)) (S (ahat t ω)) ε} ≤
      ENNReal.ofReal δ * P {ω | τ ω ≠ ⊤} := by
  classical
  set B : ℕ × A → Set Ω := fun i => {ω | τ ω = i.1} ∩ {ω | ahat i.1 ω = i.2} with hB
  have hBm : ∀ i, MeasurableSet[ℱ i.1] (B i) := fun i => (hτ i.1).inter (hahat i.1 i.2)
  have hBm0 : ∀ i, MeasurableSet (B i) := fun i => hℱ i.1 _ (hBm i)
  have hsub : {ω | ∃ t : ℕ, τ ω = t ∧ μ ω ∈ exceedSet (O (ahat t ω)) (S (ahat t ω)) ε} ⊆
      ⋃ i : ℕ × A, B i ∩ μ ⁻¹' exceedSet (O i.2) (S i.2) ε := by
    rintro ω ⟨t, ht, hω⟩
    exact Set.mem_iUnion.mpr ⟨(t, ahat t ω), ⟨ht, rfl⟩, hω⟩
  have hone : ∀ i : ℕ × A, P (B i ∩ μ ⁻¹' exceedSet (O i.2) (S i.2) ε) ≤
      ENNReal.ofReal δ * P (B i) := by
    rintro ⟨t, a⟩
    rw [hκ t _ (hBm (t, a)) _ (measurableSet_exceedSet _ _ _)]
    calc ∫⁻ ω in B (t, a), κ t ω (exceedSet (O a) (S a) ε) ∂P
        ≤ ∫⁻ _ω in B (t, a), ENNReal.ofReal δ ∂P := by
          refine setLIntegral_mono' (hBm0 (t, a)) fun ω hω => ?_
          obtain ⟨hω1, hω2⟩ := hω
          simp only [Set.mem_ofPred_eq] at hω1 hω2
          have h1 := summed_tail_posterior (κ t ω) (O a) (S a) ε (mean t ω) (Sig t ω)
            (p t ω a) (hp0 t ω a) (hpS t ω a) (hp1 t ω a) (fun z _ => hSig t ω _)
            (fun z _ => hGauss t ω _)
          have h2 := hstop t ω hω1
          rw [hω2] at h2
          exact (h1.trans (min_le_right _ _)).trans (ENNReal.ofReal_le_ofReal h2)
      _ = ENNReal.ofReal δ * P (B (t, a)) := by
          rw [setLIntegral_const]
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    rintro ⟨t, a⟩ ⟨t', a'⟩ hne
    refine Set.disjoint_left.mpr ?_
    rintro ω ⟨h1, h2⟩ ⟨h1', h2'⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 h1' h2'
    apply hne
    have : (t : ℕ∞) = t' := h1.symm.trans h1'
    have ht : t = t' := by exact_mod_cast this
    subst ht
    rw [← h2, ← h2']
  calc P {ω | ∃ t : ℕ, τ ω = t ∧ μ ω ∈ exceedSet (O (ahat t ω)) (S (ahat t ω)) ε}
      ≤ P (⋃ i : ℕ × A, B i ∩ μ ⁻¹' exceedSet (O i.2) (S i.2) ε) := measure_mono hsub
    _ ≤ ∑' i : ℕ × A, P (B i ∩ μ ⁻¹' exceedSet (O i.2) (S i.2) ε) := measure_iUnion_le _
    _ ≤ ∑' i : ℕ × A, ENNReal.ofReal δ * P (B i) := tsum_le_tsum hone
    _ = ENNReal.ofReal δ * P (⋃ i, B i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj hBm0]
    _ ≤ ENNReal.ofReal δ * P {ω | τ ω ≠ ⊤} := by
        gcongr
        refine Set.iUnion_subset fun i ω hω => ?_
        have : τ ω = i.1 := hω.1
        simp [this]

/-- **`thm:summed-tail-qp` (a), conditional form**: `P(r(ahat) > ε | τ < ∞) ≤ δ`. -/
theorem summed_tail_stopping_cond {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] {δ : ℝ} {E R : Set Ω} (hR : MeasurableSet R) (hER : E ⊆ R)
    (h : P E ≤ ENNReal.ofReal δ * P R) : P[E | R] ≤ ENNReal.ofReal δ := by
  rw [ProbabilityTheory.cond_apply hR, Set.inter_eq_right.mpr hER]
  by_cases h0 : P R = 0
  · have : P E = 0 := measure_mono_null hER h0
    simp [this]
  · calc (P R)⁻¹ * P E ≤ (P R)⁻¹ * (ENNReal.ofReal δ * P R) := by gcongr
      _ = ENNReal.ofReal δ := by
        rw [mul_comm (ENNReal.ofReal δ), ← mul_assoc,
          ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

end Posterior

/-! ## `thm:ev9-ev12-symbolic` (a): the joint `(θ, b)` residual-flow bound -/

section EV9

variable {V E Y A n : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype Y] [Fintype A]
  [Fintype n] [DecidableEq n]

/-- **`thm:ev9-ev12-symbolic` (a), `eq:ev9-joint-flow`.**  Nodes `V`, oriented edges `E`
(`src`, `tgt`, lengths `len`), residual `b` that is `L`-Lipschitz along edges, payoff
`f(u) = φ(u)ᵀθ + b(u)`, retained terminals `yv : Y → V`, anchors `av : A → V` with payoff
intervals `[lo, up]`, excluded node `v` with anchor feature `ψ` and feature slack `sv`.
For a mixture `p ∈ Δ(Y)`, anchor weights `lam` and edge flows `f` with flow conservation
`B f + P p + E_A lam = e_v` (`hflow`), and any upper bound `H` of the linear functional
`(ψ - ∑ p_y φ(y) - ∑ lam_a φ(a))ᵀθ` at the true parameter (in particular
`H = h_Θ(·)` whenever `θ ∈ Θ`), the regret of `v` against the retained terminals is at most
`H + ∑_a (u_a lam_a⁺ - l_a lam_a⁻) + L ∑_e a_e |f_e| + s_v`.  The residual enters only
through edge differences, so a common offset of `b` cancels.  Zero-sum of `lam` is not
needed as a hypothesis (it follows from flow conservation). -/
theorem joint_residual_flow_bound [Nonempty Y]
    (src tgt : E → V) (len : E → ℝ) (L : ℝ) (b : V → ℝ)
    (hLip : ∀ e, |b (src e) - b (tgt e)| ≤ L * len e)
    (φ : V → n → ℝ) (θ : n → ℝ) (yv : Y → V) (av : A → V) (v : V) (lo up : A → ℝ)
    (hlo : ∀ a, lo a ≤ φ (av a) ⬝ᵥ θ + b (av a)) (hup : ∀ a, φ (av a) ⬝ᵥ θ + b (av a) ≤ up a)
    (ψ : n → ℝ) (sv : ℝ) (hsv : (φ v - ψ) ⬝ᵥ θ ≤ sv)
    (p : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (lam : A → ℝ) (f : E → ℝ)
    (hflow : ∀ u : V,
      (∑ e, f e * ((if src e = u then (1 : ℝ) else 0) - (if tgt e = u then (1 : ℝ) else 0))) +
        ∑ y, p y * (if yv y = u then (1 : ℝ) else 0) +
        ∑ a, lam a * (if av a = u then (1 : ℝ) else 0) = if v = u then (1 : ℝ) else 0)
    (H : ℝ) (hH : (ψ - ∑ y, p y • φ (yv y) - ∑ a, lam a • φ (av a)) ⬝ᵥ θ ≤ H) :
    (φ v ⬝ᵥ θ + b v) -
        Finset.univ.sup' Finset.univ_nonempty (fun y => φ (yv y) ⬝ᵥ θ + b (yv y)) ≤
      H + ∑ a, (up a * max (lam a) 0 - lo a * max (-lam a) 0) + L * ∑ e, len e * |f e| + sv := by
  -- the mixture is below the maximum
  have hmax : ∑ y, p y * (φ (yv y) ⬝ᵥ θ + b (yv y)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun y => φ (yv y) ⬝ᵥ θ + b (yv y)) := by
    set Mx := Finset.univ.sup' Finset.univ_nonempty (fun y => φ (yv y) ⬝ᵥ θ + b (yv y))
    calc ∑ y, p y * (φ (yv y) ⬝ᵥ θ + b (yv y)) ≤ ∑ y, p y * Mx :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun y => φ (yv y) ⬝ᵥ θ + b (yv y)) (Finset.mem_univ y)) (hp0 y)
      _ = Mx := by rw [← Finset.sum_mul, hp1, one_mul]
  -- pair flow conservation with `b`
  have hb : b v = ∑ e, f e * (b (src e) - b (tgt e)) + ∑ y, p y * b (yv y) +
      ∑ a, lam a * b (av a) := by
    have h0 : ∑ u, b u * (if v = u then (1 : ℝ) else 0) = b v := by
      simp
    have h1 : ∑ u, b u * ∑ e, f e *
        ((if src e = u then (1 : ℝ) else 0) - (if tgt e = u then (1 : ℝ) else 0)) =
        ∑ e, f e * (b (src e) - b (tgt e)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hpt : ∀ u, b u * (f e * ((if src e = u then (1 : ℝ) else 0) -
          (if tgt e = u then (1 : ℝ) else 0))) =
          (if src e = u then f e * b u else 0) - (if tgt e = u then f e * b u else 0) := by
        intro u
        split_ifs <;> ring
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      ring
    have h2 : ∑ u, b u * ∑ y, p y * (if yv y = u then (1 : ℝ) else 0) =
        ∑ y, p y * b (yv y) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpt : ∀ u, b u * (p y * (if yv y = u then (1 : ℝ) else 0)) =
          (if yv y = u then p y * b u else 0) := by
        intro u
        split_ifs <;> ring
      simp_rw [hpt]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
    have h3 : ∑ u, b u * ∑ a, lam a * (if av a = u then (1 : ℝ) else 0) =
        ∑ a, lam a * b (av a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpt : ∀ u, b u * (lam a * (if av a = u then (1 : ℝ) else 0)) =
          (if av a = u then lam a * b u else 0) := by
        intro u
        split_ifs <;> ring
      simp_rw [hpt]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
    have hsum : ∑ u, b u * ((∑ e, f e *
        ((if src e = u then (1 : ℝ) else 0) - (if tgt e = u then (1 : ℝ) else 0))) +
        ∑ y, p y * (if yv y = u then (1 : ℝ) else 0) +
        ∑ a, lam a * (if av a = u then (1 : ℝ) else 0)) =
        ∑ u, b u * (if v = u then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun u _ => by rw [hflow u]
    simp_rw [mul_add] at hsum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0, h1, h2, h3] at hsum
    exact hsum.symm
  -- the linear functional
  have hg : (ψ - ∑ y, p y • φ (yv y) - ∑ a, lam a • φ (av a)) ⬝ᵥ θ =
      ψ ⬝ᵥ θ - ∑ y, p y * (φ (yv y) ⬝ᵥ θ) - ∑ a, lam a * (φ (av a) ⬝ᵥ θ) := by
    simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hs : (φ v - ψ) ⬝ᵥ θ = φ v ⬝ᵥ θ - ψ ⬝ᵥ θ := sub_dotProduct _ _ _
  -- anchors
  have hanc : ∑ a, lam a * (φ (av a) ⬝ᵥ θ + b (av a)) ≤
      ∑ a, (up a * max (lam a) 0 - lo a * max (-lam a) 0) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rcases le_total 0 (lam a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      nlinarith [hup a]
    · rw [max_eq_right h, max_eq_left (by linarith)]
      nlinarith [hlo a]
  -- edges
  have hedge : ∑ e, f e * (b (src e) - b (tgt e)) ≤ L * ∑ e, len e * |f e| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    calc f e * (b (src e) - b (tgt e)) ≤ |f e * (b (src e) - b (tgt e))| := le_abs_self _
      _ = |f e| * |b (src e) - b (tgt e)| := abs_mul _ _
      _ ≤ |f e| * (L * len e) := mul_le_mul_of_nonneg_left (hLip e) (abs_nonneg _)
      _ = L * (len e * |f e|) := by ring
  have hsplit : ∑ y, p y * (φ (yv y) ⬝ᵥ θ + b (yv y)) =
      ∑ y, p y * (φ (yv y) ⬝ᵥ θ) + ∑ y, p y * b (yv y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hsplit2 : ∑ a, lam a * (φ (av a) ⬝ᵥ θ + b (av a)) =
      ∑ a, lam a * (φ (av a) ⬝ᵥ θ) + ∑ a, lam a * b (av a) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hg] at hH
  rw [hs] at hsv
  linarith

/-- A linear functional on `ℝⁿ` is bounded above iff it vanishes:
`h_{ℝⁿ}(g) < ∞ ↔ g = 0`. -/
lemma bounded_above_iff_zero (g : n → ℝ) : (∃ H : ℝ, ∀ θ : n → ℝ, g ⬝ᵥ θ ≤ H) ↔ g = 0 := by
  constructor
  · rintro ⟨H, hH⟩
    by_contra hg
    have hpos : 0 < g ⬝ᵥ g := by
      rcases (dotProduct_self_nonneg' g).lt_or_eq with h | h
      · exact h
      · exact absurd (eq_zero_of_dotProduct_self_nonpos h.symm.le) hg
    have h1 := hH (((H + 1) / (g ⬝ᵥ g)) • g)
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h1
    linarith
  · rintro rfl
    exact ⟨0, fun θ => by simp⟩

/-- **`thm:ev9-ev12-symbolic` (a), partial identification.**  With no parameter information
(`Θ = ℝ^d`) the support-function term of `eq:ev9-joint-flow` is finite for some mixture
`p ∈ Δ(Y)` and zero-sum anchor weights `lam` iff `ψ_v ∈ conv(φ(Y)) + W_A`,
`W_A = span {φ(a) - φ(a₀)}`.  (Finiteness of the whole bound also needs a conserving flow,
which exists on a connected graph; the manuscript leaves this implicit.) -/
theorem partial_identification [DecidableEq A] (φY : Y → n → ℝ) (φA : A → n → ℝ) (a0 : A)
    (ψ : n → ℝ) :
    (∃ p : Y → ℝ, (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 ∧ ∃ lam : A → ℝ, ∑ a, lam a = 0 ∧
        ∃ H : ℝ, ∀ θ : n → ℝ, (ψ - ∑ y, p y • φY y - ∑ a, lam a • φA a) ⬝ᵥ θ ≤ H) ↔
      ∃ p : Y → ℝ, (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 ∧
        ∃ w ∈ Submodule.span ℝ (Set.range fun a => φA a - φA a0), ψ = ∑ y, p y • φY y + w := by
  constructor
  · rintro ⟨p, hp0, hp1, lam, hlam, hH⟩
    have hz := (bounded_above_iff_zero _).mp hH
    refine ⟨p, hp0, hp1, ∑ a, lam a • (φA a - φA a0), ?_, ?_⟩
    · exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · have h1 : ∑ a, lam a • (φA a - φA a0) = ∑ a, lam a • φA a := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, hlam, zero_smul, sub_zero]
      rw [h1]
      have h2 : ψ - ∑ y, p y • φY y - ∑ a, lam a • φA a = 0 := hz
      have h3 : ψ = ψ - ∑ y, p y • φY y - ∑ a, lam a • φA a +
          (∑ y, p y • φY y + ∑ a, lam a • φA a) := by abel
      rw [h2, zero_add] at h3
      exact h3
  · rintro ⟨p, hp0, hp1, w, hw, hψ⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    refine ⟨p, hp0, hp1, fun a => c a - (if a = a0 then ∑ a', c a' else 0), ?_, 0, ?_⟩
    · show ∑ a, (c a - (if a = a0 then ∑ a', c a' else 0)) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    · have h1 : ∑ a, (c a - (if a = a0 then ∑ a', c a' else 0)) • φA a = w := by
        rw [← hc]
        have hpt : ∀ a, (c a - (if a = a0 then ∑ a', c a' else 0)) • φA a =
            c a • φA a - (if a = a0 then (∑ a', c a') • φA a0 else 0) := by
          intro a
          by_cases h : a = a0
          · rw [h]
            simp [sub_smul]
          · simp [h]
        simp_rw [hpt]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true, smul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_smul]
      intro θ
      show (ψ - ∑ y, p y • φY y -
        ∑ a, (c a - (if a = a0 then ∑ a', c a' else 0)) • φA a) ⬝ᵥ θ ≤ 0
      rw [h1, hψ]
      have : ∑ y, p y • φY y + w - ∑ y, p y • φY y - w = 0 := by abel
      rw [this]
      simp

end EV9

/-! ## `thm:ev9-ev12-symbolic` (b): dual capacity envelopes and symbolic exchange -/

section EV12

variable {M Site K n : Type*} [Fintype K] [DecidableEq M] [DecidableEq Site] [Fintype n]

/-- **`thm:ev9-ev12-symbolic` (b), dual-certified capacity envelope.**  For a partial state
`Q`, permitted unused sites `I`, and any legal continuation `R` (`q` moves on distinct
sites of `I`, with `c(Q ∪ R) ≤ B`), every dual certificate `(lam, τ, ν)` satisfying
`eq:ev12-dual` gives `c_ℓ(Q ∪ R) ≤ U_ℓ^*(Q, I, q)`. -/
theorem dual_capacity_envelope (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (ℓ : K)
    (Q R : Finset M) (I : Finset Site) (q : ℕ)
    (hRcard : R.card = q) (hRinj : Set.InjOn site (R : Set M)) (hRI : ∀ m ∈ R, site m ∈ I)
    (hRcap : ∀ k, ∑ m ∈ Q, c m k + ∑ m ∈ R, c m k ≤ Bcap k)
    (lam : Site → ℝ) (hlam : ∀ i ∈ I, 0 ≤ lam i) (τ : ℝ) (ν : K → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (hdual : ∀ m, site m ∈ I → c m ℓ ≤ lam (site m) + τ + ∑ k, ν k * c m k) :
    ∑ m ∈ Q, c m ℓ + ∑ m ∈ R, c m ℓ ≤
      min (Bcap ℓ) (∑ m ∈ Q, c m ℓ + ∑ i ∈ I, lam i + q * τ +
        ∑ k, ν k * (Bcap k - ∑ m ∈ Q, c m k)) := by
  refine le_min (hRcap ℓ) ?_
  have h1 : ∑ m ∈ R, c m ℓ ≤ ∑ m ∈ R, (lam (site m) + τ + ∑ k, ν k * c m k) :=
    Finset.sum_le_sum fun m hm => hdual m (hRI m hm)
  have h2 : ∑ m ∈ R, (lam (site m) + τ + ∑ k, ν k * c m k) =
      ∑ m ∈ R, lam (site m) + q * τ + ∑ k, ν k * ∑ m ∈ R, c m k := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hRcard, nsmul_eq_mul,
      Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have h3 : ∑ m ∈ R, lam (site m) ≤ ∑ i ∈ I, lam i := by
    rw [← Finset.sum_image (f := lam) (by intro x hx y hy h; exact hRinj hx hy h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hlam i hi
    intro i hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    exact hRI m hm
  have h4 : ∑ k, ν k * ∑ m ∈ R, c m k ≤ ∑ k, ν k * (Bcap k - ∑ m ∈ Q, c m k) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by linarith [hRcap k]) (hν k)
  linarith

/-- **`thm:ev9-ev12-symbolic` (b), monotone tightening under nested refinement.**  The same
dual certificate remains feasible for `Q' = Q ∪ {m₀}` (sites `I \ {site m₀}`, `q - 1`
remaining moves) and its envelope value does not increase; hence
`U^*(Q') ≤ U^*(Q)`. -/
theorem dual_envelope_refine (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (ℓ : K)
    (Q : Finset M) (I : Finset Site) (q : ℕ) (lam : Site → ℝ) (τ : ℝ) (ν : K → ℝ)
    (hdual : ∀ m, site m ∈ I → c m ℓ ≤ lam (site m) + τ + ∑ k, ν k * c m k)
    (m0 : M) (hm0 : site m0 ∈ I) (hm0Q : m0 ∉ Q) (hq : 1 ≤ q) :
    (∀ m, site m ∈ I.erase (site m0) → c m ℓ ≤ lam (site m) + τ + ∑ k, ν k * c m k) ∧
    min (Bcap ℓ) (∑ m ∈ insert m0 Q, c m ℓ + ∑ i ∈ I.erase (site m0), lam i +
        ((q - 1 : ℕ) : ℝ) * τ + ∑ k, ν k * (Bcap k - ∑ m ∈ insert m0 Q, c m k)) ≤
      min (Bcap ℓ) (∑ m ∈ Q, c m ℓ + ∑ i ∈ I, lam i + q * τ +
        ∑ k, ν k * (Bcap k - ∑ m ∈ Q, c m k)) := by
  refine ⟨fun m hm => hdual m (Finset.mem_of_mem_erase hm), min_le_min le_rfl ?_⟩
  have h1 : ∑ i ∈ I, lam i = lam (site m0) + ∑ i ∈ I.erase (site m0), lam i :=
    (Finset.add_sum_erase I lam hm0).symm
  have h2 : (((q - 1 : ℕ)) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq]
    simp
  have h3 : ∑ k, ν k * (Bcap k - ∑ m ∈ insert m0 Q, c m k) =
      ∑ k, ν k * (Bcap k - ∑ m ∈ Q, c m k) - ∑ k, ν k * c m0 k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_insert hm0Q]
    ring
  rw [Finset.sum_insert hm0Q, h1, h2, h3]
  linarith [hdual m0 hm0]

/-- **`thm:ev9-ev12-symbolic` (b), capacity-aware exchange.**  Let `Zc` be a legal
completion (exactly `D` moves on distinct sites) containing the rival move `b`, and let `a`
be a target move whose site is free once `b` is removed.  If a validated capacity envelope
`U ≥ c(Zc)` satisfies `U + c_a - c_b ≤ B`, then the swapped completion
`Z' = (Zc \ {b}) ∪ {a}` is legal, contains `a`, and its additive feature is that of `Zc`
with `g_b` replaced by `g_a`. -/
theorem capacity_swap_legal (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ)
    (Zc : Finset M) (a b : M) (U : K → ℝ)
    (hcard : Zc.card = D) (hinj : Set.InjOn site (Zc : Set M)) (hb : b ∈ Zc) (ha : a ∉ Zc)
    (hsite : ∀ m ∈ Zc, m ≠ b → site m ≠ site a)
    (hU : ∀ k, ∑ m ∈ Zc, c m k ≤ U k) (hswap : ∀ k, U k + c a k - c b k ≤ Bcap k) :
    (insert a (Zc.erase b)).card = D ∧
      Set.InjOn site ((insert a (Zc.erase b) : Finset M) : Set M) ∧
      (∀ k, ∑ m ∈ insert a (Zc.erase b), c m k ≤ Bcap k) ∧ a ∈ insert a (Zc.erase b) ∧
      ∀ g : M → n → ℝ, ∑ m ∈ insert a (Zc.erase b), g m = ∑ m ∈ Zc, g m - g b + g a := by
  have ha' : a ∉ Zc.erase b := fun h => ha (Finset.mem_of_mem_erase h)
  refine ⟨?_, ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem ha', Finset.card_erase_add_one hb, hcard]
  · intro x hx y hy hxy
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hx hy
    rcases hx with rfl | ⟨hxb, hxZ⟩
    · rcases hy with rfl | ⟨hyb, hyZ⟩
      · rfl
      · exact absurd hxy.symm (hsite y hyZ hyb)
    · rcases hy with rfl | ⟨hyb, hyZ⟩
      · exact absurd hxy (hsite x hxZ hxb)
      · exact hinj hxZ hyZ hxy
  · intro k
    rw [Finset.sum_insert ha', Finset.sum_erase_eq_sub hb]
    linarith [hU k, hswap k]
  · intro g
    rw [Finset.sum_insert ha', Finset.sum_erase_eq_sub hb]
    abel

/-- **`thm:ev9-ev12-symbolic` (b), soundness of the exchange bound.**  With additive payoff
`f(Z) = (∑_{m ∈ Z} g_m)ᵀθ + ρ(Z)` and `Vstar ≥ f(Y)` for every legal completion `Y ∋ a`
(e.g. `Vstar = max_{Y ∈ S^*(a)} f(Y)`), for every mixture `w` over eligible swaps
`E_U = {b ∈ Zc : U + c_a - c_b ≤ B}` (whose removal frees the site of `a`):
`f(Zc) - Vstar ≤ ∑_b w_b ((g_b - g_a)ᵀθ + ρ(Zc) - ρ(Z'_b))`. -/
theorem capacity_swap_regret (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ)
    (Zc : Finset M) (a : M) (U : K → ℝ) (g : M → n → ℝ) (θ : n → ℝ) (ρ : Finset M → ℝ)
    (Vstar : ℝ)
    (hV : ∀ Y : Finset M, a ∈ Y → Y.card = D → Set.InjOn site (Y : Set M) →
      (∀ k, ∑ m ∈ Y, c m k ≤ Bcap k) → (∑ m ∈ Y, g m) ⬝ᵥ θ + ρ Y ≤ Vstar)
    (hcard : Zc.card = D) (hinj : Set.InjOn site (Zc : Set M)) (ha : a ∉ Zc)
    (hU : ∀ k, ∑ m ∈ Zc, c m k ≤ U k)
    (EU : Finset M) (hEU : ∀ b ∈ EU, b ∈ Zc ∧ (∀ m ∈ Zc, m ≠ b → site m ≠ site a) ∧
      ∀ k, U k + c a k - c b k ≤ Bcap k)
    (w : M → ℝ) (hw0 : ∀ b ∈ EU, 0 ≤ w b) (hw1 : ∑ b ∈ EU, w b = 1) :
    (∑ m ∈ Zc, g m) ⬝ᵥ θ + ρ Zc - Vstar ≤
      ∑ b ∈ EU, w b * ((g b - g a) ⬝ᵥ θ + ρ Zc - ρ (insert a (Zc.erase b))) := by
  have hone : ∀ b ∈ EU, (∑ m ∈ Zc, g m) ⬝ᵥ θ + ρ Zc - Vstar ≤
      (g b - g a) ⬝ᵥ θ + ρ Zc - ρ (insert a (Zc.erase b)) := by
    intro b hbE
    obtain ⟨hb, hsite, hswap⟩ := hEU b hbE
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      capacity_swap_legal (n := n) site c Bcap D Zc a b U hcard hinj hb ha hsite hU hswap
    have h6 := hV _ h4 h1 h2 h3
    rw [h5 g, add_dotProduct, sub_dotProduct] at h6
    rw [sub_dotProduct]
    linarith
  calc (∑ m ∈ Zc, g m) ⬝ᵥ θ + ρ Zc - Vstar
      = ∑ b ∈ EU, w b * ((∑ m ∈ Zc, g m) ⬝ᵥ θ + ρ Zc - Vstar) := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hone b hb) (hw0 b hb)

end EV12

/-! ## `thm:observable-completeness-v12` and `prop:v12-composition` -/

section InfoFloor

variable {n X : Type*} [Fintype n] [DecidableEq n]

lemma qinv_pair_floor {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (x y : n → ℝ) {b gap : ℝ} (hb : 0 < b) (hgap : 0 ≤ gap)
    (h : gap < b * Real.sqrt (qinv V (x - y))) :
    gap ^ 2 / (4 * b ^ 2) < max (qinv V x) (qinv V y) := by
  set Mx := max (qinv V x) (qinv V y) with hMx
  have hM0 : 0 ≤ Mx := (hV.qinv_nonneg hlam x).trans (le_max_left _ _)
  have hx : Real.sqrt (qinv V x) ≤ Real.sqrt Mx := Real.sqrt_le_sqrt (le_max_left _ _)
  have hy : Real.sqrt (qinv V y) ≤ Real.sqrt Mx := Real.sqrt_le_sqrt (le_max_right _ _)
  have hs := hV.sqrt_qinv_sub_le hlam x y
  have h1 : gap < 2 * b * Real.sqrt Mx := by
    have : b * Real.sqrt (qinv V (x - y)) ≤ b * (2 * Real.sqrt Mx) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    linarith
  have h2 : gap ^ 2 < (2 * b * Real.sqrt Mx) ^ 2 := pow_lt_pow_left₀ h1 hgap two_ne_zero
  rw [mul_pow, mul_pow, Real.sq_sqrt hM0] at h2
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [h2]

/-- **`thm:observable-completeness-v12` (a)(i), observable information floor.**  `V` is the
stored precision matrix (`Coercive V lam`, e.g. `λI + ∑ φφᵀ`), `y` the empirical-best
materialised terminal, `z` an active materialised terminal whose (capped) upper bound `Ut`
is at most the empirical-leader singleton bound and exceeds `ε`.  Then some materialised
terminal has information rate `J_t(x) > (1/c_max) log(1 + ε²/(4β²)) ≥ τ_t`; so the
forced-expansion fallback (all `J_t(x) < τ_t`) can only trigger on a frontier node. -/
theorem info_floor_terminal {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (T : Finset X) (φ : X → n → ℝ) (m : n → ℝ) (cost : X → ℝ) {cmax β ε ϑ : ℝ}
    (hc0 : ∀ x ∈ T, 0 < cost x) (hcmax : ∀ x ∈ T, cost x ≤ cmax) (hβ : 0 < β) (hε : 0 < ε)
    (hϑ1 : ϑ ≤ 1) {y z : X} (hy : y ∈ T) (hz : z ∈ T)
    (hbest : φ z ⬝ᵥ m ≤ φ y ⬝ᵥ m) {Ut : ℝ}
    (hcap : Ut ≤ (φ z - φ y) ⬝ᵥ m + β * Real.sqrt (qinv V (φ z - φ y))) (hact : ε < Ut) :
    ∃ x ∈ T, ϑ / cmax * Real.log (1 + ε ^ 2 / (4 * β ^ 2)) <
        (1 / cost x) * Real.log (1 + qinv V (φ x)) ∧
      (1 / cmax) * Real.log (1 + ε ^ 2 / (4 * β ^ 2)) <
        (1 / cost x) * Real.log (1 + qinv V (φ x)) := by
  have hgap : ε < β * Real.sqrt (qinv V (φ z - φ y)) := by
    rw [sub_dotProduct] at hcap
    linarith
  have hM := qinv_pair_floor hV hlam (φ z) (φ y) hβ hε.le hgap
  obtain ⟨x, hxT, hx⟩ : ∃ x ∈ T, ε ^ 2 / (4 * β ^ 2) < qinv V (φ x) := by
    rcases lt_max_iff.mp hM with h | h
    · exact ⟨z, hz, h⟩
    · exact ⟨y, hy, h⟩
  have hu0 : 0 < ε ^ 2 / (4 * β ^ 2) := by positivity
  have hlog0 : 0 < Real.log (1 + ε ^ 2 / (4 * β ^ 2)) := Real.log_pos (by linarith)
  have hlog : Real.log (1 + ε ^ 2 / (4 * β ^ 2)) < Real.log (1 + qinv V (φ x)) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hcx := hc0 x hxT
  have hcm : 0 < cmax := hcx.trans_le (hcmax x hxT)
  have hinv : 1 / cmax ≤ 1 / cost x := one_div_le_one_div_of_le hcx (hcmax x hxT)
  have hmain : (1 / cmax) * Real.log (1 + ε ^ 2 / (4 * β ^ 2)) <
      (1 / cost x) * Real.log (1 + qinv V (φ x)) :=
    calc (1 / cmax) * Real.log (1 + ε ^ 2 / (4 * β ^ 2))
        ≤ (1 / cost x) * Real.log (1 + ε ^ 2 / (4 * β ^ 2)) :=
          mul_le_mul_of_nonneg_right hinv hlog0.le
      _ < (1 / cost x) * Real.log (1 + qinv V (φ x)) :=
          mul_lt_mul_of_pos_left hlog (by positivity)
  refine ⟨x, hxT, lt_of_le_of_lt ?_ hmain, hmain⟩
  have : ϑ / cmax ≤ 1 / cmax := div_le_div_of_nonneg_right hϑ1 hcm.le
  exact mul_le_mul_of_nonneg_right this hlog0.le

/-- **`thm:observable-completeness-v12` (a)(ii), determinant gain.**  A measurement of `x`
changes the stored `log det V_t` by exactly `c_x J_t(x) = log(1 + φ_xᵀ V_t⁻¹ φ_x)` (no
`χ = min(1, σ²)` mismatch), hence by at least `c_min τ_t` when it passes the test
`J_t(x) ≥ τ_t`. -/
theorem info_floor_logdet {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φx : n → ℝ) {c cmin τ : ℝ} (hc : 0 < c) (hcmin : cmin ≤ c) (hτ0 : 0 ≤ τ)
    (hJ : τ ≤ (1 / c) * Real.log (1 + qinv V φx)) :
    Real.log (V + vecMulVec φx φx).det - Real.log V.det =
        c * ((1 / c) * Real.log (1 + qinv V φx)) ∧
      cmin * τ ≤ Real.log (V + vecMulVec φx φx).det - Real.log V.det := by
  have hd := hV.det_pos hlam
  have hq := hV.qinv_nonneg hlam φx
  have h1 : Real.log (V + vecMulVec φx φx).det - Real.log V.det =
      c * ((1 / c) * Real.log (1 + qinv V φx)) := by
    have hc' : c * ((1 / c) * Real.log (1 + qinv V φx)) = Real.log (1 + qinv V φx) := by
      field_simp
    rw [hc', hV.det_rank_one hlam, Real.log_mul hd.ne' (by linarith)]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  calc cmin * τ ≤ c * τ := mul_le_mul_of_nonneg_right hcmin hτ0
    _ ≤ c * ((1 / c) * Real.log (1 + qinv V φx)) := mul_le_mul_of_nonneg_left hJ hc.le

/-- **`thm:observable-completeness-v12` (b), certified finite-precision reserve.**  With
`a_* = 3ε/4`, `b_t = max(1, β_t)`, `T_t = a_*² / (c_max (4 b_t² + a_*²))`: if the
approximate leader `y` satisfies `m_z - m_y ≤ ε/8`, the validated singleton upper bound
has excess at most `ε/8` and exceeds `ε`, and the validated lower rates `Jlo` are within
`T_t/8` of `J_t`, then some materialised terminal has `J_t(x) > T_t` and
`Jlo(x) > (7/8) T_t > T_t/2`: an accepted query exists, with no boundary-equality ties. -/
theorem v12_reserve {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (T : Finset X) (φ : X → n → ℝ) (m : n → ℝ) (cost : X → ℝ) {cmax β ε : ℝ}
    (hc0 : ∀ x ∈ T, 0 < cost x) (hcmax : ∀ x ∈ T, cost x ≤ cmax) (hε : 0 < ε)
    {y z : X} (hy : y ∈ T) (hz : z ∈ T) (hlead : φ z ⬝ᵥ m - φ y ⬝ᵥ m ≤ ε / 8) {Uhi : ℝ}
    (hcap : Uhi ≤ (φ z - φ y) ⬝ᵥ m + β * Real.sqrt (qinv V (φ z - φ y)) + ε / 8)
    (hact : ε < Uhi) (Jlo : X → ℝ)
    (hJlo : ∀ x ∈ T, (1 / cost x) * Real.log (1 + qinv V (φ x)) -
      (3 * ε / 4) ^ 2 / (cmax * (4 * (max 1 β) ^ 2 + (3 * ε / 4) ^ 2)) / 8 ≤ Jlo x) :
    ∃ x ∈ T,
      (3 * ε / 4) ^ 2 / (cmax * (4 * (max 1 β) ^ 2 + (3 * ε / 4) ^ 2)) <
          (1 / cost x) * Real.log (1 + qinv V (φ x)) ∧
        7 / 8 * ((3 * ε / 4) ^ 2 / (cmax * (4 * (max 1 β) ^ 2 + (3 * ε / 4) ^ 2))) < Jlo x ∧
        (3 * ε / 4) ^ 2 / (cmax * (4 * (max 1 β) ^ 2 + (3 * ε / 4) ^ 2)) / 2 < Jlo x := by
  set a1 := 3 * ε / 4 with ha1
  set bt := max 1 β with hbt
  have hbt0 : 0 < bt := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ha10 : 0 < a1 := by positivity
  have hsq0 : 0 ≤ Real.sqrt (qinv V (φ z - φ y)) := Real.sqrt_nonneg _
  have hgap : a1 < bt * Real.sqrt (qinv V (φ z - φ y)) := by
    rw [sub_dotProduct] at hcap
    have h1 : a1 < β * Real.sqrt (qinv V (φ z - φ y)) := by
      rw [ha1]
      linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq0)
  have hM := qinv_pair_floor hV hlam (φ z) (φ y) hbt0 ha10.le hgap
  obtain ⟨x, hxT, hx⟩ : ∃ x ∈ T, a1 ^ 2 / (4 * bt ^ 2) < qinv V (φ x) := by
    rcases lt_max_iff.mp hM with h | h
    · exact ⟨z, hz, h⟩
    · exact ⟨y, hy, h⟩
  set u := a1 ^ 2 / (4 * bt ^ 2) with hu
  have hu0 : 0 < u := by positivity
  have hlog1 : u / (1 + u) ≤ Real.log (1 + u) := by
    have h1 := Real.log_le_sub_one_of_pos (x := 1 / (1 + u)) (by positivity)
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h1
    have h2 : u / (1 + u) = 1 - 1 / (1 + u) := by
      field_simp
      ring
    linarith
  have hlog2 : Real.log (1 + u) < Real.log (1 + qinv V (φ x)) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hcx := hc0 x hxT
  have hcm : 0 < cmax := hcx.trans_le (hcmax x hxT)
  have hinv : 1 / cmax ≤ 1 / cost x := one_div_le_one_div_of_le hcx (hcmax x hxT)
  have hTt : a1 ^ 2 / (cmax * (4 * bt ^ 2 + a1 ^ 2)) = (1 / cmax) * (u / (1 + u)) := by
    rw [hu]
    field_simp
  have hTpos : 0 < a1 ^ 2 / (cmax * (4 * bt ^ 2 + a1 ^ 2)) := by positivity
  have hmain : a1 ^ 2 / (cmax * (4 * bt ^ 2 + a1 ^ 2)) <
      (1 / cost x) * Real.log (1 + qinv V (φ x)) := by
    rw [hTt]
    have hl0 : 0 < Real.log (1 + qinv V (φ x)) :=
      lt_of_le_of_lt (le_trans (by positivity) hlog1) hlog2
    calc (1 / cmax) * (u / (1 + u)) < (1 / cmax) * Real.log (1 + qinv V (φ x)) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hlog1 hlog2) (by positivity)
      _ ≤ (1 / cost x) * Real.log (1 + qinv V (φ x)) :=
          mul_le_mul_of_nonneg_right hinv hl0.le
  have hJ := hJlo x hxT
  refine ⟨x, hxT, hmain, ?_, ?_⟩ <;> linarith

/-- **`prop:v12-composition`, soundness.**  If both the conic bound `U_B` and an optional
symbolic bound `U_E ∈ [-∞, +∞]` dominate the regret `r`, so does their minimum. -/
theorem composition_sound {r UB UE : EReal} (hB : r ≤ UB) (hE : r ≤ UE) : r ≤ min UB UE :=
  le_min hB hE

/-- **`prop:v12-composition`, completeness.**  Replacing a node bound by
`Ũ = min(U_B, U_E)` keeps the observable information floor of
`thm:observable-completeness-v12`: if the composed bound of an active materialised terminal
`z` exceeds `ε`, where `U_B(z)` is capped by the empirical-leader singleton bound, then
some materialised terminal still has `J_t(x) > τ_t`. -/
theorem composition_complete {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (T : Finset X) (φ : X → n → ℝ) (m : n → ℝ) (cost : X → ℝ) {cmax β ε ϑ : ℝ}
    (hc0 : ∀ x ∈ T, 0 < cost x) (hcmax : ∀ x ∈ T, cost x ≤ cmax) (hβ : 0 < β) (hε : 0 < ε)
    (hϑ1 : ϑ ≤ 1) {y z : X} (hy : y ∈ T) (hz : z ∈ T)
    (hbest : φ z ⬝ᵥ m ≤ φ y ⬝ᵥ m) {UB : ℝ} (UE : EReal)
    (hcap : UB ≤ (φ z - φ y) ⬝ᵥ m + β * Real.sqrt (qinv V (φ z - φ y)))
    (hact : (ε : EReal) < min (UB : EReal) UE) :
    ∃ x ∈ T, ϑ / cmax * Real.log (1 + ε ^ 2 / (4 * β ^ 2)) <
        (1 / cost x) * Real.log (1 + qinv V (φ x)) := by
  have h1 : ε < UB := by exact_mod_cast (lt_min_iff.mp hact).1
  obtain ⟨x, hx, h, _⟩ := info_floor_terminal hV hlam T φ m cost hc0 hcmax hβ hε hϑ1 hy hz
    hbest hcap h1
  exact ⟨x, hx, h⟩

end InfoFloor

/-! ## `thm:lipschitz-impossibility` -/

section Lipschitz

/-- **`thm:lipschitz-impossibility` (a), `eq:lipschitz-prop` on the coverage event.**
On the event that every observed terminal satisfies `μ^*(y) ≤ u_μ(y)` and the true
parameter lies in the safe set (so that `Hs y` bounds
`sup_{θ ∈ E^safe, φ ∈ Φ̂(v)} (φ - φ(y))ᵀθ` from below at `θ^*`), every terminal `z` under the
node `v` (centre `cv`, metric radius `rd`) satisfies
`μ^*(z) ≤ min_{y ∈ O_t} (u_μ(y) + Hs y + L (d(c_v, y) + r_d(v)))`. -/
theorem lipschitz_propagation {Zt n : Type*} [PseudoMetricSpace Zt] [Fintype n]
    (φ : Zt → n → ℝ) (θ : n → ℝ) (b : Zt → ℝ) {L : ℝ} (hL : 0 ≤ L) (Zv : Set Zt)
    (Obs : Finset Zt) (hObs : Obs.Nonempty)
    (hLip : ∀ z ∈ Zv, ∀ y ∈ Obs, |b z - b y| ≤ L * dist z y)
    (u : Zt → ℝ) (hu : ∀ y ∈ Obs, φ y ⬝ᵥ θ + b y ≤ u y)
    (cv : Zt) (rd : ℝ) (hrd : ∀ z ∈ Zv, dist z cv ≤ rd)
    (Hs : Zt → ℝ) (hH : ∀ y ∈ Obs, ∀ z ∈ Zv, (φ z - φ y) ⬝ᵥ θ ≤ Hs y) :
    ∀ z ∈ Zv, φ z ⬝ᵥ θ + b z ≤
      Obs.inf' hObs (fun y => u y + Hs y + L * (dist cv y + rd)) := by
  intro z hz
  refine (Finset.le_inf'_iff hObs _).mpr fun y hy => ?_
  have h1 := hH y hy z hz
  rw [sub_dotProduct] at h1
  have h2 := (abs_le.mp (hLip z hz y hy)).2
  have h3 : dist z y ≤ dist cv y + rd := by
    calc dist z y ≤ dist z cv + dist cv y := dist_triangle _ _ _
      _ ≤ dist cv y + rd := by linarith [hrd z hz]
  have h4 : L * dist z y ≤ L * (dist cv y + rd) := mul_le_mul_of_nonneg_left h3 hL
  linarith [hu y hy]

/-- **`thm:lipschitz-impossibility` (a), error budget.**  Discovery-order spending
`δ_k = (δ/2) / (k (k+1))`, `k ≥ 1` (indexed here by `k + 1`), plus `δ/2` for the parameter
set, gives simultaneous failure probability at most `δ`, independently of `|Z^*|`. -/
theorem lipschitz_error_budget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {δ : ℝ}
    (hδ : 0 ≤ δ) (BadCI : ℕ → Set Ω) (BadPar : Set Ω)
    (hCI : ∀ k : ℕ, P (BadCI k) ≤ ENNReal.ofReal (δ / 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))))
    (hPar : P BadPar ≤ ENNReal.ofReal (δ / 2)) :
    P ((⋃ k, BadCI k) ∪ BadPar) ≤ ENNReal.ofReal δ := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, δ / 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      δ / 2 * (1 - 1 / ((N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  have htsum : ∑' k : ℕ, ENNReal.ofReal (δ / 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤
      ENNReal.ofReal (δ / 2) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg (div_nonneg hδ (by norm_num)) (by positivity)), hpart N]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    nlinarith [mul_nonneg hδ h1]
  calc P ((⋃ k, BadCI k) ∪ BadPar) ≤ P (⋃ k, BadCI k) + P BadPar := measure_union_le _ _
    _ ≤ ∑' k, P (BadCI k) + P BadPar := by gcongr; exact measure_iUnion_le _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add ((tsum_le_tsum hCI).trans htsum) hPar
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

/-- **`thm:lipschitz-impossibility` (b), coupling form.**  Abstract model of the comparison
of the zero-residual base instance with the `N` single-spike alternatives: on one
probability space carrying the algorithm's randomness and the (identical) observation
noise, `out0` is the answer on the base instance, `outj j` the answer on the alternative
with a spike on leaf `j`, and `Hj j` the event that leaf `j` is discovered on the base
instance.  The structural-boundary property is the coupling `hcoup`: off `Hj j` the two
runs coincide.  If the algorithm is `δ`-correct on the base instance (answer `astar`) and
on every alternative (where `astar` is wrong), then each leaf is discovered with
probability at least `1 - 2δ`, and the expected number of discovered leaves is at least
`N (1 - 2δ)`. -/
theorem spike_discovery_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} {Ans : Type*} (astar : Ans) (δ : ℝ)
    (out0 : Ω → Ans) (outj : Fin N → Ω → Ans) (Hj : Fin N → Set Ω)
    (hHm : ∀ j, MeasurableSet (Hj j))
    (hcoup : ∀ j ω, ω ∉ Hj j → outj j ω = out0 ω)
    (hcorr0 : P {ω | out0 ω ≠ astar} ≤ ENNReal.ofReal δ)
    (hcorrj : ∀ j, P {ω | outj j ω = astar} ≤ ENNReal.ofReal δ) :
    (∀ j, 1 - 2 * ENNReal.ofReal δ ≤ P (Hj j)) ∧
      (N : ℝ≥0∞) * (1 - 2 * ENNReal.ofReal δ) ≤
        ∫⁻ ω, ∑ j, (Hj j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
  have hone : ∀ j, 1 - 2 * ENNReal.ofReal δ ≤ P (Hj j) := by
    intro j
    have hsub : (Hj j)ᶜ ⊆ {ω | out0 ω ≠ astar} ∪ {ω | outj j ω = astar} := by
      intro ω hω
      by_cases h : out0 ω = astar
      · right
        show outj j ω = astar
        rw [hcoup j ω hω, h]
      · left
        exact h
    have h1 : P (Hj j)ᶜ ≤ 2 * ENNReal.ofReal δ :=
      calc P (Hj j)ᶜ ≤ P ({ω | out0 ω ≠ astar} ∪ {ω | outj j ω = astar}) := measure_mono hsub
        _ ≤ P {ω | out0 ω ≠ astar} + P {ω | outj j ω = astar} := measure_union_le _ _
        _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hcorr0 (hcorrj j)
        _ = 2 * ENNReal.ofReal δ := (two_mul _).symm
    rw [prob_compl_eq_one_sub (hHm j)] at h1
    rw [tsub_le_iff_right] at h1 ⊢
    rw [add_comm]
    exact h1
  refine ⟨hone, ?_⟩
  rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hHm j)]
  calc (N : ℝ≥0∞) * (1 - 2 * ENNReal.ofReal δ)
      = ∑ _j : Fin N, (1 - 2 * ENNReal.ofReal δ) := by simp
    _ ≤ ∑ j : Fin N, ∫⁻ ω, (Hj j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [lintegral_indicator (hHm j)]
        simpa using hone j

end Lipschitz

/-! ## `thm:v8-estimability`: estimable contrasts and minimum variance -/

section V8

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

lemma dot_mulVec_tr (X : Matrix m d ℝ) (a : m → ℝ) (x : d → ℝ) :
    a ⬝ᵥ X *ᵥ x = (Xᵀ *ᵥ a) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]

lemma vec_eq_of_dot {u1 u2 : d → ℝ} (h : ∀ w : d → ℝ, w ⬝ᵥ u1 = w ⬝ᵥ u2) : u1 = u2 := by
  funext i
  have := h (Pi.single i 1)
  rwa [single_one_dotProduct, single_one_dotProduct] at this

/-- If `h` is not in the row space of `M` there is a kernel vector of `M` that is not
orthogonal to `h`. -/
lemma exists_ker_of_not_range (M : Matrix m d ℝ) (h : d → ℝ)
    (hh : ¬ ∃ a, Mᵀ *ᵥ a = h) : ∃ u, M *ᵥ u = 0 ∧ h ⬝ᵥ u ≠ 0 := by
  set p : Submodule ℝ (d → ℝ) := LinearMap.range Mᵀ.mulVecLin with hp
  have hx : h ∉ p := by
    rintro ⟨a, ha⟩
    exact hh ⟨a, ha⟩
  obtain ⟨f, hf, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hfu : ∀ x : d → ℝ, f x = x ⬝ᵥ (fun i => f (Pi.single i 1)) := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [e, smul_eq_mul]
  refine ⟨fun i => f (Pi.single i 1), ?_, by rw [← hfu]; exact hf⟩
  have hz : ∀ a, (Mᵀ *ᵥ a) ⬝ᵥ (fun i => f (Pi.single i 1)) = 0 := by
    intro a
    rw [← hfu]
    have hmem : f (Mᵀ *ᵥ a) ∈ p.map f := Submodule.mem_map_of_mem ⟨a, rfl⟩
    rw [hfp] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  funext i
  have := hz (Pi.single i 1)
  rw [← dot_mulVec_tr, single_one_dotProduct] at this
  exact this

/-- The information matrix `V = Xᵀ Ω⁻¹ X`. -/
noncomputable def infoMat (X : Matrix m d ℝ) (Om : Matrix m m ℝ) : Matrix d d ℝ :=
  Xᵀ * Om⁻¹ * X

lemma infoMat_mulVec (X : Matrix m d ℝ) (Om : Matrix m m ℝ) (x : d → ℝ) :
    infoMat X Om *ᵥ x = Xᵀ *ᵥ (Om⁻¹ *ᵥ (X *ᵥ x)) := by
  unfold infoMat
  rw [← mulVec_mulVec, ← mulVec_mulVec]

lemma infoMat_symm (X : Matrix m d ℝ) {Om : Matrix m m ℝ} (hΩ : Om.PosDef) :
    (infoMat X Om)ᵀ = infoMat X Om := by
  unfold infoMat
  rw [transpose_mul, transpose_mul, transpose_transpose, psd_symm hΩ.inv.posSemidef,
    Matrix.mul_assoc]

lemma infoMat_quad (X : Matrix m d ℝ) (Om : Matrix m m ℝ) (u : d → ℝ) :
    u ⬝ᵥ infoMat X Om *ᵥ u = (X *ᵥ u) ⬝ᵥ Om⁻¹ *ᵥ (X *ᵥ u) := by
  rw [infoMat_mulVec, dot_mulVec_tr, transpose_transpose]

/-- **`thm:v8-estimability`, estimability.**  A linear estimator `aᵀY` of `hᵀθ` is unbiased
for every `θ` (`aᵀXθ = hᵀθ`, the noise being centred) iff `Xᵀa = h`; such an `a` exists iff
`h ∈ range(Xᵀ)`, and `range(Xᵀ) = range(V)` for `V = Xᵀ Ω⁻¹ X`, `Ω ≻ 0`. -/
theorem estimable_iff (X : Matrix m d ℝ) {Om : Matrix m m ℝ} (hΩ : Om.PosDef) (h : d → ℝ) :
    (∀ a : m → ℝ, (∀ θ : d → ℝ, a ⬝ᵥ X *ᵥ θ = h ⬝ᵥ θ) ↔ Xᵀ *ᵥ a = h) ∧
      ((∃ a, Xᵀ *ᵥ a = h) ↔ ∃ x, infoMat X Om *ᵥ x = h) := by
  refine ⟨fun a => ⟨fun H => ?_, fun H θ => by rw [dot_mulVec_tr, H]⟩, ⟨?_, ?_⟩⟩
  · funext i
    have := H (Pi.single i 1)
    rwa [dot_mulVec_tr, dotProduct_single_one, dotProduct_single_one] at this
  · rintro ⟨a, ha⟩
    by_contra hne
    obtain ⟨u, hu, hhu⟩ := exists_ker_of_not_range (infoMat X Om) h
      (by rw [infoMat_symm X hΩ]; exact hne)
    have hq : (X *ᵥ u) ⬝ᵥ Om⁻¹ *ᵥ (X *ᵥ u) = 0 := by
      rw [← infoMat_quad, hu, dotProduct_zero]
    have hXu : X *ᵥ u = 0 := by
      by_contra hz
      have h1 : 0 < (X *ᵥ u) ⬝ᵥ Om⁻¹ *ᵥ (X *ᵥ u) := by
        simpa using hΩ.inv.dotProduct_mulVec_pos hz
      linarith
    apply hhu
    rw [← ha, ← dot_mulVec_tr, hXu, dotProduct_zero]
  · rintro ⟨x, hx⟩
    exact ⟨Om⁻¹ *ᵥ (X *ᵥ x), by rw [← infoMat_mulVec]; exact hx⟩

/-- **`thm:v8-estimability`, minimum variance** (`eq:v8-gls`).  Let `Pg` be any generalised
inverse of `V` (`V Pg V = V`; the Moore--Penrose pseudoinverse `V⁺` is one).  For an
estimable `h`, the GLS weight `a₀ = Ω⁻¹ X Pg h` (so `a₀ᵀY = hᵀ Pg Xᵀ Ω⁻¹ Y`) is unbiased,
its variance `a₀ᵀ Ω a₀` equals `hᵀ Pg h`, and every unbiased linear estimator `aᵀY` has
variance `aᵀ Ω a ≥ hᵀ Pg h`. -/
theorem gls_min_variance (X : Matrix m d ℝ) {Om : Matrix m m ℝ} (hΩ : Om.PosDef)
    {Pg : Matrix d d ℝ} (hP : infoMat X Om * Pg * infoMat X Om = infoMat X Om) {h : d → ℝ}
    (hh : ∃ x, infoMat X Om *ᵥ x = h) :
    Xᵀ *ᵥ (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) = h ∧
      (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) ⬝ᵥ Om *ᵥ (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) = h ⬝ᵥ Pg *ᵥ h ∧
      ∀ a : m → ℝ, Xᵀ *ᵥ a = h → h ⬝ᵥ Pg *ᵥ h ≤ a ⬝ᵥ Om *ᵥ a := by
  obtain ⟨x0, hx0⟩ := hh
  have hVP : infoMat X Om *ᵥ (Pg *ᵥ h) = h := by
    have e : infoMat X Om *ᵥ (Pg *ᵥ (infoMat X Om *ᵥ x0)) =
        (infoMat X Om * Pg * infoMat X Om) *ᵥ x0 := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [← hx0, e, hP]
  have hΩu := (Matrix.isUnit_iff_isUnit_det Om).mp hΩ.isUnit
  have hXa0 : Xᵀ *ᵥ (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) = h := by
    rw [← infoMat_mulVec]
    exact hVP
  have hΩa0 : Om *ᵥ (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) = X *ᵥ (Pg *ᵥ h) := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hΩu, one_mulVec]
  have hsymΩ := psd_symm hΩ.posSemidef
  have key : ∀ a : m → ℝ, Xᵀ *ᵥ a = h →
      a ⬝ᵥ Om *ᵥ (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) = h ⬝ᵥ Pg *ᵥ h := by
    intro a ha
    rw [hΩa0, dot_mulVec_tr, ha]
  refine ⟨hXa0, key _ hXa0, fun a ha => ?_⟩
  have hnn := psd_quad_nonneg hΩ.posSemidef (a - Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h)))
  have hexp : ∀ a0 : m → ℝ, (a - a0) ⬝ᵥ Om *ᵥ (a - a0) =
      a ⬝ᵥ Om *ᵥ a - a ⬝ᵥ Om *ᵥ a0 - a0 ⬝ᵥ Om *ᵥ a + a0 ⬝ᵥ Om *ᵥ a0 := by
    intro a0
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  have hsw : (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) ⬝ᵥ Om *ᵥ a =
      a ⬝ᵥ Om *ᵥ (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) := dotProduct_mulVec_symm hsymΩ a _
  rw [hexp, hsw, key a ha, key _ hXa0] at hnn
  linarith

/-- **`thm:v8-estimability`, exact Gaussian error.**  If the noise is `N(0, Ω)` (every
linear functional `aᵀξ` is `N(0, aᵀΩa)`), the centred error of the GLS estimator
`hᵀ Pg Xᵀ Ω⁻¹ Y - hᵀθ` is exactly `N(0, hᵀ Pg h)`. -/
theorem gls_error_gaussian {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs)
    (ξ : Ωs → m → ℝ) (X : Matrix m d ℝ) {Om : Matrix m m ℝ} (hΩ : Om.PosDef)
    {Pg : Matrix d d ℝ} (hP : infoMat X Om * Pg * infoMat X Om = infoMat X Om) {h : d → ℝ}
    (hh : ∃ x, infoMat X Om *ᵥ x = h)
    (hG : ∀ a : m → ℝ, P.map (fun ω => a ⬝ᵥ ξ ω) = gaussianReal 0 (a ⬝ᵥ Om *ᵥ a).toNNReal)
    (θ : d → ℝ) :
    P.map (fun ω => (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) ⬝ᵥ (X *ᵥ θ + ξ ω) - h ⬝ᵥ θ) =
      gaussianReal 0 (h ⬝ᵥ Pg *ᵥ h).toNNReal := by
  obtain ⟨h1, h2, _⟩ := gls_min_variance X hΩ hP hh
  have e : (fun ω => (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) ⬝ᵥ (X *ᵥ θ + ξ ω) - h ⬝ᵥ θ) =
      fun ω => (Om⁻¹ *ᵥ (X *ᵥ (Pg *ᵥ h))) ⬝ᵥ ξ ω := by
    funext ω
    rw [dotProduct_add, dot_mulVec_tr, h1]
    ring
  rw [e, hG, h2]

/-- **`thm:v8-estimability`, non-estimable contrasts: no unbiased estimator.**  If
`h ∉ range(Xᵀ)`, no estimator `T(Y)` whatsoever (linear or not) is unbiased for `hᵀθ` at
every `θ`; the noise law is arbitrary. -/
theorem no_unbiased_estimator {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs)
    (ξ : Ωs → m → ℝ) (X : Matrix m d ℝ) (h : d → ℝ) (hne : ¬ ∃ a, Xᵀ *ᵥ a = h)
    (T : (m → ℝ) → ℝ) : ¬ ∀ θ : d → ℝ, ∫ ω, T (X *ᵥ θ + ξ ω) ∂P = h ⬝ᵥ θ := by
  intro H
  obtain ⟨u, hu, hhu⟩ := exists_ker_of_not_range X h hne
  have h0 := H 0
  have h1 := H u
  rw [hu] at h1
  rw [mulVec_zero, dotProduct_zero] at h0
  exact hhu (h1.symm.trans h0)

/-- **`thm:v8-estimability`, non-estimable contrasts: no finite upper confidence limit.**
If `h ∉ range(Xᵀ)`, no real-valued (hence finite) measurable upper limit `U(Y)` can have
coverage `P_θ(hᵀθ ≤ U) ≥ 1 - α > 0` uniformly over `θ ∈ ℝ^d`. -/
theorem no_finite_ucl {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs)
    [IsFiniteMeasure P] (ξ : Ωs → m → ℝ) (hξ : Measurable ξ) (X : Matrix m d ℝ) (h : d → ℝ)
    (hne : ¬ ∃ a, Xᵀ *ᵥ a = h) (U : (m → ℝ) → ℝ) (hU : Measurable U) {α : ℝ} (hα : α < 1) :
    ¬ ∀ θ : d → ℝ, ENNReal.ofReal (1 - α) ≤ P {ω | h ⬝ᵥ θ ≤ U (X *ᵥ θ + ξ ω)} := by
  intro H
  obtain ⟨u, hu, hhu⟩ := exists_ker_of_not_range X h hne
  set s : ℕ → Set Ωs := fun k => {ω | (k : ℝ) ≤ U (ξ ω)} with hs
  have hcov : ∀ k : ℕ, ENNReal.ofReal (1 - α) ≤ P (s k) := by
    intro k
    have e1 : h ⬝ᵥ (((k : ℝ) / (h ⬝ᵥ u)) • u) = k := by
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hhu]
    have e2 : X *ᵥ (((k : ℝ) / (h ⬝ᵥ u)) • u) = 0 := by
      rw [mulVec_smul, hu, smul_zero]
    have := H (((k : ℝ) / (h ⬝ᵥ u)) • u)
    rw [e1, e2] at this
    simpa only [zero_add] using this
  have hmeas : ∀ k, MeasurableSet (s k) := fun k =>
    measurableSet_le measurable_const (hU.comp hξ)
  have hanti : Antitone s := by
    intro k l hkl ω hω
    have h1 : (k : ℝ) ≤ l := by exact_mod_cast hkl
    exact h1.trans hω
  have hempty : ⋂ k, s k = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, hk⟩ := exists_nat_gt (U (ξ ω))
    exact ⟨k, fun hω => absurd hk (not_lt.mpr hω)⟩
  have htend := tendsto_measure_iInter_atTop (μ := P)
    (fun k => (hmeas k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at htend
  have hle : ENNReal.ofReal (1 - α) ≤ 0 := ge_of_tendsto' htend hcov
  have hpos : 0 < ENNReal.ofReal (1 - α) := ENNReal.ofReal_pos.mpr (by linarith)
  exact absurd hle (not_le.mpr hpos)

end V8

/-! ## `prop:v8-schur`: singular nuisance blocks -/

section Schur

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- The Schur complement `S = A - B G Bᵀ`, `G` a generalised inverse of `C`. -/
def schurS (A : Matrix r r ℝ) (B : Matrix r s ℝ) (G : Matrix s s ℝ) : Matrix r r ℝ :=
  A - B * G * Bᵀ

lemma schurS_mulVec (A : Matrix r r ℝ) (B : Matrix r s ℝ) (G : Matrix s s ℝ) (x : r → ℝ) :
    schurS A B G *ᵥ x = A *ᵥ x - B *ᵥ (G *ᵥ (Bᵀ *ᵥ x)) := by
  unfold schurS
  rw [sub_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

lemma fromBlocks_mulVec_elim (A : Matrix r r ℝ) (B : Matrix r s ℝ) (C : Matrix s s ℝ)
    (x : r → ℝ) (w : s → ℝ) :
    fromBlocks A B Bᵀ C *ᵥ Sum.elim x w =
      Sum.elim (A *ᵥ x + B *ᵥ w) (Bᵀ *ᵥ x + C *ᵥ w) := by
  rw [fromBlocks_mulVec]
  simp

variable {A : Matrix r r ℝ} {B : Matrix r s ℝ} {C G : Matrix s s ℝ}

/-- Consequences of `V = [[A, B], [Bᵀ, C]] ⪰ 0` and `C G C = C`, `Gᵀ = G`:
`B (I - G C) = 0`, `C G Bᵀ = Bᵀ`, and `C ⪰ 0`. -/
lemma schur_facts (hV : (fromBlocks A B Bᵀ C).PosSemidef) (hG : C * G * C = C)
    (hGs : Gᵀ = G) :
    Aᵀ = A ∧ Cᵀ = C ∧ (∀ w, B *ᵥ w = B *ᵥ (G *ᵥ (C *ᵥ w))) ∧
      (∀ x, C *ᵥ (G *ᵥ (Bᵀ *ᵥ x)) = Bᵀ *ᵥ x) ∧ ∀ y, 0 ≤ y ⬝ᵥ C *ᵥ y := by
  have hsym := psd_symm hV
  rw [fromBlocks_transpose, fromBlocks_inj] at hsym
  obtain ⟨hA, -, -, hC⟩ := hsym
  have hker : ∀ z, C *ᵥ z = 0 → B *ᵥ z = 0 := by
    intro z hz
    have h1 : Sum.elim (0 : r → ℝ) z ⬝ᵥ fromBlocks A B Bᵀ C *ᵥ Sum.elim (0 : r → ℝ) z = 0 := by
      rw [fromBlocks_mulVec_elim]
      simp [dotProduct, Fintype.sum_sum_type, hz]
    have h2 := (psd_quad_zero_iff hV _).mp h1
    rw [fromBlocks_mulVec_elim] at h2
    funext i
    have := congrFun h2 (Sum.inl i)
    simpa using this
  have hB : ∀ w, B *ᵥ w = B *ᵥ (G *ᵥ (C *ᵥ w)) := by
    intro w
    have h1 : C *ᵥ (w - G *ᵥ (C *ᵥ w)) = 0 := by
      have e : C *ᵥ (G *ᵥ (C *ᵥ w)) = (C * G * C) *ᵥ w := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [mulVec_sub, e, hG, sub_self]
    have h2 := hker _ h1
    rw [mulVec_sub, sub_eq_zero] at h2
    exact h2
  have hBt : ∀ x, C *ᵥ (G *ᵥ (Bᵀ *ᵥ x)) = Bᵀ *ᵥ x := by
    intro x
    apply vec_eq_of_dot
    intro w
    rw [dot_mulVec_tr, hC, dot_mulVec_tr, hGs, dot_mulVec_tr, transpose_transpose, ← hB,
      dot_mulVec_tr, transpose_transpose]
  refine ⟨hA, hC, hB, hBt, fun y => ?_⟩
  have h1 := psd_quad_nonneg hV (Sum.elim (0 : r → ℝ) y)
  rw [fromBlocks_mulVec_elim] at h1
  simpa [dotProduct, Fintype.sum_sum_type] using h1

lemma schurS_symm (hV : (fromBlocks A B Bᵀ C).PosSemidef) (hG : C * G * C = C)
    (hGs : Gᵀ = G) : (schurS A B G)ᵀ = schurS A B G := by
  obtain ⟨hA, -, -, -, -⟩ := schur_facts hV hG hGs
  unfold schurS
  rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hA, hGs,
    Matrix.mul_assoc]

lemma schur_of_solution (hV : (fromBlocks A B Bᵀ C).PosSemidef) (hG : C * G * C = C)
    (hGs : Gᵀ = G) {g : r → ℝ} {u : r ⊕ s → ℝ}
    (hu : fromBlocks A B Bᵀ C *ᵥ u = Sum.elim g 0) :
    schurS A B G *ᵥ (u ∘ Sum.inl) = g := by
  obtain ⟨-, -, hB, -, -⟩ := schur_facts hV hG hGs
  rw [fromBlocks_mulVec] at hu
  have h1 : A *ᵥ (u ∘ Sum.inl) + B *ᵥ (u ∘ Sum.inr) = g := by
    funext i
    have := congrFun hu (Sum.inl i)
    simpa using this
  have h2 : Bᵀ *ᵥ (u ∘ Sum.inl) + C *ᵥ (u ∘ Sum.inr) = 0 := by
    funext i
    have := congrFun hu (Sum.inr i)
    simpa using this
  have h3 : Bᵀ *ᵥ (u ∘ Sum.inl) = -(C *ᵥ (u ∘ Sum.inr)) := eq_neg_of_add_eq_zero_left h2
  rw [schurS_mulVec, h3, mulVec_neg, mulVec_neg, ← hB, sub_neg_eq_add]
  exact h1

/-- **`prop:v8-schur`, estimability.**  For `V = [[A, B], [Bᵀ, C]] ⪰ 0` and
`S = A - B C⁺ Bᵀ` (stated for any symmetric generalised inverse `G` of `C`, `C G C = C`;
the Moore--Penrose pseudoinverse is one), the target `h = (g, 0)` is estimable
(`h ∈ range V`) iff `g ∈ range S`. -/
theorem schur_estimable_iff (hV : (fromBlocks A B Bᵀ C).PosSemidef) (hG : C * G * C = C)
    (hGs : Gᵀ = G) (g : r → ℝ) :
    (∃ u : r ⊕ s → ℝ, fromBlocks A B Bᵀ C *ᵥ u = Sum.elim g 0) ↔
      ∃ x, schurS A B G *ᵥ x = g := by
  obtain ⟨-, -, -, hBt, -⟩ := schur_facts hV hG hGs
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u ∘ Sum.inl, schur_of_solution hV hG hGs hu⟩
  · rintro ⟨x, hx⟩
    refine ⟨Sum.elim x (-(G *ᵥ (Bᵀ *ᵥ x))), ?_⟩
    rw [fromBlocks_mulVec_elim, mulVec_neg, mulVec_neg, hBt x, add_neg_cancel,
      ← sub_eq_add_neg, ← schurS_mulVec, hx]

/-- **`prop:v8-schur`, variance.**  When `(g, 0)` is estimable,
`hᵀ V⁺ h = gᵀ S⁺ g` (for any generalised inverses `Pg` of `V` and `Sg` of `S`). -/
theorem schur_variance (hV : (fromBlocks A B Bᵀ C).PosSemidef) (hG : C * G * C = C)
    (hGs : Gᵀ = G) {Pg : Matrix (r ⊕ s) (r ⊕ s) ℝ} {Sg : Matrix r r ℝ}
    (hP : fromBlocks A B Bᵀ C * Pg * fromBlocks A B Bᵀ C = fromBlocks A B Bᵀ C)
    (hSg : schurS A B G * Sg * schurS A B G = schurS A B G) {g : r → ℝ}
    (hest : ∃ u : r ⊕ s → ℝ, fromBlocks A B Bᵀ C *ᵥ u = Sum.elim g 0) :
    (Sum.elim g 0 : r ⊕ s → ℝ) ⬝ᵥ Pg *ᵥ Sum.elim g 0 = g ⬝ᵥ Sg *ᵥ g := by
  obtain ⟨u, hu⟩ := hest
  have hx := schur_of_solution hV hG hGs hu
  have hsymV := psd_symm hV
  have hsymS := schurS_symm hV hG hGs
  have e1 : (Sum.elim g 0 : r ⊕ s → ℝ) ⬝ᵥ Pg *ᵥ Sum.elim g 0 = u ⬝ᵥ Sum.elim g 0 := by
    calc (Sum.elim g 0 : r ⊕ s → ℝ) ⬝ᵥ Pg *ᵥ Sum.elim g 0
        = ((fromBlocks A B Bᵀ C)ᵀ *ᵥ u) ⬝ᵥ Pg *ᵥ (fromBlocks A B Bᵀ C *ᵥ u) := by
          rw [hsymV, hu]
      _ = u ⬝ᵥ fromBlocks A B Bᵀ C *ᵥ (Pg *ᵥ (fromBlocks A B Bᵀ C *ᵥ u)) :=
          (dot_mulVec_tr _ u _).symm
      _ = u ⬝ᵥ (fromBlocks A B Bᵀ C * Pg * fromBlocks A B Bᵀ C) *ᵥ u := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ Sum.elim g 0 := by rw [hP, hu]
  have e2 : u ⬝ᵥ (Sum.elim g 0 : r ⊕ s → ℝ) = (u ∘ Sum.inl) ⬝ᵥ g := by
    simp [dotProduct, Fintype.sum_sum_type]
  have e3 : g ⬝ᵥ Sg *ᵥ g = (u ∘ Sum.inl) ⬝ᵥ g := by
    calc g ⬝ᵥ Sg *ᵥ g
        = ((schurS A B G)ᵀ *ᵥ (u ∘ Sum.inl)) ⬝ᵥ Sg *ᵥ (schurS A B G *ᵥ (u ∘ Sum.inl)) := by
          rw [hsymS, hx]
      _ = (u ∘ Sum.inl) ⬝ᵥ schurS A B G *ᵥ (Sg *ᵥ (schurS A B G *ᵥ (u ∘ Sum.inl))) :=
          (dot_mulVec_tr _ (u ∘ Sum.inl) _).symm
      _ = (u ∘ Sum.inl) ⬝ᵥ (schurS A B G * Sg * schurS A B G) *ᵥ (u ∘ Sum.inl) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (u ∘ Sum.inl) ⬝ᵥ g := by rw [hSg, hx]
  rw [e1, e2, e3]

/-- **`prop:v8-schur`, discarding nuisance coupling understates the variance.**  If `S`
and `A` are positive definite then `S⁻¹ ⪰ A⁻¹`. -/
theorem schur_inv_order (hV : (fromBlocks A B Bᵀ C).PosSemidef) (hG : C * G * C = C)
    (hGs : Gᵀ = G) (hS : (schurS A B G).PosDef) (hA : A.PosDef) (x : r → ℝ) :
    x ⬝ᵥ A⁻¹ *ᵥ x ≤ x ⬝ᵥ (schurS A B G)⁻¹ *ᵥ x := by
  obtain ⟨-, -, -, hBt, hCpsd⟩ := schur_facts hV hG hGs
  have hsymS := schurS_symm hV hG hGs
  have hSle : ∀ y, y ⬝ᵥ schurS A B G *ᵥ y ≤ y ⬝ᵥ A *ᵥ y := by
    intro y
    rw [schurS_mulVec, dotProduct_sub]
    have h1 : y ⬝ᵥ B *ᵥ (G *ᵥ (Bᵀ *ᵥ y)) = (Bᵀ *ᵥ y) ⬝ᵥ G *ᵥ (Bᵀ *ᵥ y) :=
      dot_mulVec_tr B y _
    have h2 : (Bᵀ *ᵥ y) ⬝ᵥ G *ᵥ (Bᵀ *ᵥ y) =
        (G *ᵥ (Bᵀ *ᵥ y)) ⬝ᵥ C *ᵥ (G *ᵥ (Bᵀ *ᵥ y)) := by
      rw [hBt y]
      exact dotProduct_comm _ _
    have h3 := hCpsd (G *ᵥ (Bᵀ *ᵥ y))
    linarith
  have hAu := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hSu := (Matrix.isUnit_iff_isUnit_det (schurS A B G)).mp hS.isUnit
  have hAy : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hAu, one_mulVec]
  have hSw : schurS A B G *ᵥ ((schurS A B G)⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hSu, one_mulVec]
  have hcs := cauchy_schwarz_matrix hsymS (fun v => psd_quad_nonneg hS.posSemidef v)
    (A⁻¹ *ᵥ x) ((schurS A B G)⁻¹ *ᵥ x)
  rw [hSw] at hcs
  have h1 := hSle (A⁻¹ *ᵥ x)
  rw [hAy] at h1
  have h2 := psd_quad_nonneg hS.posSemidef (A⁻¹ *ᵥ x)
  have h3 := psd_quad_nonneg hS.posSemidef ((schurS A B G)⁻¹ *ᵥ x)
  rw [hSw] at h3
  rw [dotProduct_comm x (A⁻¹ *ᵥ x), dotProduct_comm x ((schurS A B G)⁻¹ *ᵥ x)]
  by_contra hlt
  rw [not_le] at hlt
  have h4 : 0 < (A⁻¹ *ᵥ x) ⬝ᵥ x := lt_of_le_of_lt h3 hlt
  nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_pos h4 (sub_pos.mpr hlt)]

end Schur

/-! ## `thm:projected-score-nuisance` -/

section Projected

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- `A_t = ∑_{k<t} u_k u_kᵀ`. -/
def projA (u : ℕ → r → ℝ) (t : ℕ) : Matrix r r ℝ :=
  ∑ k ∈ Finset.range t, vecMulVec (u k) (u k)

/-- `C_t = ∑_{k<t} v_k u_kᵀ`. -/
def projC (v : ℕ → s → ℝ) (u : ℕ → r → ℝ) (t : ℕ) : Matrix s r ℝ :=
  ∑ k ∈ Finset.range t, vecMulVec (v k) (u k)

/-- `b_{D,t} = ∑_{k<t} u_k Y_k / σ`. -/
noncomputable def projB (σ : ℝ) (Y : ℕ → ℝ) (u : ℕ → r → ℝ) (t : ℕ) : r → ℝ :=
  ∑ k ∈ Finset.range t, (Y k / σ) • u k

/-- `β_{proj,t} = √(log det(I_r + A_t/ρ) + 2 log(1/δ))`. -/
noncomputable def betaProj (ρ δ : ℝ) (A : Matrix r r ℝ) : ℝ :=
  Real.sqrt (Real.log (1 + ρ⁻¹ • A).det + 2 * Real.log (1 / δ))

lemma projA_mulVec (u : ℕ → r → ℝ) (t : ℕ) (x : r → ℝ) :
    projA u t *ᵥ x = ∑ k ∈ Finset.range t, (u k ⬝ᵥ x) • u k := by
  unfold projA
  rw [sum_mulVec]
  exact Finset.sum_congr rfl fun k _ => vecMulVec_self_mulVec (u k) x

lemma projC_mulVec (v : ℕ → s → ℝ) (u : ℕ → r → ℝ) (t : ℕ) (x : r → ℝ) :
    projC v u t *ᵥ x = ∑ k ∈ Finset.range t, (u k ⬝ᵥ x) • v k := by
  unfold projC
  rw [sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext i
  show ∑ j, vecMulVec (v k) (u k) i j * x j = (∑ j, u k j * x j) * v k i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_apply]
  ring

lemma projC_tr_mulVec (v : ℕ → s → ℝ) (u : ℕ → r → ℝ) (t : ℕ) (ν : s → ℝ) :
    (projC v u t)ᵀ *ᵥ ν = ∑ k ∈ Finset.range t, (v k ⬝ᵥ ν) • u k := by
  unfold projC
  rw [transpose_sum, sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext i
  show ∑ j, (vecMulVec (v k) (u k))ᵀ i j * ν j = (∑ j, v k j * ν j) * u k i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_apply, vecMulVec_apply]
  ring

/-- With `Y_k = σ (u_kᵀα + v_kᵀν) + η_k` (that is `Y_k = φ_kᵀθ + η_k`, `θ = Uα + Nν`), the
projected score residual is `b_{D,t} - A_t α - C_tᵀ ν = ∑_k (η_k/σ) u_k`. -/
lemma proj_score_eq {σ : ℝ} (hσ : σ ≠ 0) (Y η : ℕ → ℝ) (u : ℕ → r → ℝ) (v : ℕ → s → ℝ)
    (α : r → ℝ) (ν : s → ℝ) (hY : ∀ k, Y k = σ * (u k ⬝ᵥ α + v k ⬝ᵥ ν) + η k) (t : ℕ) :
    projB σ Y u t - projA u t *ᵥ α - (projC v u t)ᵀ *ᵥ ν =
      ∑ k ∈ Finset.range t, (η k / σ) • u k := by
  rw [projA_mulVec, projC_tr_mulVec]
  unfold projB
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_smul, ← sub_smul, hY k]
  congr 1
  field_simp
  ring

lemma condSubG_div {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {m : MeasurableSpace Ω} {X : Ω → ℝ} {σ : ℝ} (h : CondSubG μ m X σ) (hσ : 0 < σ) :
    CondSubG μ m (fun ω => X ω / σ) 1 := by
  intro c A hA
  have h1 := h (c / σ) A hA
  have e1 : ∀ ω, c * (X ω / σ) = c / σ * X ω := fun ω => by ring
  have hσ' : σ ≠ 0 := hσ.ne'
  have e2 : c ^ 2 * (1 : ℝ) ^ 2 / 2 = (c / σ) ^ 2 * σ ^ 2 / 2 := by
    field_simp
  show ∫⁻ ω in A, ENNReal.ofReal (Real.exp (c * (X ω / σ))) ∂μ ≤
    ENNReal.ofReal (Real.exp (c ^ 2 * (1 : ℝ) ^ 2 / 2)) * μ A
  simp only [e1, e2]
  exact h1

/-- **`thm:projected-score-nuisance` (a), anytime projected-score coverage.**  Under
conditionally `σ`-sub-Gaussian noise and predictable projected features `u_k`
(nuisance features `v_k` arbitrary), with probability at least `1 - δ`, for all `t`,
`‖b_{D,t} - A_t α^* - C_tᵀ ν^*‖_{W_t⁻¹} ≤ β_{proj,t}`, `W_t = ρ I_r + A_t`.  The radius
involves only the `r × r` matrix `A_t`. -/
theorem projected_score_coverage {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {σ ρ δ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (hδ : 0 < δ) {η Y : ℕ → Ω → ℝ} {u : ℕ → Ω → r → ℝ} {v : ℕ → Ω → s → ℝ}
    (αs : r → ℝ) (νs : s → ℝ)
    (hY : ∀ k ω, Y k ω = σ * (u k ω ⬝ᵥ αs + v k ω ⬝ᵥ νs) + η k ω)
    (hu : ∀ k, Measurable[ℱ k] (u k)) (hη : ∀ k, Measurable[ℱ (k + 1)] (η k))
    (hsub : ∀ k, CondSubG μ (ℱ k) (η k) σ) :
    μ {ω | ∃ t, betaProj ρ δ (projA (fun k => u k ω) t) <
        Real.sqrt (qinv (ρ • (1 : Matrix r r ℝ) + projA (fun k => u k ω) t)
          (projB σ (fun k => Y k ω) (fun k => u k ω) t - projA (fun k => u k ω) t *ᵥ αs -
            (projC (fun k => v k ω) (fun k => u k ω) t)ᵀ *ᵥ νs))} ≤ ENNReal.ofReal δ := by
  have hV0 : Coercive (ρ • (1 : Matrix r r ℝ)) ρ := coercive_smul_one
  have hbound := self_normalized_bound ℱ (σ := 1) one_pos hρ hδ hV0 (0 : r → ℝ)
    (η := fun k ω => η k ω / σ) (φ := u) hu (fun k => (hη k).div_const σ)
    (fun k => condSubG_div (hsub k) hσ)
  refine (measure_mono ?_).trans hbound
  rintro ω ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hS : snSum (0 : r → ℝ) (fun k ω => η k ω / σ) u t ω =
      projB σ (fun k => Y k ω) (fun k => u k ω) t - projA (fun k => u k ω) t *ᵥ αs -
        (projC (fun k => v k ω) (fun k => u k ω) t)ᵀ *ᵥ νs := by
    rw [proj_score_eq hσ.ne' (fun k => Y k ω) (fun k => η k ω) (fun k => u k ω)
      (fun k => v k ω) αs νs (fun k => hY k ω) t]
    simp [snSum]
  have hD : snDesign (ρ • (1 : Matrix r r ℝ)) u t ω =
      ρ • (1 : Matrix r r ℝ) + projA (fun k => u k ω) t := rfl
  have hq0 : qinv (ρ • (1 : Matrix r r ℝ)) 0 = 0 := by simp [qinv]
  have hdet : (ρ • (1 : Matrix r r ℝ) + projA (fun k => u k ω) t).det /
      (ρ • (1 : Matrix r r ℝ)).det = (1 + ρ⁻¹ • projA (fun k => u k ω) t).det := by
    have e : ρ • (1 : Matrix r r ℝ) + projA (fun k => u k ω) t =
        ρ • (1 + ρ⁻¹ • projA (fun k => u k ω) t) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rw [e, det_smul, det_smul, det_one, mul_one,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hρ.ne')]
  show (1 : ℝ) ^ 2 * (2 * Real.log (1 / δ) +
      Real.log ((snDesign (ρ • (1 : Matrix r r ℝ)) u t ω).det / (ρ • (1 : Matrix r r ℝ)).det)) ≤
    qinv (snDesign (ρ • (1 : Matrix r r ℝ)) u t ω)
      (snSum (0 : r → ℝ) (fun k ω => η k ω / σ) u t ω) - qinv (ρ • (1 : Matrix r r ℝ)) 0
  rw [hS, hD, hq0, sub_zero, one_pow, one_mul, hdet]
  unfold betaProj at ht
  by_contra hcon
  rw [not_le] at hcon
  exact absurd ht (not_lt.mpr (Real.sqrt_le_sqrt (by linarith)))

lemma abs_le_sqrt_mul_sqrt {z P Q : ℝ} (hP : 0 ≤ P) (h : z ^ 2 ≤ P * Q) :
    |z| ≤ Real.sqrt P * Real.sqrt Q := by
  rw [← Real.sqrt_mul hP]
  exact Real.abs_le_sqrt h

/-- **`thm:projected-score-nuisance` (a), exact support** (`eq:projected-support`).
For `A ⪰ 0` symmetric, `ker A ⊆ ker C`, `b ∈ range A` (all true for the sufficient
statistics, see `projA_facts`), `W = ρI + A`, and a decision contrast `γ = A q` with
`q ∈ range A` (i.e. `q = A⁺γ`), the supremum of `γᵀa` over the projected confidence set
`P_t(B) = {(a, n) : ‖n‖₂ ≤ B, ‖b - A a - Cᵀ n‖_{W⁻¹} ≤ β}` is attained and equals
`qᵀb + β √(qᵀ W q) + B ‖C q‖₂`. -/
theorem projected_support_exact {A : Matrix r r ℝ} {C : Matrix s r ℝ} {ρ β Bn : ℝ}
    (hρ : 0 < ρ) (hβ : 0 ≤ β) (hBn : 0 ≤ Bn) (hAsym : Aᵀ = A)
    (hApsd : ∀ x, 0 ≤ x ⬝ᵥ A *ᵥ x) (hker : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0)
    (b : r → ℝ) (hb : ∃ a0, A *ᵥ a0 = b) (q : r → ℝ) (hq : ∃ w, A *ᵥ w = q) :
    IsGreatest {val : ℝ | ∃ (a : r → ℝ) (n : s → ℝ), n ⬝ᵥ n ≤ Bn ^ 2 ∧
        Real.sqrt (qinv (ρ • (1 : Matrix r r ℝ) + A) (b - A *ᵥ a - Cᵀ *ᵥ n)) ≤ β ∧
        val = (A *ᵥ q) ⬝ᵥ a}
      (q ⬝ᵥ b + β * Real.sqrt (q ⬝ᵥ (ρ • (1 : Matrix r r ℝ) + A) *ᵥ q) +
        Bn * Real.sqrt ((C *ᵥ q) ⬝ᵥ (C *ᵥ q))) := by
  have hW : Coercive (ρ • (1 : Matrix r r ℝ) + A) ρ :=
    ⟨by rw [transpose_add, transpose_smul, transpose_one, hAsym], fun x => by
      rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [hApsd x]⟩
  have hWA : ∀ x, (ρ • (1 : Matrix r r ℝ) + A) *ᵥ x = ρ • x + A *ᵥ x := fun x => by
    rw [add_mulVec, smul_mulVec, one_mulVec]
  set W := ρ • (1 : Matrix r r ℝ) + A with hWdef
  have hWinv : ∀ x, W⁻¹ *ᵥ (W *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (hW.isUnit_det hρ), one_mulVec]
  have hqW : qinv W (W *ᵥ q) = q ⬝ᵥ W *ᵥ q := by
    unfold qinv
    rw [hWinv, dotProduct_comm]
  have hqWnn : 0 ≤ q ⬝ᵥ W *ᵥ q := by
    rw [← hqW]
    exact hW.qinv_nonneg hρ _
  have hcqnn := dotProduct_self_nonneg' (C *ᵥ q)
  have hid : ∀ (a : r → ℝ) (n : s → ℝ), (A *ᵥ q) ⬝ᵥ a =
      q ⬝ᵥ b - (C *ᵥ q) ⬝ᵥ n - q ⬝ᵥ (b - A *ᵥ a - Cᵀ *ᵥ n) := by
    intro a n
    have e1 : (A *ᵥ q) ⬝ᵥ a = q ⬝ᵥ A *ᵥ a := by rw [dot_mulVec_tr, hAsym]
    have e2 : q ⬝ᵥ Cᵀ *ᵥ n = (C *ᵥ q) ⬝ᵥ n := by rw [dot_mulVec_tr, transpose_transpose]
    rw [e1, dotProduct_sub, dotProduct_sub, e2]
    ring
  constructor
  · obtain ⟨a0, ha0⟩ := hb
    obtain ⟨w, hw⟩ := hq
    have hN2 : Real.sqrt ((C *ᵥ q) ⬝ᵥ (C *ᵥ q)) ^ 2 = (C *ᵥ q) ⬝ᵥ (C *ᵥ q) :=
      Real.sq_sqrt hcqnn
    have hD2 : Real.sqrt (q ⬝ᵥ W *ᵥ q) ^ 2 = q ⬝ᵥ W *ᵥ q := Real.sq_sqrt hqWnn
    set N := Real.sqrt ((C *ᵥ q) ⬝ᵥ (C *ᵥ q)) with hN
    set D := Real.sqrt (q ⬝ᵥ W *ᵥ q) with hD
    have hscal : ∀ (c M : ℝ), ∃ κ : ℝ, κ ^ 2 * M ^ 2 ≤ c ^ 2 ∧ κ * M ^ 2 = c * M := by
      intro c M
      by_cases h0 : M = 0
      · exact ⟨0, by rw [zero_pow two_ne_zero, zero_mul]; positivity, by rw [h0]; ring⟩
      · refine ⟨c / M, ?_, ?_⟩
        · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
        · rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ h0]
    obtain ⟨κn, hκn1, hκn2⟩ := hscal Bn N
    obtain ⟨κe, hκe1, hκe2⟩ := hscal β D
    have hCt : ∀ n : s → ℝ, ∃ c, A *ᵥ c = Cᵀ *ᵥ n := by
      intro n
      by_contra hne
      obtain ⟨x, hx, hxn⟩ := exists_ker_of_not_range A (Cᵀ *ᵥ n) (by rw [hAsym]; exact hne)
      apply hxn
      rw [dotProduct_comm, dot_mulVec_tr, transpose_transpose, hker x hx, zero_dotProduct]
    obtain ⟨cn, hcn⟩ := hCt (-(κn • (C *ᵥ q)))
    have hWq : W *ᵥ q = A *ᵥ (ρ • w + q) := by
      rw [hWA, mulVec_add, mulVec_smul, hw]
    have he : b - A *ᵥ (a0 - cn + κe • (ρ • w + q)) - Cᵀ *ᵥ (-(κn • (C *ᵥ q))) =
        -(κe • (W *ᵥ q)) := by
      rw [mulVec_add, mulVec_sub, mulVec_smul, ← hWq, ha0, hcn]
      abel
    refine ⟨a0 - cn + κe • (ρ • w + q), -(κn • (C *ᵥ q)), ?_, ?_, ?_⟩
    · rw [neg_dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hN2]
      have e : κn * (κn * N ^ 2) = κn ^ 2 * N ^ 2 := by ring
      rw [e]
      exact hκn1
    · rw [he]
      have hqe : qinv W (-(κe • (W *ᵥ q))) = κe ^ 2 * D ^ 2 := by
        unfold qinv
        rw [mulVec_neg, mulVec_smul, hWinv, neg_dotProduct_neg, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm, ← hD2]
        ring
      rw [hqe]
      calc Real.sqrt (κe ^ 2 * D ^ 2) ≤ Real.sqrt (β ^ 2) := Real.sqrt_le_sqrt hκe1
        _ = β := Real.sqrt_sq hβ
    · rw [hid _ (-(κn • (C *ᵥ q))), he]
      have e4 : (C *ᵥ q) ⬝ᵥ (-(κn • (C *ᵥ q))) = -(Bn * N) := by
        rw [dotProduct_neg, dotProduct_smul, smul_eq_mul, ← hN2, hκn2]
      have e5 : q ⬝ᵥ (-(κe • (W *ᵥ q))) = -(β * D) := by
        rw [dotProduct_neg, dotProduct_smul, smul_eq_mul, ← hD2, hκe2]
      rw [e4, e5]
      ring
  · rintro val ⟨a, n, hn, he, rfl⟩
    have h2 : |(C *ᵥ q) ⬝ᵥ n| ≤ Real.sqrt ((C *ᵥ q) ⬝ᵥ (C *ᵥ q)) * Bn := by
      have hcs := cauchy_schwarz_matrix (M := (1 : Matrix s s ℝ)) (by simp)
        (fun z => by simpa using dotProduct_self_nonneg' z) (C *ᵥ q) n
      simp only [one_mulVec] at hcs
      have h3 := abs_le_sqrt_mul_sqrt hcqnn hcs
      have h4 : Real.sqrt (n ⬝ᵥ n) ≤ Bn :=
        calc Real.sqrt (n ⬝ᵥ n) ≤ Real.sqrt (Bn ^ 2) := Real.sqrt_le_sqrt hn
          _ = Bn := Real.sqrt_sq hBn
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))
    have h5 : |q ⬝ᵥ (b - A *ᵥ a - Cᵀ *ᵥ n)| ≤ Real.sqrt (q ⬝ᵥ W *ᵥ q) * β := by
      have hcs := hW.cauchy_schwarz_inv hρ (W *ᵥ q) (b - A *ᵥ a - Cᵀ *ᵥ n)
      have e3 : (W *ᵥ q) ⬝ᵥ W⁻¹ *ᵥ (b - A *ᵥ a - Cᵀ *ᵥ n) =
          q ⬝ᵥ (b - A *ᵥ a - Cᵀ *ᵥ n) := by
        have h6 := dot_mulVec_tr W q (W⁻¹ *ᵥ (b - A *ᵥ a - Cᵀ *ᵥ n))
        rw [hW.symm, hW.mul_inv_mulVec hρ] at h6
        exact h6.symm
      rw [e3, hqW] at hcs
      have h3 := abs_le_sqrt_mul_sqrt hqWnn hcs
      exact h3.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
    rw [hid a n]
    have h7 := neg_abs_le ((C *ᵥ q) ⬝ᵥ n)
    have h8 := neg_abs_le (q ⬝ᵥ (b - A *ᵥ a - Cᵀ *ᵥ n))
    linarith

/-- **`thm:projected-score-nuisance` (a), unbounded support off the range.**  If
`γ ∉ range(A)` and the projected confidence set is nonempty, `γᵀa` is unbounded above on
it: `U_t^{proj}(Uγ) = +∞`. -/
theorem projected_support_unbounded {A : Matrix r r ℝ} {C : Matrix s r ℝ} {ρ β Bn : ℝ}
    (hAsym : Aᵀ = A) (b γ : r → ℝ) (hγ : ¬ ∃ q, A *ᵥ q = γ)
    (hne : ∃ (a : r → ℝ) (n : s → ℝ), n ⬝ᵥ n ≤ Bn ^ 2 ∧
      Real.sqrt (qinv (ρ • (1 : Matrix r r ℝ) + A) (b - A *ᵥ a - Cᵀ *ᵥ n)) ≤ β) (M : ℝ) :
    ∃ (a : r → ℝ) (n : s → ℝ), n ⬝ᵥ n ≤ Bn ^ 2 ∧
      Real.sqrt (qinv (ρ • (1 : Matrix r r ℝ) + A) (b - A *ᵥ a - Cᵀ *ᵥ n)) ≤ β ∧
      M < γ ⬝ᵥ a := by
  obtain ⟨a, n, hn, he⟩ := hne
  obtain ⟨x, hx, hxγ⟩ := exists_ker_of_not_range A γ (by rw [hAsym]; exact hγ)
  refine ⟨a + ((M + 1 - γ ⬝ᵥ a) / (γ ⬝ᵥ x)) • x, n, hn, ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul, hx, smul_zero, add_zero]
    exact he
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hxγ]
    linarith

/-- The sufficient statistics satisfy the hypotheses of `projected_support_exact`:
`A_t` is symmetric positive semidefinite, `ker A_t ⊆ ker C_t`, and `b_{D,t} ∈ range A_t`. -/
theorem projA_facts (u : ℕ → r → ℝ) (t : ℕ) :
    (projA u t)ᵀ = projA u t ∧ (∀ x, 0 ≤ x ⬝ᵥ projA u t *ᵥ x) ∧
      (∀ (v : ℕ → s → ℝ) x, projA u t *ᵥ x = 0 → projC v u t *ᵥ x = 0) ∧
      ∀ (σ : ℝ) (Y : ℕ → ℝ), ∃ a0, projA u t *ᵥ a0 = projB σ Y u t := by
  have hsym : (projA u t)ᵀ = projA u t := by
    unfold projA
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun k _ => transpose_vecMulVec _ _
  have hquad : ∀ x, x ⬝ᵥ projA u t *ᵥ x = ∑ k ∈ Finset.range t, (u k ⬝ᵥ x) * (u k ⬝ᵥ x) := by
    intro x
    rw [projA_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x (u k)]
  have hzero : ∀ x, projA u t *ᵥ x = 0 → ∀ k ∈ Finset.range t, u k ⬝ᵥ x = 0 := by
    intro x hx k hk
    have h0 : ∑ k ∈ Finset.range t, (u k ⬝ᵥ x) * (u k ⬝ᵥ x) = 0 := by
      rw [← hquad, hx, dotProduct_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (u k ⬝ᵥ x)).mp h0 k hk
    exact mul_self_eq_zero.mp this
  refine ⟨hsym, fun x => ?_, fun v x hx => ?_, fun σ Y => ?_⟩
  · rw [hquad]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  · rw [projC_mulVec]
    exact Finset.sum_eq_zero fun k hk => by rw [hzero x hx k hk, zero_smul]
  · by_contra hne
    obtain ⟨x, hx, hxb⟩ := exists_ker_of_not_range (projA u t) (projB σ Y u t)
      (by rw [hsym]; exact hne)
    apply hxb
    unfold projB
    rw [sum_dotProduct]
    exact Finset.sum_eq_zero fun k hk => by
      rw [smul_dotProduct, hzero x hx k hk, smul_zero]

/-- **`thm:projected-score-nuisance` (b), irreducible nuisance floor.**  If every arm has
nuisance feature `v_k = K u_k` (shared coupling; the manuscript's example is the scalar
case `u_k = 1`, `v_k = κ`), then `C_t q = K (A_t q) = K γ` for every `q` with `A_t q = γ`:
the nuisance term `B ‖C_t A_t⁺ γ‖₂ = B ‖K γ‖₂` of `eq:projected-support` does not decay
with `t`. -/
theorem nuisance_floor (u : ℕ → r → ℝ) (v : ℕ → s → ℝ) (K : Matrix s r ℝ)
    (hv : ∀ k, v k = K *ᵥ u k) (t : ℕ) (q γ : r → ℝ) (hq : projA u t *ᵥ q = γ) :
    projC v u t *ᵥ q = K *ᵥ γ := by
  rw [← hq, projC_mulVec, projA_mulVec, mulVec_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hv k, mulVec_smul]

/-- **`thm:projected-score-nuisance` (b), `δ/2 + δ/2` hybrid envelope.**  Intersecting the
projected-score set and the full-`d` ellipsoid, each valid at level `δ/2`, is valid at
level `δ` simultaneously for all `t`. -/
theorem schur_hybrid_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {δ : ℝ}
    (hδ : 0 ≤ δ) (Eproj Eay : Set Ω) (h1 : P Eproj ≤ ENNReal.ofReal (δ / 2))
    (h2 : P Eay ≤ ENNReal.ofReal (δ / 2)) : P (Eproj ∪ Eay) ≤ ENNReal.ofReal δ :=
  calc P (Eproj ∪ Eay) ≤ P Eproj + P Eay := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

/-- **`thm:projected-score-nuisance` (b), Schur-complement identity.**  In block
coordinates `V = [[A, B], [Bᵀ, D]]` (for `V_t`: `A = A_t + λI`, `B = C_tᵀ`,
`D = G_t + λI`), the decision-block quadratic form of `V⁻¹` is that of the inverse Schur
complement `I_dec = A - B D⁻¹ Bᵀ`: `(g, 0)ᵀ V⁻¹ (g, 0) = gᵀ I_dec⁻¹ g`. -/
theorem schur_block_inverse {A : Matrix r r ℝ} {B : Matrix r s ℝ} {D : Matrix s s ℝ}
    (hV : (fromBlocks A B Bᵀ D).PosDef) (hD : D.PosDef)
    (hS : IsUnit (schurS A B D⁻¹).det) (g : r → ℝ) :
    (Sum.elim g 0 : r ⊕ s → ℝ) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim g 0 =
      g ⬝ᵥ (schurS A B D⁻¹)⁻¹ *ᵥ g := by
  have hDu := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hVu := (Matrix.isUnit_iff_isUnit_det (fromBlocks A B Bᵀ D)).mp hV.isUnit
  refine schur_variance (G := D⁻¹) hV.posSemidef ?_ ?_ ?_ ?_ ?_
  · rw [Matrix.mul_nonsing_inv _ hDu, one_mul]
  · rw [Matrix.transpose_nonsing_inv, psd_symm hD.posSemidef]
  · rw [Matrix.mul_nonsing_inv _ hVu, one_mul]
  · rw [Matrix.mul_nonsing_inv _ hS, one_mul]
  · exact ⟨(fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim g 0, by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hVu, one_mulVec]⟩

end Projected

/-! ## `thm:observable-completeness-v12` (a)(iii): finite termination -/

section Termination

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Core of the termination argument: a run cannot make infinitely many consecutive
measurements that all pass the information-floor test.  The determinant potential grows by
at least `κ log(1 + ε²/(4β_k²))` per measurement, which for `β_k² = O(log k)` is of order
`N / log N` after `N` measurements, while `log det` is at most of order `log N`. -/
theorem info_floor_no_infinite_measurement [Nonempty n] {W : ℕ → Matrix n n ℝ} {lam : ℝ}
    (hW0 : Coercive (W 0) lam) (hlam : 0 < lam) (ψ : ℕ → n → ℝ)
    (hstep : ∀ k, W (k + 1) = W k + vecMulVec (ψ k) (ψ k)) {L : ℝ}
    (hL : ∀ k, ψ k ⬝ᵥ ψ k ≤ L ^ 2) {κ ε Cβ : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hCβ : 0 < Cβ)
    (β : ℕ → ℝ) (hβ0 : ∀ k, 0 < β k) (T0 : ℕ)
    (hβ : ∀ k : ℕ, β k ^ 2 ≤ Cβ * Real.log ((T0 : ℝ) + k + 2))
    (htest : ∀ k, κ * Real.log (1 + ε ^ 2 / (4 * β k ^ 2)) ≤
      Real.log (1 + qinv (W k) (ψ k))) : False := by
  have hWc : ∀ k, Coercive (W k) lam := by
    intro k
    induction k with
    | zero => exact hW0
    | succ k ih =>
      rw [hstep]
      exact ih.rank_one _
  have hdpos : ∀ k, 0 < (W k).det := fun k => (hWc k).det_pos hlam
  have hqnn : ∀ k, 0 ≤ qinv (W k) (ψ k) := fun k => (hWc k).qinv_nonneg hlam _
  have hdet : ∀ N : ℕ, Real.log (W N).det =
      Real.log (W 0).det + ∑ k ∈ Finset.range N, Real.log (1 + qinv (W k) (ψ k)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, hstep, (hWc N).det_rank_one hlam,
        Real.log_mul (hdpos N).ne' (by linarith [hqnn N]), ih]
      ring
  have htrv : ∀ k, (vecMulVec (ψ k) (ψ k)).trace = ψ k ⬝ᵥ ψ k := by
    intro k
    simp [Matrix.trace, vecMulVec_apply, dotProduct]
  have htr : ∀ N : ℕ, (W N).trace ≤ (W 0).trace + N * L ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [hstep, trace_add, htrv]
      push_cast
      linarith [hL N]
  have hpsd : ∀ N (x : n → ℝ), 0 ≤ x ⬝ᵥ W N *ᵥ x := fun N x =>
    (mul_nonneg hlam.le (dotProduct_self_nonneg' x)).trans ((hWc N).coer x)
  have htr0 : ∀ N, 0 ≤ (W N).trace := by
    intro N
    have hH : (W N).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact (hWc N).symm
    exact (PosSemidef.of_dotProduct_mulVec_nonneg hH
      (fun x => by simpa using hpsd N x)).trace_nonneg
  have hd1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
    have h : 1 ≤ Fintype.card n := Fintype.card_pos
    exact_mod_cast h
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = (W 0).trace + L ^ 2 + 1 := ⟨_, rfl⟩
  have hc1' : 1 ≤ c1 := by
    rw [hc1]
    nlinarith [sq_nonneg L, htr0 0]
  have hupper : ∀ N : ℕ, 1 ≤ N →
      Real.log (W N).det ≤ (Fintype.card n : ℝ) * Real.log (c1 * N) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 := det_le_trace_div_pow (hWc N).symm (hpsd N)
    have h2 : (W N).trace / (Fintype.card n : ℝ) ≤ c1 * N := by
      have h3 := htr N
      have h4 : (W N).trace / (Fintype.card n : ℝ) ≤ (W N).trace := div_le_self (htr0 N) hd1
      have h5 : (W 0).trace + N * L ^ 2 ≤ c1 * N := by
        rw [hc1]
        nlinarith [sq_nonneg L, mul_nonneg (htr0 0) (sub_nonneg.mpr hN1)]
      linarith
    have h6 : (W N).det ≤ (c1 * N) ^ Fintype.card n :=
      h1.trans (pow_le_pow_left₀ (div_nonneg (htr0 N) (by linarith)) h2 _)
    calc Real.log (W N).det ≤ Real.log ((c1 * N) ^ Fintype.card n) :=
          Real.log_le_log (hdpos N) h6
      _ = (Fintype.card n : ℝ) * Real.log (c1 * N) := Real.log_pow _ _
  have hΛ : ∀ N : ℕ, 0 < Real.log ((T0 : ℝ) + N + 2) := by
    intro N
    have h1 : (0 : ℝ) ≤ T0 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    exact Real.log_pos (by linarith)
  have hlower : ∀ N : ℕ,
      (N : ℝ) * (κ * (ε ^ 2 / (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2))) ≤
        ∑ k ∈ Finset.range N, Real.log (1 + qinv (W k) (ψ k)) := by
    intro N
    have hterm : ∀ k ∈ Finset.range N,
        κ * (ε ^ 2 / (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2)) ≤
          Real.log (1 + qinv (W k) (ψ k)) := by
      intro k hk
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hk).le
      have hT0 : (0 : ℝ) ≤ T0 := Nat.cast_nonneg _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le) (htest k)
      have hlogle : Real.log ((T0 : ℝ) + k + 2) ≤ Real.log ((T0 : ℝ) + N + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hb2 : β k ^ 2 ≤ Cβ * Real.log ((T0 : ℝ) + N + 2) :=
        (hβ k).trans (mul_le_mul_of_nonneg_left hlogle hCβ.le)
      have hb0 : 0 < β k ^ 2 := pow_pos (hβ0 k) 2
      have hε2 : 0 < ε ^ 2 := pow_pos hε 2
      have hx0 : 0 < ε ^ 2 / (4 * β k ^ 2) := div_pos hε2 (by linarith)
      have hlog1 : ε ^ 2 / (4 * β k ^ 2) / (1 + ε ^ 2 / (4 * β k ^ 2)) ≤
          Real.log (1 + ε ^ 2 / (4 * β k ^ 2)) := by
        have h1 := Real.log_le_sub_one_of_pos (x := 1 / (1 + ε ^ 2 / (4 * β k ^ 2)))
          (by positivity)
        rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h1
        have h2 : ε ^ 2 / (4 * β k ^ 2) / (1 + ε ^ 2 / (4 * β k ^ 2)) =
            1 - 1 / (1 + ε ^ 2 / (4 * β k ^ 2)) := by
          have h3 : 1 + ε ^ 2 / (4 * β k ^ 2) ≠ 0 := by positivity
          field_simp
          ring
        linarith
      have heq : ε ^ 2 / (4 * β k ^ 2) / (1 + ε ^ 2 / (4 * β k ^ 2)) =
          ε ^ 2 / (4 * β k ^ 2 + ε ^ 2) := by
        have h4 : (4 * β k ^ 2) ≠ 0 := by linarith
        have h5 : 4 * β k ^ 2 * (ε ^ 2 / (4 * β k ^ 2)) = ε ^ 2 := by
          rw [mul_comm]
          exact div_mul_cancel₀ _ h4
        rw [div_div, mul_add, mul_one, h5]
      have hmono : ε ^ 2 / (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2) ≤
          ε ^ 2 / (4 * β k ^ 2 + ε ^ 2) :=
        div_le_div_of_nonneg_left hε2.le (by linarith) (by linarith)
      linarith
    calc (N : ℝ) * (κ * (ε ^ 2 / (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2)))
        = ∑ _k ∈ Finset.range N,
            κ * (ε ^ 2 / (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2)) := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hcomb : ∀ N : ℕ, 1 ≤ N → (N : ℝ) * (κ * ε ^ 2) ≤
      ((Fintype.card n : ℝ) * Real.log (c1 * N) - Real.log (W 0).det) *
        (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2) := by
    intro N hN
    have h1 := hlower N
    have h2 := hdet N
    have h3 := hupper N hN
    have hDn : 0 < 4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2 := by
      nlinarith [mul_pos hCβ (hΛ N), sq_nonneg ε]
    have h4 : (N : ℝ) * (κ * (ε ^ 2 / (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2))) =
        (N : ℝ) * (κ * ε ^ 2) / (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2) := by ring
    rw [h4, div_le_iff₀ hDn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hDn.le)
  have hlogc1 : 0 ≤ Real.log c1 := Real.log_nonneg hc1'
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℝ,
      a1 = (Fintype.card n : ℝ) * Real.log c1 + |Real.log (W 0).det| := ⟨_, rfl⟩
  have ha1nn : 0 ≤ a1 := by
    rw [ha1]
    exact add_nonneg (mul_nonneg (by linarith) hlogc1) (abs_nonneg _)
  obtain ⟨a2, ha2⟩ : ∃ a2 : ℝ, a2 = Real.log ((T0 : ℝ) + 3) := ⟨_, rfl⟩
  have hT0 : (0 : ℝ) ≤ T0 := Nat.cast_nonneg _
  have ha2nn : 0 ≤ a2 := by
    rw [ha2]
    exact Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = ((Fintype.card n : ℝ) + a1) * (4 * Cβ * (a2 + 1) + ε ^ 2) := ⟨_, rfl⟩
  have hG1 : 0 < (Fintype.card n : ℝ) + a1 := by linarith
  have hG2 : 0 < 4 * Cβ * (a2 + 1) + ε ^ 2 := by
    nlinarith [mul_pos hCβ (by linarith : (0 : ℝ) < a2 + 1), sq_nonneg ε]
  have hKpos : 0 < K := by
    rw [hK]
    exact mul_pos hG1 hG2
  have hmain : ∀ N : ℕ, 3 ≤ N → (N : ℝ) * (κ * ε ^ 2) ≤ K * Real.log N ^ 2 := by
    intro N hN
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hlogN : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le hNpos]
      have := Real.exp_one_lt_d9
      linarith
    have h1 := hcomb N (by omega)
    have e1 : Real.log (c1 * N) = Real.log c1 + Real.log N :=
      Real.log_mul (by linarith) hNpos.ne'
    have e2 : Real.log ((T0 : ℝ) + N + 2) ≤ a2 + Real.log N := by
      have h5 : (T0 : ℝ) + N + 2 ≤ ((T0 : ℝ) + 3) * N := by
        nlinarith [mul_nonneg hT0 (sub_nonneg.mpr hN3)]
      calc Real.log ((T0 : ℝ) + N + 2) ≤ Real.log (((T0 : ℝ) + 3) * N) :=
            Real.log_le_log (by linarith) h5
        _ = a2 + Real.log N := by
            rw [ha2]
            exact Real.log_mul (by linarith) hNpos.ne'
    have hf1 : (Fintype.card n : ℝ) * Real.log (c1 * N) - Real.log (W 0).det ≤
        ((Fintype.card n : ℝ) + a1) * Real.log N := by
      rw [e1]
      have habs := neg_abs_le (Real.log (W 0).det)
      nlinarith [mul_nonneg ha1nn (sub_nonneg.mpr hlogN)]
    have hf2 : 4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2 ≤
        (4 * Cβ * (a2 + 1) + ε ^ 2) * Real.log N := by
      nlinarith [mul_nonneg (mul_nonneg hCβ.le ha2nn) (sub_nonneg.mpr hlogN),
        mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hlogN),
        mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ 4 * Cβ)]
    have hF2 : 0 ≤ 4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2 := by
      nlinarith [mul_pos hCβ (hΛ N), sq_nonneg ε]
    calc (N : ℝ) * (κ * ε ^ 2)
        ≤ ((Fintype.card n : ℝ) * Real.log (c1 * N) - Real.log (W 0).det) *
            (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2) := h1
      _ ≤ (((Fintype.card n : ℝ) + a1) * Real.log N) *
            (4 * Cβ * Real.log ((T0 : ℝ) + N + 2) + ε ^ 2) :=
          mul_le_mul_of_nonneg_right hf1 hF2
      _ ≤ (((Fintype.card n : ℝ) + a1) * Real.log N) *
            ((4 * Cβ * (a2 + 1) + ε ^ 2) * Real.log N) :=
          mul_le_mul_of_nonneg_left hf2 (mul_nonneg hG1.le (by linarith))
      _ = K * Real.log N ^ 2 := by
          rw [hK]
          ring
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop)
  have hc : (0 : ℝ) < κ * ε ^ 2 / K := div_pos (mul_pos hκ (pow_pos hε 2)) hKpos
  have hev := ht.eventually (gt_mem_nhds hc)
  obtain ⟨N, hN1, hN2⟩ := (hev.and (Filter.eventually_ge_atTop 3)).exists
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have h1 := hmain N hN2
  simp only [Function.comp_apply, one_mul, add_zero] at hN1
  rw [div_lt_iff₀ hNpos] at hN1
  have h2 := mul_lt_mul_of_pos_left hN1 hKpos
  have hK0 : K ≠ 0 := hKpos.ne'
  have e : K * (κ * ε ^ 2 / K * N) = κ * ε ^ 2 * N := by
    field_simp
  linarith

/-- **`thm:observable-completeness-v12` (a)(iii), finite termination.**  Consider an
infinite sequence of uncertified checkpoints of the information-floor wrapper: each
checkpoint either expands a frontier node (leaving the stored precision matrix unchanged)
or executes a measurement that passed the test `J_t(x) ≥ τ_t`,
`τ_t = (ϑ/c_max) log(1 + ε²/(4β_t²))`.  If there are only finitely many expansions (the
graph is finite), features are bounded, costs lie in `[c_min, ∞)` with `c_min > 0`, and
`β_t² ≤ C_β log(t + 2)` (`β_t = O(√log t)`), such a sequence cannot exist: every trajectory
stops after finitely many checkpoints. -/
theorem info_floor_terminates [Nonempty n] {V : ℕ → Matrix n n ℝ} {lam : ℝ}
    (hV0 : Coercive (V 0) lam) (hlam : 0 < lam) (φ : ℕ → n → ℝ) (meas : ℕ → Prop)
    (hmeas : ∀ t, meas t → V (t + 1) = V t + vecMulVec (φ t) (φ t))
    (hfin : ∃ T0, ∀ t, T0 ≤ t → meas t)
    (hexp : ∀ t, ¬ meas t → V (t + 1) = V t) {L : ℝ} (hL : ∀ t, φ t ⬝ᵥ φ t ≤ L ^ 2)
    {cmin cmax ϑ ε Cβ : ℝ} (hcmin : 0 < cmin) (hcmax : 0 < cmax) (hϑ : 0 < ϑ) (hε : 0 < ε)
    (hCβ : 0 < Cβ) (β : ℕ → ℝ) (hβ0 : ∀ t, 0 < β t)
    (hβ : ∀ t : ℕ, β t ^ 2 ≤ Cβ * Real.log ((t : ℝ) + 2))
    (cost : ℕ → ℝ) (hcost : ∀ t, cmin ≤ cost t)
    (htest : ∀ t, meas t → ϑ / cmax * Real.log (1 + ε ^ 2 / (4 * β t ^ 2)) ≤
      (1 / cost t) * Real.log (1 + qinv (V t) (φ t))) : False := by
  classical
  obtain ⟨T0, hT0⟩ := hfin
  have hVc : ∀ t, Coercive (V t) lam := by
    intro t
    induction t with
    | zero => exact hV0
    | succ t ih =>
      by_cases hm : meas t
      · rw [hmeas t hm]
        exact ih.rank_one _
      · rw [hexp t hm]
        exact ih
  refine info_floor_no_infinite_measurement (W := fun k => V (T0 + k)) (hVc T0) hlam
    (fun k => φ (T0 + k)) (fun k => hmeas (T0 + k) (hT0 _ (Nat.le_add_right _ _)))
    (fun k => hL _) (mul_pos hcmin (div_pos hϑ hcmax)) hε hCβ (fun k => β (T0 + k))
    (fun k => hβ0 _) T0 (fun k => ?_) (fun k => ?_)
  · have h := hβ (T0 + k)
    push_cast at h
    exact h
  · have hm : meas (T0 + k) := hT0 _ (Nat.le_add_right _ _)
    have h1 := htest (T0 + k) hm
    have hc0 : 0 < cost (T0 + k) := hcmin.trans_le (hcost _)
    have hℓ : 0 ≤ Real.log (1 + ε ^ 2 / (4 * β (T0 + k) ^ 2)) :=
      Real.log_nonneg (by
        have : 0 ≤ ε ^ 2 / (4 * β (T0 + k) ^ 2) := by positivity
        linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    have e : cost (T0 + k) * (1 / cost (T0 + k) *
        Real.log (1 + qinv (V (T0 + k)) (φ (T0 + k)))) =
        Real.log (1 + qinv (V (T0 + k)) (φ (T0 + k))) := by
      rw [← mul_assoc, mul_one_div_cancel hc0.ne', one_mul]
    rw [e] at h2
    have h3 : cmin * (ϑ / cmax) * Real.log (1 + ε ^ 2 / (4 * β (T0 + k) ^ 2)) ≤
        cost (T0 + k) * (ϑ / cmax * Real.log (1 + ε ^ 2 / (4 * β (T0 + k) ^ 2))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcost _)
        (mul_nonneg (div_pos hϑ hcmax).le hℓ)
    exact h3.trans h2

end Termination

end JointRootCert.NewST
