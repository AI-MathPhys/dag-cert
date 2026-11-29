/-
# New manuscript results, block V13e: structural intersection posterior risk and factor
# integration

Section "Decision-Directed Discovery in Growing Implicit Search DAGs", subsections
`app:structural-intersection-risk`, `app:factor-risk`, `app:structural-intersection`.

* `v13-e-intersection` (Structural intersection certificate):
  `Portfolio.wrong_imp_mem_H`, `Portfolio.Hc_subset_Hmix`,
  `structural_intersection_certificate`, `structural_mixture_bound`,
  `structural_intersection_measure`.
* `v13-e-stopping` (Adaptive selected returns): `posterior_risk_family`,
  `adaptive_selected_returns`.
* `v13-e-compression` (Verified implication and event compression): `certified_implies`,
  `remove_implied_row`, `cell_subset_of_certified`, `remove_dominated_cell`,
  `cell_empty_of_certified`, `certified_of_ray`.
* `v13-e-boxes` (Certified box approximation): `certified_box_approximation`,
  `certified_box_width` (with `strip_le`, `cube_compl_le`).
* `v13-e-separation` (Intersection beats every fixed-mixture scalar tail):
  `v13e_separation` (with `sep_wrong_eq_H`, `sep_H_measure`, `sep_mixture_tail`,
  `Phibar_one_gt`).
* `prop:factor-conditional` (Common-factor structural risk): `factor_conditional`,
  `factor_conditional_single`, `rowProb_of_pos`, `rowProb_of_zero`, `factorX_law`.
* `prop:factor-coupling` (Verified one-sided Gaussian transfer): `coupling_transfer`,
  `coupling_error`, `factor_coupling`, `coupling_row_law`, `factor_coupling_gaussian`.
* `thm:factor-frontier` (Exact conditional union and certified factor integration):
  `frun_spec`, `frun_accept_iff`, `frun_state_subset`, `transition_count_le`,
  `fdp_eq_measure`, `frontier_exact`, `Ucond_eq_frontier`, `XN_law`, `factor_box_bracket`,
  `factor_box_width`, `factor_box_width_attainable`.
* `prop:structural-intersection-risk` (Verified multi-policy structural intersection
  posterior-risk bound): `exchange_intersection_bound`, `witness_intersection_bound`,
  `safe_numerical_direction`.

Not formalised: arithmetic-operation and bit-cost counts (`O(M k N^k)`, `O(𝓛 + m)`), and
the propagation of validated numerical enclosures of scalar Gaussian integrals (only the
exact-mass brackets and their analytic widths are proved).
-/
import JointRootCert.ChiSquare

namespace JointRootCert.NewV13e

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-! ### Gaussian helpers -/

section GaussHelpers

/-- The standard Gaussian product measure `N(0, I)` on `ι → ℝ`. -/
noncomputable abbrev stdPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The standard normal upper tail `\overline\Phi(x) = P(N(0,1) > x)`. -/
noncomputable def Phibar (x : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ioi x)

lemma Phibar_nonneg (x : ℝ) : 0 ≤ Phibar x := measureReal_nonneg

lemma Phibar_le_one (x : ℝ) : Phibar x ≤ 1 := measureReal_le_one

lemma ofReal_Phibar (x : ℝ) : ENNReal.ofReal (Phibar x) = gaussianReal 0 1 (Set.Ioi x) :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma Phibar_anti : Antitone Phibar := fun _ _ h =>
  measureReal_mono (Set.Ioi_subset_Ioi h) (measure_ne_top _ _)

/-- The law of a linear form of a standard Gaussian vector: `w·Z ~ N(0, ‖w‖₂²)`. -/
theorem map_dot_stdPi {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (stdPi ι).map (fun z => ∑ i, w i * z i) = gaussianReal 0 (∑ i, w i ^ 2).toNNReal := by
  classical
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (WithLp.toLp 2 w)
  have hfun : (fun z : ι → ℝ => ∑ i, w i * z i) = L ∘ (WithLp.toLp 2) := by
    funext z
    simp [L, PiLp.inner_apply, mul_comm]
  rw [hfun, ← Measure.map_map L.continuous.measurable (WithLp.measurable_toLp 2 _),
    map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  congr 2
  simp [L, EuclideanSpace.real_norm_sq_eq]

/-- Density bound: a nondegenerate Gaussian gives an interval of length `b - a` mass at most
`(b - a) / √(2π v)`. -/
theorem gaussianReal_Icc_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (_hab : a ≤ b) :
    gaussianReal m v (Set.Icc a b) ≤ ENNReal.ofReal ((b - a) / √(2 * Real.pi * v)) := by
  rw [gaussianReal_apply _ hv]
  have hle : ∀ x, gaussianPDF m v x ≤ ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹) := by
    intro x
    unfold gaussianPDF gaussianPDFReal
    apply ENNReal.ofReal_le_ofReal
    have h1 : Real.exp (-(x - m) ^ 2 / (2 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (x - m) ^ 2 / (2 * (v : ℝ)) := by positivity
      have h2 : -(x - m) ^ 2 / (2 * (v : ℝ)) = -((x - m) ^ 2 / (2 * (v : ℝ))) := by ring
      rw [h2]; linarith
    have h0 : 0 ≤ (√(2 * Real.pi * v))⁻¹ := by positivity
    calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * v))
        ≤ (√(2 * Real.pi * v))⁻¹ * 1 := by gcongr
      _ = _ := mul_one _
  calc ∫⁻ x in Set.Icc a b, gaussianPDF m v x
      ≤ ∫⁻ _x in Set.Icc a b, ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹) :=
        lintegral_mono fun x => hle x
    _ = ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹) * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ = ENNReal.ofReal ((b - a) / √(2 * Real.pi * v)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_mul_inv, mul_comm]

/-- Chernoff tail of a standard Gaussian coordinate. -/
theorem gaussian_abs_tail {R : ℝ} (hR : 0 ≤ R) :
    gaussianReal 0 1 {x : ℝ | R < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hs : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    hasSubgaussianMGF_of_gaussian hlaw
  have h1 := hs.measure_ge_le hR
  have h2 := hs.neg.measure_ge_le hR
  simp only [NNReal.coe_one, mul_one, id, Pi.neg_apply] at h1 h2
  have hsub : {x : ℝ | R < |x|} ⊆ {x | R ≤ x} ∪ {x | R ≤ -x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases lt_abs.mp hx with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hr : ∀ s : Set ℝ, gaussianReal 0 1 s = ENNReal.ofReal ((gaussianReal 0 1).real s) :=
    fun s => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  calc gaussianReal 0 1 {x : ℝ | R < |x|}
      ≤ gaussianReal 0 1 {x | R ≤ x} + gaussianReal 0 1 {x | R ≤ -x} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-R ^ 2 / 2)) + ENNReal.ofReal (Real.exp (-R ^ 2 / 2)) := by
        rw [hr {x | R ≤ x}, hr {x | R ≤ -x}]
        exact add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- Standardisation of a nondegenerate Gaussian upper tail. -/
theorem gaussianReal_Ioi (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    gaussianReal m v (Set.Ioi t) = ENNReal.ofReal (Phibar ((t - m) / √(v : ℝ))) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  have hmap : (gaussianReal 0 1).map (fun x => m + √(v : ℝ) * x) = gaussianReal m v := by
    have hcomp : (fun x : ℝ => m + √(v : ℝ) * x) =
        (fun x => m + x) ∘ (fun x => √(v : ℝ) * x) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add m) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hvpos.le]
  rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Ioi, ofReal_Phibar]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi]
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> nlinarith

lemma Phibar_zero : Phibar 0 = 1 / 2 := by
  have hneg : gaussianReal 0 1 (Set.Iio 0) = gaussianReal 0 1 (Set.Ioi 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x; simp
  have htot : gaussianReal 0 1 (Set.Iio 0) + gaussianReal 0 1 (Set.Ici 0) = 1 := by
    rw [← Set.compl_Iio, measure_add_measure_compl measurableSet_Iio, measure_univ]
  have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    have := gaussianReal_Icc_le 0 (v := 1) one_ne_zero (le_refl (0 : ℝ))
    simpa using this
  have hIci : gaussianReal 0 1 (Set.Ici 0) = gaussianReal 0 1 (Set.Ioi 0) := by
    refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
    rw [← Set.insert_Ioi, Set.insert_eq]
    calc gaussianReal 0 1 ({0} ∪ Set.Ioi 0)
        ≤ gaussianReal 0 1 ({0} : Set ℝ) + gaussianReal 0 1 (Set.Ioi 0) := measure_union_le _ _
      _ = gaussianReal 0 1 (Set.Ioi 0) := by rw [h0, zero_add]
  rw [hneg, hIci] at htot
  have h2 := congrArg ENNReal.toReal htot
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  unfold Phibar Measure.real
  simp only [ENNReal.toReal_one] at h2
  linarith

/-- The numerical fact `\overline\Phi(1) > 1/10` used in `v13-e-separation`. -/
lemma Phibar_one_gt : 1 / 10 < Phibar 1 := by
  have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have h1 : Phibar 0 ≤ (gaussianReal 0 1).real (Set.Ioc 0 1) + Phibar 1 := by
    unfold Phibar
    rw [hun]
    exact measureReal_union_le _ _
  have h2 : (gaussianReal 0 1).real (Set.Ioc 0 1) ≤ (1 - 0) / √(2 * Real.pi * (1 : ℝ≥0)) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (measure_mono Set.Ioc_subset_Icc_self).trans
      (gaussianReal_Icc_le 0 one_ne_zero zero_le_one)
  have h3 : (5 : ℝ) / 2 < √(2 * Real.pi * (1 : ℝ≥0)) := by
    rw [Real.lt_sqrt (by norm_num)]
    have := Real.pi_gt_d2
    simp only [NNReal.coe_one, mul_one]
    nlinarith
  have h4 : (1 - 0) / √(2 * Real.pi * (1 : ℝ≥0)) < 2 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  rw [Phibar_zero] at h1
  linarith

end GaussHelpers

/-! ### `v13-e-intersection`: structural intersection certificate -/

section Intersection

/-- A finite structural policy description at one history: the retained terminal set `S`
of the chosen root action, a finite cover `cell c` (`c < K`) of the excluded terminals, for
each cell `M c` matching policies `y c j` into retained terminals with constant contrast
vectors `Δ c j` and residual allowances `ρ c j`, and a screened region `screen` omitted
from the cover. -/
structure Portfolio (X ι : Type*) where
  S : Finset X
  hS : S.Nonempty
  K : ℕ
  M : Fin K → ℕ
  cell : Fin K → Set X
  y : (c : Fin K) → Fin (M c) → X → X
  Δ : (c : Fin K) → Fin (M c) → ι → ℝ
  ρ : (c : Fin K) → Fin (M c) → ℝ
  screen : Set X

variable {X ι : Type*} [Fintype ι]

/-- The value `F(x) = φ(x)ᵀθ + b(x)`. -/
def Fval (φ : X → ι → ℝ) (θ : ι → ℝ) (b : X → ℝ) (x : X) : ℝ := φ x ⬝ᵥ θ + b x

namespace Portfolio

variable (Pf : Portfolio X ι)

/-- The affine policy gap `A_{cj}(θ) = Δ_{cj}ᵀθ + ρ_{cj}` of `eq:structural-risk-3`. -/
def A (c : Fin Pf.K) (j : Fin (Pf.M c)) (θ : ι → ℝ) : ℝ := Pf.Δ c j ⬝ᵥ θ + Pf.ρ c j

/-- The cell failure set `H_c`. -/
def Hc (ε : ℝ) (c : Fin Pf.K) : Set (ι → ℝ) := {θ | ∀ j, ε < Pf.A c j θ}

/-- The failure set `H = ⋃_c H_c`. -/
def H (ε : ℝ) : Set (ι → ℝ) := ⋃ c, Pf.Hc ε c

/-- The fixed-mixture half-space `{θ : ∑_j p_j A_{cj}(θ) > ε}`. -/
def Hmix (ε : ℝ) (c : Fin Pf.K) (p : Fin (Pf.M c) → ℝ) : Set (ι → ℝ) :=
  {θ | ε < ∑ j, p j * Pf.A c j θ}

/-- "Action `a` has regret greater than `ε`": some terminal beats the retained maximum by
more than `ε`. -/
def Wrong (ε : ℝ) (F : X → ℝ) : Prop := ∃ x, ε < F x - Pf.S.sup' Pf.hS F

/-- The verified structural contract (`eq:structural-risk-1`): the cells and the screened
region cover the excluded terminals, and each policy maps the excluded part of its cell to
retained terminals at constant feature contrast. -/
structure Structural (φ : X → ι → ℝ) : Prop where
  cover : ∀ x, x ∉ Pf.S → x ∈ Pf.screen ∨ ∃ c, x ∈ Pf.cell c
  mem : ∀ c j x, x ∈ Pf.cell c → x ∉ Pf.S → Pf.y c j x ∈ Pf.S
  contrast : ∀ c j x, x ∈ Pf.cell c → x ∉ Pf.S → φ x - φ (Pf.y c j x) = Pf.Δ c j

/-- What holds on the event `G_t` (`eq:structural-risk-2`): the residual differences of
matched pairs are at most the allowances, and the screened region is safe. -/
structure ResidualOK (ε : ℝ) (φ : X → ι → ℝ) (θ : ι → ℝ) (b : X → ℝ) : Prop where
  resid : ∀ c j x, x ∈ Pf.cell c → x ∉ Pf.S → b x - b (Pf.y c j x) ≤ Pf.ρ c j
  screen_safe : ∀ x ∈ Pf.screen, x ∉ Pf.S →
    Fval φ θ b x - Pf.S.sup' Pf.hS (Fval φ θ b) ≤ ε

omit [Fintype ι] in
/-- For a finite terminal set, `Wrong` is literally "regret `max_x F - max_{S} F > ε`". -/
theorem wrong_iff_regret [Fintype X] [Nonempty X] (ε : ℝ) (F : X → ℝ) :
    Pf.Wrong ε F ↔ ε < Finset.univ.sup' Finset.univ_nonempty F - Pf.S.sup' Pf.hS F := by
  constructor
  · rintro ⟨x, hx⟩
    have := Finset.le_sup' F (Finset.mem_univ x)
    linarith
  · intro h
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
    exact ⟨x, by rw [← hx]; exact h⟩

variable {Pf} {ε : ℝ} {φ : X → ι → ℝ} {θ : ι → ℝ} {b : X → ℝ}

/-- `eq:structural-risk-6` and the deterministic core of `v13-e-intersection`: in one
environment satisfying the contracts, a wrong action forces `θ ∈ H`. -/
theorem wrong_imp_mem_H (hε : 0 ≤ ε) (hst : Pf.Structural φ) (hres : Pf.ResidualOK ε φ θ b)
    (hw : Pf.Wrong ε (Fval φ θ b)) : θ ∈ Pf.H ε := by
  obtain ⟨x, hx⟩ := hw
  have hxS : x ∉ Pf.S := by
    intro hmem
    have := Finset.le_sup' (Fval φ θ b) hmem
    linarith
  rcases hst.cover x hxS with hsc | ⟨c, hc⟩
  · exact absurd (hres.screen_safe x hsc hxS) (not_le.mpr hx)
  · refine Set.mem_iUnion.mpr ⟨c, fun j => ?_⟩
    have hy := Finset.le_sup' (Fval φ θ b) (hst.mem c j x hc hxS)
    have hr := hres.resid c j x hc hxS
    have hΔ : Pf.Δ c j ⬝ᵥ θ = φ x ⬝ᵥ θ - φ (Pf.y c j x) ⬝ᵥ θ := by
      rw [← hst.contrast c j x hc hxS, sub_dotProduct]
    unfold A
    unfold Fval at hx hy
    rw [hΔ]
    linarith

/-- Every fixed convex combination of the policy gaps of a cell exceeds `ε` on `H_c`
(the set containment behind `eq:structural-risk-5`). -/
theorem Hc_subset_Hmix (c : Fin Pf.K) {p : Fin (Pf.M c) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) : Pf.Hc ε c ⊆ Pf.Hmix ε c p := by
  intro θ hθ
  show ε < ∑ j, p j * Pf.A c j θ
  have hex : ∃ j, 0 < p j := by
    by_contra hcon
    push Not at hcon
    have : ∑ j, p j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hcon j) (hp j)
    linarith
  obtain ⟨j0, hj0⟩ := hex
  have h1 : ∑ j, p j * ε < ∑ j, p j * Pf.A c j θ := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (hθ j).le (hp j)
    · exact ⟨j0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hθ j0) hj0⟩
  rwa [← Finset.sum_mul, hp1, one_mul] at h1

lemma measurableSet_Hmix (c : Fin Pf.K) (p : Fin (Pf.M c) → ℝ) :
    MeasurableSet (Pf.Hmix ε c p) := by
  unfold Hmix A dotProduct
  exact measurableSet_lt measurable_const (by fun_prop)

lemma measurableSet_Hc (c : Fin Pf.K) : MeasurableSet (Pf.Hc ε c) := by
  have : Pf.Hc ε c = ⋂ j, {θ | ε < Pf.A c j θ} := by ext; simp [Hc]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  unfold A dotProduct
  exact measurableSet_lt measurable_const (by fun_prop)

lemma measurableSet_H : MeasurableSet (Pf.H ε) := MeasurableSet.iUnion fun c => measurableSet_Hc c

end Portfolio

/-- Conditional probability of an event given a sub-σ-algebra, as a real random variable. -/
noncomputable abbrev condProb {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (m : MeasurableSpace Ω) (s : Set Ω) : Ω → ℝ :=
  μ[s.indicator (fun _ => (1 : ℝ)) | m]

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

lemma condProb_mono [IsFiniteMeasure μ] {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    condProb μ m s ≤ᵐ[μ] condProb μ m t := by
  refine condExp_mono ((integrable_const 1).indicator hs) ((integrable_const 1).indicator ht)
    (Filter.Eventually.of_forall fun ω => ?_)
  exact Set.indicator_le_indicator_of_subset hst (fun _ => zero_le_one) ω

lemma condProb_le_one [IsFiniteMeasure μ] (hm : m ≤ m0) {s : Set Ω}
    (hs : MeasurableSet s) : condProb μ m s ≤ᵐ[μ] fun _ => 1 := by
  have h := condExp_mono (m := m) ((integrable_const (1 : ℝ)).indicator hs)
    (integrable_const (1 : ℝ)) (μ := μ)
    (Filter.Eventually.of_forall fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
  rw [condExp_const hm] at h
  exact h

lemma condProb_union_le [IsFiniteMeasure μ] {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    condProb μ m (s ∪ t) ≤ᵐ[μ] condProb μ m s + condProb μ m t := by
  have hi : ∀ u : Set Ω, MeasurableSet u → Integrable (u.indicator (fun _ => (1 : ℝ))) μ :=
    fun u hu => (integrable_const 1).indicator hu
  have h1 : condProb μ m (s ∪ t) ≤ᵐ[μ]
      μ[s.indicator (fun _ => (1 : ℝ)) + t.indicator (fun _ => (1 : ℝ)) | m] := by
    refine condExp_mono (hi _ (hs.union ht)) ((hi s hs).add (hi t ht))
      (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ t <;> simp [h1, h2]
  exact h1.trans (condExp_add (hi s hs) (hi t ht) m).le

lemma condProb_iUnion_le [IsFiniteMeasure μ] {κ : Type*} [Fintype κ]
    {s : κ → Set Ω} (hs : ∀ c, MeasurableSet (s c)) :
    condProb μ m (⋃ c, s c) ≤ᵐ[μ] ∑ c, condProb μ m (s c) := by
  classical
  have hi : ∀ c, Integrable ((s c).indicator (fun _ => (1 : ℝ))) μ :=
    fun c => (integrable_const 1).indicator (hs c)
  have hfun : (∑ c, (s c).indicator (fun _ => (1 : ℝ))) =
      fun a => ∑ c, (s c).indicator (fun _ => (1 : ℝ)) a := by
    ext a; simp [Finset.sum_apply]
  have h1 : condProb μ m (⋃ c, s c) ≤ᵐ[μ]
      μ[∑ c, (s c).indicator (fun _ => (1 : ℝ)) | m] := by
    refine condExp_mono ((integrable_const 1).indicator (MeasurableSet.iUnion hs))
      (by rw [hfun]; exact integrable_finsetSum _ fun c _ => hi c)
      (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ ⋃ c, s c
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h
      rw [Set.indicator_of_mem h, Finset.sum_apply]
      calc (1 : ℝ) = (s c).indicator (fun _ => (1 : ℝ)) ω := by rw [Set.indicator_of_mem hc]
        _ ≤ ∑ c, (s c).indicator (fun _ => (1 : ℝ)) ω :=
          Finset.single_le_sum (f := fun c => (s c).indicator (fun _ => (1 : ℝ)) ω)
            (fun c _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (Finset.mem_univ c)
    · rw [Set.indicator_of_notMem h, Finset.sum_apply]
      exact Finset.sum_nonneg fun c _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  exact h1.trans (condExp_finsetSum (fun c _ => hi c) m).le

/-- **Structural intersection certificate (Theorem `v13-e-intersection`),
`eq:structural-risk-4`.**  `θ` and the residual `b` are random (the environment), `m` is
the history σ-algebra `ℱ_t`, the portfolio and features are fixed at this history.  If the
structural contract holds, the residual contract holds on an event `G` with
`P(Gᶜ | ℱ_t) ≤ η`, then a.s.
`P(regret of a > ε | ℱ_t) ≤ min {1, η + P(θ ∈ H | ℱ_t)}`. -/
theorem structural_intersection_certificate [IsFiniteMeasure μ]
    (hm : m ≤ m0) (Pf : Portfolio X ι) {ε : ℝ} (hε : 0 ≤ ε) {φ : X → ι → ℝ}
    (hst : Pf.Structural φ) {θ : Ω → ι → ℝ} (hθ : Measurable θ) {b : Ω → X → ℝ}
    {G : Set Ω} (hG : MeasurableSet G) (hres : ∀ ω ∈ G, Pf.ResidualOK ε φ (θ ω) (b ω))
    (hW : MeasurableSet {ω | Pf.Wrong ε (Fval φ (θ ω) (b ω))})
    {η : Ω → ℝ} (hη : condProb μ m Gᶜ ≤ᵐ[μ] η) :
    condProb μ m {ω | Pf.Wrong ε (Fval φ (θ ω) (b ω))} ≤ᵐ[μ]
      fun ω => min 1 (η ω + condProb μ m (θ ⁻¹' Pf.H ε) ω) := by
  have hH : MeasurableSet (θ ⁻¹' Pf.H ε) := hθ Portfolio.measurableSet_H
  have hsub : {ω | Pf.Wrong ε (Fval φ (θ ω) (b ω))} ⊆ Gᶜ ∪ θ ⁻¹' Pf.H ε := by
    intro ω hω
    by_cases hg : ω ∈ G
    · exact Or.inr (Portfolio.wrong_imp_mem_H hε hst (hres ω hg) hω)
    · exact Or.inl hg
  filter_upwards [condProb_mono (m := m) hW (hG.compl.union hH) hsub,
    condProb_union_le (m := m) hG.compl hH, condProb_le_one hm hW, hη] with ω h1 h2 h3 h4
  refine le_min h3 ?_
  have h2' : condProb μ m (Gᶜ ∪ θ ⁻¹' Pf.H ε) ω ≤
      condProb μ m Gᶜ ω + condProb μ m (θ ⁻¹' Pf.H ε) ω := h2
  linarith

/-- **Theorem `v13-e-intersection`, `eq:structural-risk-5`.**  For any fixed cell mixtures
`p_c` in the simplex, a.s.
`P(θ ∈ H | ℱ_t) ≤ ∑_c P(θ ∈ H_c | ℱ_t) ≤ ∑_c P(∑_j p_{cj} A_{cj}(θ) > ε | ℱ_t)`. -/
theorem structural_mixture_bound [IsFiniteMeasure μ]
    (Pf : Portfolio X ι) {ε : ℝ} {θ : Ω → ι → ℝ} (hθ : Measurable θ)
    (p : (c : Fin Pf.K) → Fin (Pf.M c) → ℝ) (hp : ∀ c j, 0 ≤ p c j)
    (hp1 : ∀ c, ∑ j, p c j = 1) :
    (condProb μ m (θ ⁻¹' Pf.H ε) ≤ᵐ[μ] ∑ c, condProb μ m (θ ⁻¹' Pf.Hc ε c)) ∧
      ((∑ c, condProb μ m (θ ⁻¹' Pf.Hc ε c) : Ω → ℝ) ≤ᵐ[μ]
        ∑ c, condProb μ m (θ ⁻¹' Pf.Hmix ε c (p c))) := by
  constructor
  · have : θ ⁻¹' Pf.H ε = ⋃ c, θ ⁻¹' Pf.Hc ε c := by simp [Portfolio.H, Set.preimage_iUnion]
    rw [this]
    exact condProb_iUnion_le fun c => hθ (Portfolio.measurableSet_Hc c)
  · have hall : ∀ᵐ ω ∂μ, ∀ c, condProb μ m (θ ⁻¹' Pf.Hc ε c) ω ≤
        condProb μ m (θ ⁻¹' Pf.Hmix ε c (p c)) ω := by
      rw [ae_all_iff]
      intro c
      exact condProb_mono (hθ (Portfolio.measurableSet_Hc c))
        (hθ (Portfolio.measurableSet_Hmix c (p c)))
        (Set.preimage_mono (Portfolio.Hc_subset_Hmix c (hp c) (hp1 c)))
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun c _ => hω c

/-- Unconditional form of `v13-e-intersection` (the posterior as the measure): for a
probability measure, `P(wrong) ≤ min {1, P(Gᶜ) + P(θ ∈ H)}`,
`P(θ ∈ H) ≤ ∑_c P(θ ∈ H_c) ≤ ∑_c P(∑_j p_{cj} A_{cj}(θ) > ε)`.  No measurability of the
wrong event is needed here. -/
theorem structural_intersection_measure [IsProbabilityMeasure μ] (Pf : Portfolio X ι) {ε : ℝ}
    (hε : 0 ≤ ε) {φ : X → ι → ℝ} (hst : Pf.Structural φ) {θ : Ω → ι → ℝ} {b : Ω → X → ℝ}
    {G : Set Ω} (hres : ∀ ω ∈ G, Pf.ResidualOK ε φ (θ ω) (b ω))
    (p : (c : Fin Pf.K) → Fin (Pf.M c) → ℝ) (hp : ∀ c j, 0 ≤ p c j)
    (hp1 : ∀ c, ∑ j, p c j = 1) :
    μ {ω | Pf.Wrong ε (Fval φ (θ ω) (b ω))} ≤ min 1 (μ Gᶜ + μ (θ ⁻¹' Pf.H ε)) ∧
      μ (θ ⁻¹' Pf.H ε) ≤ ∑ c, μ (θ ⁻¹' Pf.Hc ε c) ∧
      ∑ c, μ (θ ⁻¹' Pf.Hc ε c) ≤ ∑ c, μ (θ ⁻¹' Pf.Hmix ε c (p c)) := by
  refine ⟨le_min prob_le_one ?_, ?_, ?_⟩
  · refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    by_cases hg : ω ∈ G
    · exact Or.inr (Portfolio.wrong_imp_mem_H hε hst (hres ω hg) hω)
    · exact Or.inl hg
  · have : θ ⁻¹' Pf.H ε = ⋃ c, θ ⁻¹' Pf.Hc ε c := by simp [Portfolio.H, Set.preimage_iUnion]
    rw [this]
    exact measure_iUnion_fintype_le _ _
  · exact Finset.sum_le_sum fun c _ =>
      measure_mono (Set.preimage_mono (Portfolio.Hc_subset_Hmix c (hp c) (hp1 c)))

end Intersection

/-! ### `v13-e-stopping`: adaptive selected returns -/

section Stopping

variable {X ι : Type*} [Fintype ι]
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Posterior-risk stopping for a countable family of (σ-algebra, return event, bad event)
triples: if the return events `S i` are disjoint, `S i` is measurable for the information
`m i`, and on `S i` the conditional probability of `Bad i` given `m i` is at most `δ`, then
`P(⋃ S i ∩ Bad i) ≤ δ P(⋃ S i)`. -/
theorem posterior_risk_family [IsFiniteMeasure μ] {I : Type*} [Countable I]
    (m : I → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m0) (S Bad : I → Set Ω)
    (hS : ∀ i, MeasurableSet[m i] (S i)) (hSdisj : Pairwise (Function.onFun Disjoint S))
    (hBad : ∀ i, MeasurableSet (Bad i)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrisk : ∀ i, ∀ᵐ ω ∂μ, ω ∈ S i → condProb μ (m i) (Bad i) ω ≤ δ) :
    μ (⋃ i, S i ∩ Bad i) ≤ ENNReal.ofReal δ * μ (⋃ i, S i) := by
  have hSm : ∀ i, MeasurableSet (S i) := fun i => hm i _ (hS i)
  have hr : ∀ s : Set Ω, ENNReal.ofReal (μ.real s) = μ s := fun s =>
    ENNReal.ofReal_toReal (measure_ne_top μ s)
  have hone : ∀ i, μ.real (S i ∩ Bad i) ≤ δ * μ.real (S i) := by
    intro i
    have hint : Integrable ((Bad i).indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const 1).indicator (hBad i)
    have h1 : ∫ ω in S i, (Bad i).indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (S i ∩ Bad i) := by
      rw [integral_indicator_const _ (hBad i), smul_eq_mul, mul_one,
        measureReal_restrict_apply (hBad i), Set.inter_comm]
    have h2 := setIntegral_condExp (hm i) hint (hS i)
    have h3 : ∫ ω in S i, (μ[(Bad i).indicator (fun _ => (1 : ℝ)) | m i]) ω ∂μ ≤
        ∫ _ω in S i, δ ∂μ :=
      setIntegral_mono_on_ae integrable_condExp.integrableOn (integrable_const δ).integrableOn
        (hSm i) (hrisk i)
    rw [setIntegral_const, smul_eq_mul] at h3
    linarith [mul_comm (μ.real (S i)) δ]
  have hE : ∀ i, μ (S i ∩ Bad i) ≤ ENNReal.ofReal δ * μ (S i) := by
    intro i
    have := ENNReal.ofReal_le_ofReal (hone i)
    rwa [ENNReal.ofReal_mul hδ, hr, hr] at this
  calc μ (⋃ i, S i ∩ Bad i) ≤ ∑' i, μ (S i ∩ Bad i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal δ * μ (S i) := tsum_le_tsum hE
    _ = ENNReal.ofReal δ * ∑' i, μ (S i) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal δ * μ (⋃ i, S i) := by rw [measure_iUnion hSdisj hSm]

/-- **Adaptive selected returns under the posterior model (Corollary `v13-e-stopping`),
`eq:structural-risk-7`.**

At each decision time `t` the procedure selects, as a function `sel t` of the history
`ℱ t`, one structural description `Pf t d` out of a countable catalogue `D` (cover,
policies, numerical refinements; the chosen action is part of the description through its
retained set).  Each description satisfies the contracts of `v13-e-intersection` at time
`t` (structural contract; residual contract on `G t d` with `P(G t dᶜ | ℱ t) ≤ η t d`).
`Qbar t` is a validated upper bound on `eq:structural-risk-4` for the selected description,
and the procedure returns at time `t` (event `Ret t`, `ℱ t`-measurable, the events for
different `t` disjoint; a finite cap is the case `Ret t = ∅` for large `t`) only when
`Qbar t ≤ δ`.  Then `P(wrong and return) ≤ δ P(return)`. -/
theorem adaptive_selected_returns [IsFiniteMeasure μ] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : ∀ t, ℱ t ≤ m0) {D : Type*} [Countable D] (Pf : ℕ → D → Portfolio X ι) {ε : ℝ}
    (hε : 0 ≤ ε) {φ : X → ι → ℝ} (hst : ∀ t d, (Pf t d).Structural φ) {θ : Ω → ι → ℝ}
    (hθ : Measurable θ) {b : Ω → X → ℝ} (G : ℕ → D → Set Ω)
    (hG : ∀ t d, MeasurableSet (G t d))
    (hres : ∀ t d, ∀ ω ∈ G t d, (Pf t d).ResidualOK ε φ (θ ω) (b ω))
    (hW : ∀ t d, MeasurableSet {ω | (Pf t d).Wrong ε (Fval φ (θ ω) (b ω))})
    (η : ℕ → D → Ω → ℝ) (hη : ∀ t d, condProb μ (ℱ t) (G t d)ᶜ ≤ᵐ[μ] η t d)
    (sel : ℕ → Ω → D) (hsel : ∀ t d, MeasurableSet[ℱ t] {ω | sel t ω = d})
    (Ret : ℕ → Set Ω) (hRet : ∀ t, MeasurableSet[ℱ t] (Ret t))
    (hdisj : Pairwise (Function.onFun Disjoint Ret)) (Qbar : ℕ → Ω → ℝ)
    (hQ : ∀ t d, ∀ᵐ ω ∂μ, ω ∈ Ret t → sel t ω = d →
      min 1 (η t d ω + condProb μ (ℱ t) (θ ⁻¹' (Pf t d).H ε) ω) ≤ Qbar t ω)
    {δ : ℝ} (hδ : 0 ≤ δ) (hret : ∀ t ω, ω ∈ Ret t → Qbar t ω ≤ δ) :
    μ {ω | ∃ t, ω ∈ Ret t ∧ (Pf t (sel t ω)).Wrong ε (Fval φ (θ ω) (b ω))} ≤
      ENNReal.ofReal δ * μ (⋃ t, Ret t) := by
  let S : ℕ × D → Set Ω := fun i => Ret i.1 ∩ {ω | sel i.1 ω = i.2}
  let Bad : ℕ × D → Set Ω := fun i => {ω | (Pf i.1 i.2).Wrong ε (Fval φ (θ ω) (b ω))}
  have hmain := posterior_risk_family (μ := μ) (fun i : ℕ × D => ℱ i.1) (fun i => hℱ i.1) S Bad
    (fun i => (hRet i.1).inter (hsel i.1 i.2)) ?_ (fun i => hW i.1 i.2) hδ ?_
  · have h1 : {ω | ∃ t, ω ∈ Ret t ∧ (Pf t (sel t ω)).Wrong ε (Fval φ (θ ω) (b ω))} =
        ⋃ i, S i ∩ Bad i := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, S, Bad, Prod.exists]
      constructor
      · rintro ⟨t, h1, h2⟩
        exact ⟨t, sel t ω, ⟨h1, rfl⟩, h2⟩
      · rintro ⟨t, d, ⟨h1, rfl⟩, h2⟩
        exact ⟨t, h1, h2⟩
    have h2 : ⋃ t, Ret t = ⋃ i, S i := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, S, Prod.exists]
      constructor
      · rintro ⟨t, h1⟩
        exact ⟨t, sel t ω, h1, rfl⟩
      · rintro ⟨t, d, h1, -⟩
        exact ⟨t, h1⟩
    rw [h1, h2]
    exact hmain
  · rintro ⟨t, d⟩ ⟨t', d'⟩ hne
    show Disjoint (S (t, d)) (S (t', d'))
    rw [Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    by_cases htt : t = t'
    · subst htt
      apply hne
      simp only [Set.mem_ofPred_eq] at h2 h4
      rw [← h2, ← h4]
    · exact Set.disjoint_left.mp (hdisj htt) h1 h3
  · rintro ⟨t, d⟩
    filter_upwards [structural_intersection_certificate (μ := μ) (hℱ t) (Pf t d) hε (hst t d) hθ
      (hG t d) (hres t d) (hW t d) (hη t d), hQ t d] with ω h1 h2
    rintro ⟨hr, hs⟩
    exact (h1.trans (h2 hr hs)).trans (hret t ω hr)

end Stopping

/-! ### `v13-e-compression`: verified implication and event compression -/

section Compression

variable {I κ : Type*} [Fintype κ]

/-- The intersection of the strict inequalities `v_iᵀz > h_i`, `i ∈ s` (a cell). -/
def cellSet (s : Finset I) (v : I → κ → ℝ) (h : I → ℝ) : Set (κ → ℝ) :=
  {z | ∀ i ∈ s, h i < v i ⬝ᵥ z}

/-- A verified implication certificate (`eq:structural-risk-9`): nonnegative multipliers on
the rows `s`, not all zero, with `v_* = ∑ λ_i v_i` and `h_* ≤ ∑ λ_i h_i`. -/
def Certified (s : Finset I) (v : I → κ → ℝ) (h : I → ℝ) (vs : κ → ℝ) (hs : ℝ) : Prop :=
  ∃ lam : I → ℝ, (∀ i ∈ s, 0 ≤ lam i) ∧ (∃ i ∈ s, lam i ≠ 0) ∧
    vs = ∑ i ∈ s, lam i • v i ∧ hs ≤ ∑ i ∈ s, lam i * h i

/-- **Proposition `v13-e-compression`, main claim.**  A certified nonnegative, not
identically zero combination of strict inequalities is implied by them. -/
theorem certified_implies {s : Finset I} {v : I → κ → ℝ} {h : I → ℝ} {vs : κ → ℝ} {hs : ℝ}
    (hc : Certified s v h vs hs) {z : κ → ℝ} (hz : z ∈ cellSet s v h) : hs < vs ⬝ᵥ z := by
  obtain ⟨lam, hlam, ⟨i0, hi0, hne⟩, hv, hh⟩ := hc
  have hdot : vs ⬝ᵥ z = ∑ i ∈ s, lam i * (v i ⬝ᵥ z) := by
    rw [hv, sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  rw [hdot]
  refine lt_of_le_of_lt hh (Finset.sum_lt_sum ?_ ?_)
  · intro i hi
    exact mul_le_mul_of_nonneg_left (hz i hi).le (hlam i hi)
  · exact ⟨i0, hi0, mul_lt_mul_of_pos_left (hz i0 hi0)
      (lt_of_le_of_ne (hlam i0 hi0) (Ne.symm hne))⟩

/-- **`v13-e-compression` (1).**  A row implied by the other rows of a cell may be removed:
the cell event is unchanged. -/
theorem remove_implied_row [DecidableEq I] {s : Finset I} {v : I → κ → ℝ} {h : I → ℝ} {r : I}
    (hc : Certified (s.erase r) v h (v r) (h r)) :
    cellSet s v h = cellSet (s.erase r) v h := by
  ext z
  constructor
  · intro hz i hi
    exact hz i (Finset.mem_of_mem_erase hi)
  · intro hz i hi
    by_cases hir : i = r
    · subst hir
      exact certified_implies hc hz
    · exact hz i (Finset.mem_erase.mpr ⟨hir, hi⟩)

/-- **`v13-e-compression` (2), containment.**  If each row of the cell `H_d` is implied by
the rows of `H_c`, then `H_c ⊆ H_d`. -/
theorem cell_subset_of_certified {sc sd : Finset I} {v : I → κ → ℝ} {h : I → ℝ}
    (hc : ∀ i ∈ sd, Certified sc v h (v i) (h i)) : cellSet sc v h ⊆ cellSet sd v h :=
  fun _ hz i hi => certified_implies (hc i hi) hz

/-- **`v13-e-compression` (2), removal.**  Such a cell `H_c` may be removed from the union:
the union over all cells equals the union over the cells other than `c`. -/
theorem remove_dominated_cell {C : Type*} (cells : C → Finset I) {v : I → κ → ℝ} {h : I → ℝ}
    {c d : C} (hcd : c ≠ d) (hc : ∀ i ∈ cells d, Certified (cells c) v h (v i) (h i)) :
    (⋃ c', cellSet (cells c') v h) = ⋃ c' ∈ {c' : C | c' ≠ c}, cellSet (cells c') v h := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨c', hz⟩
    by_cases h' : c' = c
    · subst h'
      exact ⟨d, Ne.symm hcd, cell_subset_of_certified hc hz⟩
    · exact ⟨c', h', hz⟩
  · rintro ⟨c', -, hz⟩
    exact ⟨c', hz⟩

/-- **`v13-e-compression` (3).**  If `∑ λ_i v_i = 0` and `∑ λ_i h_i ≥ 0` for nonnegative
multipliers not all zero, the cell is empty. -/
theorem cell_empty_of_certified {s : Finset I} {v : I → κ → ℝ} {h : I → ℝ} {lam : I → ℝ}
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hne : ∃ i ∈ s, lam i ≠ 0) (hv : ∑ i ∈ s, lam i • v i = 0)
    (hh : 0 ≤ ∑ i ∈ s, lam i * h i) : cellSet s v h = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hc : Certified s v h (0 : κ → ℝ) 0 := ⟨lam, hlam, hne, hv.symm, hh⟩
  have := certified_implies hc hz
  simp at this

omit [Fintype κ] in
/-- Special case of `v13-e-compression`: a positive-ray implication (`v_r = a v_i`,
`h_r ≤ a h_i`, `a > 0`); `a = 1` is an exact duplicate row with the larger threshold
kept. -/
theorem certified_of_ray {s : Finset I} {v : I → κ → ℝ} {h : I → ℝ} {i : I} (hi : i ∈ s)
    {a : ℝ} (ha : 0 < a) {vs : κ → ℝ} {hs : ℝ} (hv : vs = a • v i) (hh : hs ≤ a * h i) :
    Certified s v h vs hs := by
  classical
  refine ⟨fun j => if j = i then a else 0, fun j _ => ?_, ⟨i, hi, by simp [ha.ne']⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [ha.le, le_rfl]
  · simp [Finset.sum_ite_eq', hi, hv, ite_smul]
  · simp [Finset.sum_ite_eq', hi, hh, ite_mul]

/-- The nonzero-multiplier requirement in `v13-e-compression` cannot be dropped: the
all-zero combination would "prove" `0 > 0`. -/
theorem zero_multiplier_invalid {s : Finset I} {v : I → κ → ℝ} {z : κ → ℝ} :
    ¬ ((0 : ℝ) < (∑ i ∈ s, (0 : ℝ) • v i) ⬝ᵥ z) := by simp

end Compression

/-! ### `v13-e-boxes`: certified box approximation -/

section Boxes

open Classical in
/-- The processed Gaussian event `H = ⋃_c ⋂_{i ∈ rows c} {z : v_iᵀz > h_i}`
(`eq:structural-risk-8`); a cell with no rows is the whole space. -/
def unionSet {k : ℕ} {I C : Type*} (rows : C → Finset I) (v : I → Fin k → ℝ) (h : I → ℝ) :
    Set (Fin k → ℝ) :=
  ⋃ c, cellSet (rows c) v h

variable {k : ℕ}

/-- Lower corner of the grid box with multi-index `n` (side `2R/N`). -/
noncomputable def boxLo (R : ℝ) (N : ℕ) (n : Fin k → Fin N) (j : Fin k) : ℝ :=
  -R + ((n j : ℕ) : ℝ) * (2 * R / N)

/-- Upper corner of the grid box with multi-index `n`. -/
noncomputable def boxHi (R : ℝ) (N : ℕ) (n : Fin k → Fin N) (j : Fin k) : ℝ :=
  -R + (((n j : ℕ) : ℝ) + 1) * (2 * R / N)

/-- The grid box (one admissible boundary assignment: half-open coordinates). -/
noncomputable def box (R : ℝ) (N : ℕ) (n : Fin k → Fin N) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun j => Set.Ioc (boxLo R N n j) (boxHi R N n j)

/-- The cube `[-R, R]^k`. -/
def cube (k : ℕ) (R : ℝ) : Set (Fin k → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R) R

variable {I C : Type*}

/-- Minimum over the (closed) box of the affine row `v_iᵀz - h_i`, by endpoint selection
according to the signs of `v_i`. -/
noncomputable def rowMin (v : I → Fin k → ℝ) (h : I → ℝ) (R : ℝ) (N : ℕ) (n : Fin k → Fin N) (i : I) : ℝ :=
  (∑ j, if 0 ≤ v i j then v i j * boxLo R N n j else v i j * boxHi R N n j) - h i

/-- Maximum over the (closed) box of the affine row `v_iᵀz - h_i`. -/
noncomputable def rowMax (v : I → Fin k → ℝ) (h : I → ℝ) (R : ℝ) (N : ℕ) (n : Fin k → Fin N) (i : I) : ℝ :=
  (∑ j, if 0 ≤ v i j then v i j * boxHi R N n j else v i j * boxLo R N n j) - h i

/-- A box is *inside* if every row of at least one cell has strictly positive minimum. -/
def Inside (rows : C → Finset I) (v : I → Fin k → ℝ) (h : I → ℝ) (R : ℝ) (N : ℕ)
    (n : Fin k → Fin N) : Prop :=
  ∃ c, ∀ i ∈ rows c, 0 < rowMin v h R N n i

/-- A box is *outside* if each cell has some row with maximum at most zero. -/
def Outside (rows : C → Finset I) (v : I → Fin k → ℝ) (h : I → ℝ) (R : ℝ) (N : ℕ)
    (n : Fin k → Fin N) : Prop :=
  ∀ c, ∃ i ∈ rows c, rowMax v h R N n i ≤ 0

open Classical in
/-- `q_-`: the total Gaussian mass of the inside boxes. -/
noncomputable def qMinus (rows : C → Finset I) (v : I → Fin k → ℝ) (h : I → ℝ) (R : ℝ)
    (N : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.univ.filter (fun n : Fin k → Fin N => Inside rows v h R N n),
    stdPi (Fin k) (box R N n)

open Classical in
/-- Total Gaussian mass of the undecided boxes. -/
noncomputable def qUndecided (rows : C → Finset I) (v : I → Fin k → ℝ) (h : I → ℝ) (R : ℝ)
    (N : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.univ.filter
      (fun n : Fin k → Fin N => ¬ Inside rows v h R N n ∧ ¬ Outside rows v h R N n),
    stdPi (Fin k) (box R N n)

/-- `q_+`: inside plus undecided box masses plus the probability outside `[-R, R]^k`. -/
noncomputable def qPlus (rows : C → Finset I) (v : I → Fin k → ℝ) (h : I → ℝ) (R : ℝ)
    (N : ℕ) : ℝ≥0∞ :=
  qMinus rows v h R N + qUndecided rows v h R N + stdPi (Fin k) (cube k R)ᶜ

lemma measurableSet_box (R : ℝ) (N : ℕ) (n : Fin k → Fin N) : MeasurableSet (box R N n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma measurableSet_cube (R : ℝ) : MeasurableSet (cube k R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma row_bounds (v : I → Fin k → ℝ) (h : I → ℝ) {R : ℝ} {N : ℕ} {n : Fin k → Fin N}
    {z : Fin k → ℝ} (hz : z ∈ box R N n) (i : I) :
    rowMin v h R N n i ≤ v i ⬝ᵥ z - h i ∧ v i ⬝ᵥ z - h i ≤ rowMax v h R N n i := by
  have hz' : ∀ j, boxLo R N n j < z j ∧ z j ≤ boxHi R N n j := fun j => hz j (Set.mem_univ j)
  unfold rowMin rowMax dotProduct
  constructor
  · refine sub_le_sub_right (Finset.sum_le_sum fun j _ => ?_) _
    split_ifs with hp
    · exact mul_le_mul_of_nonneg_left (hz' j).1.le hp
    · exact mul_le_mul_of_nonpos_left (hz' j).2 (not_le.mp hp).le
  · refine sub_le_sub_right (Finset.sum_le_sum fun j _ => ?_) _
    split_ifs with hp
    · exact mul_le_mul_of_nonneg_left (hz' j).2 hp
    · exact mul_le_mul_of_nonpos_left (hz' j).1.le (not_le.mp hp).le

lemma rowMax_sub_rowMin (v : I → Fin k → ℝ) (h : I → ℝ) (R : ℝ) (N : ℕ) (n : Fin k → Fin N)
    (i : I) : rowMax v h R N n i - rowMin v h R N n i = 2 * R / N * ∑ j, |v i j| := by
  unfold rowMax rowMin
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hp
  · rw [abs_of_nonneg hp]; unfold boxHi boxLo; ring
  · rw [abs_of_neg (not_le.mp hp)]; unfold boxHi boxLo; ring

lemma exists_grid_index {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Ioc (-R) R) :
    ∃ m : Fin N, -R + ((m : ℕ) : ℝ) * (2 * R / N) < x ∧
      x ≤ -R + (((m : ℕ) : ℝ) + 1) * (2 * R / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < 2 * R / N := by positivity
  set t : ℝ := (x + R) / (2 * R / N) with ht
  have ht0 : 0 < t := div_pos (by linarith [hx.1]) hh
  have htN : t ≤ N := by
    rw [ht, div_le_iff₀ hh]
    have : (N : ℝ) * (2 * R / N) = 2 * R := by field_simp
    rw [this]; linarith [hx.2]
  have hx' : x + R = t * (2 * R / N) := by rw [ht]; field_simp
  have hc1 : 1 ≤ ⌈t⌉₊ := Nat.ceil_pos.mpr ht0
  have hcN : ⌈t⌉₊ ≤ N := Nat.ceil_le.mpr htN
  have hcast : (((⌈t⌉₊ - 1 : ℕ) : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  refine ⟨⟨⌈t⌉₊ - 1, by omega⟩, ?_, ?_⟩
  · show -R + (((⌈t⌉₊ - 1 : ℕ) : ℕ) : ℝ) * (2 * R / N) < x
    rw [hcast]
    have h1 : (⌈t⌉₊ : ℝ) - 1 < t := by linarith [Nat.ceil_lt_add_one ht0.le]
    have := mul_lt_mul_of_pos_right h1 hh
    linarith
  · show x ≤ -R + ((((⌈t⌉₊ - 1 : ℕ) : ℕ) : ℝ) + 1) * (2 * R / N)
    rw [hcast, sub_add_cancel]
    have h1 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have := mul_le_mul_of_nonneg_right h1 hh.le
    linarith

lemma exists_box {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) {z : Fin k → ℝ}
    (hz : z ∈ Set.pi Set.univ fun _ : Fin k => Set.Ioc (-R) R) : ∃ n, z ∈ box R N n := by
  choose n hn using fun j => exists_grid_index hR hN (hz j (Set.mem_univ j))
  exact ⟨n, fun j _ => hn j⟩

lemma box_disjoint {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) {n n' : Fin k → Fin N}
    (hne : n ≠ n') : Disjoint (box R N n) (box R N n') := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < 2 * R / N := by positivity
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have key : ∀ a b : Fin k → Fin N, (a j : ℕ) < (b j : ℕ) → ∀ z, z ∈ box R N a →
      z ∈ box R N b → False := by
    intro a b hab z hza hzb
    have h1 := (hza j (Set.mem_univ j)).2
    have h2 := (hzb j (Set.mem_univ j)).1
    unfold boxHi at h1
    unfold boxLo at h2
    have h3 : ((a j : ℕ) : ℝ) + 1 ≤ ((b j : ℕ) : ℝ) := by exact_mod_cast hab
    have := mul_le_mul_of_nonneg_right h3 hh.le
    linarith
  rw [Set.disjoint_left]
  intro z hz hz'
  have hj' : (n j : ℕ) ≠ (n' j : ℕ) := fun h => hj (Fin.ext h)
  rcases lt_or_gt_of_ne hj' with hlt | hgt
  · exact key n n' hlt z hz hz'
  · exact key n' n hgt z hz' hz

lemma box_subset_cube {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) (n : Fin k → Fin N) :
    box R N n ⊆ cube k R := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < 2 * R / N := by positivity
  intro z hz j _
  have h1 := hz j (Set.mem_univ j)
  unfold boxLo boxHi at h1
  have h2 : (0 : ℝ) ≤ ((n j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : ((n j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (n j).isLt
  have h4 := mul_le_mul_of_nonneg_right h3 hh.le
  have h5 : (N : ℝ) * (2 * R / N) = 2 * R := by field_simp
  have h6 := mul_nonneg h2 hh.le
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

lemma stdPi_eval_preimage (j : Fin k) {s : Set ℝ} (hs : MeasurableSet s) :
    stdPi (Fin k) ((fun z : Fin k → ℝ => z j) ⁻¹' s) = gaussianReal 0 1 s :=
  (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j).measure_preimage
    hs.nullMeasurableSet

/-- The strip around a nonzero row hyperplane has small Gaussian mass:
`P(|vᵀZ - t| ≤ a ‖v‖₁) ≤ a √k`. -/
theorem strip_le (w : Fin k → ℝ) (hw : w ≠ 0) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    stdPi (Fin k) {z | |w ⬝ᵥ z - t| ≤ a * ∑ j, |w j|} ≤ ENNReal.ofReal (a * √(k : ℝ)) := by
  set W : ℝ := ∑ j, |w j| with hW
  set s2 : ℝ := ∑ j, w j ^ 2 with hs2
  have hs2pos : 0 < s2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    have hj' : w j ≠ 0 := hj
    calc 0 < w j ^ 2 := by positivity
      _ ≤ s2 := Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ j)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hset : {z : Fin k → ℝ | |w ⬝ᵥ z - t| ≤ a * W} =
      (fun z => ∑ j, w j * z j) ⁻¹' Set.Icc (t - a * W) (t + a * W) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le, dotProduct]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmeas : Measurable fun z : Fin k → ℝ => ∑ j, w j * z j := by fun_prop
  rw [hset, ← Measure.map_apply hmeas measurableSet_Icc, map_dot_stdPi]
  have hnn : (s2.toNNReal) ≠ 0 := by
    simpa [Real.toNNReal_eq_zero, not_le] using hs2pos
  refine (gaussianReal_Icc_le 0 hnn (by nlinarith [mul_nonneg ha hW0])).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Real.coe_toNNReal _ hs2pos.le]
  have hsq : (0 : ℝ) < √s2 := Real.sqrt_pos.mpr hs2pos
  have hden : 2 * √s2 ≤ √(2 * Real.pi * s2) := by
    rw [Real.le_sqrt' (by positivity)]
    have h1 : (2 * √s2) ^ 2 = 4 * s2 := by rw [mul_pow, Real.sq_sqrt hs2pos.le]; norm_num
    rw [h1]
    nlinarith [Real.pi_gt_three]
  have hWle : W ≤ √(k : ℝ) * √s2 := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
    apply Real.le_sqrt_of_sq_le
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun j => |w j|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
    exact h
  have hk0 : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
  have e1 : t + a * W - (t - a * W) = 2 * a * W := by ring
  rw [e1]
  calc 2 * a * W ≤ 2 * a * (√(k : ℝ) * √s2) := by gcongr
    _ = a * √(k : ℝ) * (2 * √s2) := by ring
    _ ≤ a * √(k : ℝ) * √(2 * Real.pi * s2) := by gcongr

/-- Gaussian mass outside the cube: union bound of coordinate Chernoff tails. -/
theorem cube_compl_le {R : ℝ} (hR : 0 ≤ R) :
    stdPi (Fin k) (cube k R)ᶜ ≤ (k : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) := by
  have hsub : (cube k R)ᶜ ⊆ ⋃ j, (fun z : Fin k → ℝ => z j) ⁻¹' {x : ℝ | R < |x|} := by
    intro z hz
    simp only [cube, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_const, not_forall,
      Set.mem_Icc, not_and_or, not_le] at hz
    obtain ⟨j, hj⟩ := hz
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    show R < |z j|
    rw [lt_abs]
    rcases hj with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hm : MeasurableSet {x : ℝ | R < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  calc stdPi (Fin k) (cube k R)ᶜ
      ≤ ∑ j, stdPi (Fin k) ((fun z : Fin k → ℝ => z j) ⁻¹' {x : ℝ | R < |x|}) :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _j : Fin k, ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) :=
        Finset.sum_le_sum fun j _ => by
          rw [stdPi_eval_preimage j hm]; exact gaussian_abs_tail hR
    _ = (k : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Boundary assignment does not affect Gaussian probability: the complement of the
half-open cube has the same mass bound as the complement of the closed cube. -/
lemma Ioc_cube_compl_le (R : ℝ) :
    stdPi (Fin k) (Set.pi Set.univ fun _ : Fin k => Set.Ioc (-R) R)ᶜ ≤
      stdPi (Fin k) (cube k R)ᶜ := by
  have hsub : (Set.pi Set.univ fun _ : Fin k => Set.Ioc (-R) R)ᶜ ⊆
      (cube k R)ᶜ ∪ ⋃ j, (fun z : Fin k → ℝ => z j) ⁻¹' {-R} := by
    intro z hz
    by_cases hc : z ∈ cube k R
    · right
      simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hz
      obtain ⟨j, hj⟩ := hz
      have hcj := hc j (Set.mem_univ j)
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      show z j = -R
      by_contra hne
      exact hj ⟨lt_of_le_of_ne hcj.1 (Ne.symm hne), hcj.2⟩
    · exact Or.inl hc
  have h0 : gaussianReal 0 1 ({-R} : Set ℝ) = 0 := by
    have := gaussianReal_Icc_le 0 (v := 1) one_ne_zero (le_refl (-R))
    simpa using this
  calc stdPi (Fin k) (Set.pi Set.univ fun _ : Fin k => Set.Ioc (-R) R)ᶜ
      ≤ stdPi (Fin k) (cube k R)ᶜ +
          stdPi (Fin k) (⋃ j, (fun z : Fin k → ℝ => z j) ⁻¹' {-R}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ stdPi (Fin k) (cube k R)ᶜ + ∑ j : Fin k, stdPi (Fin k)
          ((fun z : Fin k → ℝ => z j) ⁻¹' {-R}) := by
        gcongr; exact measure_iUnion_fintype_le _ _
    _ = stdPi (Fin k) (cube k R)ᶜ := by
        simp [stdPi_eval_preimage _ (measurableSet_singleton (-R)), h0]

lemma ofReal_nat_mul (n : ℕ) (x : ℝ) :
    ENNReal.ofReal (n * x) = (n : ℝ≥0∞) * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

variable [Fintype I]

/-- **Certified box approximation (Theorem `v13-e-boxes`), `eq:structural-risk-10`.**
For `Z ~ N(0, I_k)`, a finite union of intersections of strict inequalities with nonzero
rows `v_i` (`M = card I` rows), `R > 0` and `N ≥ 1` (box side `h = 2R/N`):
`q_- ≤ q ≤ q_+ ≤ 1` and `q_+ - q_- ≤ 2k e^{-R²/2} + M h √k`. -/
theorem certified_box_approximation (rows : C → Finset I) (v : I → Fin k → ℝ) (h : I → ℝ)
    (hv : ∀ i, v i ≠ 0) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) :
    qMinus rows v h R N ≤ stdPi (Fin k) (unionSet rows v h) ∧
      stdPi (Fin k) (unionSet rows v h) ≤ qPlus rows v h R N ∧
      qPlus rows v h R N ≤ 1 ∧
      qPlus rows v h R N ≤ qMinus rows v h R N +
        ENNReal.ofReal (2 * k * Real.exp (-R ^ 2 / 2) +
          Fintype.card I * (2 * R / N) * √(k : ℝ)) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < 2 * R / N := by positivity
  have hsumB : ∀ s : Finset (Fin k → Fin N),
      stdPi (Fin k) (⋃ n ∈ s, box R N n) = ∑ n ∈ s, stdPi (Fin k) (box R N n) := fun s =>
    measure_biUnion_finset (fun n _ n' _ hne => box_disjoint hR hN hne)
      (fun n _ => measurableSet_box R N n)
  set ins := Finset.univ.filter (fun n : Fin k → Fin N => Inside rows v h R N n) with hins
  set und := Finset.univ.filter
    (fun n : Fin k → Fin N => ¬ Inside rows v h R N n ∧ ¬ Outside rows v h R N n) with hund
  have hqm : qMinus rows v h R N = stdPi (Fin k) (⋃ n ∈ ins, box R N n) := by
    rw [hsumB]; rfl
  have hqu : qUndecided rows v h R N = stdPi (Fin k) (⋃ n ∈ und, box R N n) := by
    rw [hsumB]; rfl
  -- inside boxes lie in the event
  have hin : (⋃ n ∈ ins, box R N n) ⊆ unionSet rows v h := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨n, hn, hzn⟩ := hz
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hn).2
    refine Set.mem_iUnion.mpr ⟨c, fun i hi => ?_⟩
    have := (row_bounds v h hzn i).1
    linarith [hc i hi]
  -- the event is covered by inside boxes, undecided boxes and the exterior
  have hcov : unionSet rows v h ⊆ (⋃ n ∈ ins, box R N n) ∪ (⋃ n ∈ und, box R N n) ∪
      (Set.pi Set.univ fun _ : Fin k => Set.Ioc (-R) R)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ Set.pi Set.univ fun _ : Fin k => Set.Ioc (-R) R
    · left
      obtain ⟨n, hn⟩ := exists_box hR hN hzc
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hz
      have hnot : ¬ Outside rows v h R N n := by
        intro hout
        obtain ⟨i, hi, hmax⟩ := hout c
        have := (row_bounds v h hn i).2
        linarith [hc i hi]
      by_cases hI : Inside rows v h R N n
      · left
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, hn⟩
      · right
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, hnot⟩, hn⟩
    · exact Or.inr hzc
  -- undecided boxes lie in the union of the row strips
  have hstrip : (⋃ n ∈ und, box R N n) ⊆
      ⋃ i, {z : Fin k → ℝ | |v i ⬝ᵥ z - h i| ≤ 2 * R / N * ∑ j, |v i j|} := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨n, hn, hzn⟩ := hz
    obtain ⟨-, hnI, hnO⟩ := Finset.mem_filter.mp hn
    unfold Outside at hnO
    push Not at hnO
    obtain ⟨c, hc⟩ := hnO
    unfold Inside at hnI
    push Not at hnI
    obtain ⟨i, hi, hmin⟩ := hnI c
    have hmax := hc i hi
    have hb := row_bounds v h hzn i
    have hd := rowMax_sub_rowMin v h R N n i
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    show |v i ⬝ᵥ z - h i| ≤ 2 * R / N * ∑ j, |v i j|
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hqm]; exact measure_mono hin
  · unfold qPlus
    rw [hqm, hqu]
    calc stdPi (Fin k) (unionSet rows v h)
        ≤ stdPi (Fin k) (⋃ n ∈ ins, box R N n) + stdPi (Fin k) (⋃ n ∈ und, box R N n) +
            stdPi (Fin k) (Set.pi Set.univ fun _ : Fin k => Set.Ioc (-R) R)ᶜ :=
          (measure_mono hcov).trans
            ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ _ := add_le_add le_rfl (Ioc_cube_compl_le R)
  · unfold qPlus
    have hdisj : Disjoint ins und := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hsum : qMinus rows v h R N + qUndecided rows v h R N =
        stdPi (Fin k) (⋃ n ∈ ins ∪ und, box R N n) := by
      rw [hsumB, Finset.sum_union hdisj]; rfl
    rw [hsum]
    calc stdPi (Fin k) (⋃ n ∈ ins ∪ und, box R N n) + stdPi (Fin k) (cube k R)ᶜ
        ≤ stdPi (Fin k) (cube k R) + stdPi (Fin k) (cube k R)ᶜ := by
          gcongr
          exact Set.iUnion₂_subset fun n _ => box_subset_cube hR hN n
      _ = 1 := by rw [measure_add_measure_compl (measurableSet_cube R), measure_univ]
  · unfold qPlus
    have hu : qUndecided rows v h R N ≤
        (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (2 * R / N * √(k : ℝ)) := by
      rw [hqu]
      calc stdPi (Fin k) (⋃ n ∈ und, box R N n)
          ≤ ∑ i, stdPi (Fin k)
              {z : Fin k → ℝ | |v i ⬝ᵥ z - h i| ≤ 2 * R / N * ∑ j, |v i j|} :=
            (measure_mono hstrip).trans (measure_iUnion_fintype_le _ _)
        _ ≤ ∑ _i : I, ENNReal.ofReal (2 * R / N * √(k : ℝ)) :=
            Finset.sum_le_sum fun i _ => strip_le (v i) (hv i) (h i) hh.le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have ht := cube_compl_le (k := k) hR.le
    have he : ENNReal.ofReal (2 * k * Real.exp (-R ^ 2 / 2) +
        Fintype.card I * (2 * R / N) * √(k : ℝ)) =
        (k : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) +
          (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (2 * R / N * √(k : ℝ)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_nat_mul,
        ← ofReal_nat_mul]
      congr 2 <;> ring
    rw [he, add_assoc]
    refine add_le_add le_rfl ?_
    rw [add_comm]
    exact add_le_add ht hu

/-- **`v13-e-boxes`, attainability of any width.**  For every `ζ > 0` there are a rational
`R > 0` and an integer `N ≥ 1` (hence `N^k` boxes) and rational endpoints
`q̲ ≤ q_- ≤ q ≤ q_+ ≤ q̄` with `q̄ - q̲ ≤ ζ`. -/
theorem certified_box_width (rows : C → Finset I) (v : I → Fin k → ℝ) (h : I → ℝ)
    (hv : ∀ i, v i ≠ 0) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (R : ℚ) (N : ℕ) (qlo qhi : ℚ), 0 < R ∧ 0 < N ∧
      Fintype.card (Fin k → Fin N) = N ^ k ∧
      ENNReal.ofReal qlo ≤ qMinus rows v h R N ∧
      qMinus rows v h R N ≤ stdPi (Fin k) (unionSet rows v h) ∧
      stdPi (Fin k) (unionSet rows v h) ≤ qPlus rows v h R N ∧
      qPlus rows v h R N ≤ ENNReal.ofReal qhi ∧ (qhi : ℝ) - qlo ≤ ζ := by
  -- choose R
  set L : ℝ := Real.log (6 * (k + 1) / ζ) with hL
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 (2 * L))
  have hr1 : (1 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hr2 : 2 * L < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hrpos : (0 : ℝ) < r := by linarith
  have htail : 2 * k * Real.exp (-(r : ℝ) ^ 2 / 2) ≤ ζ / 3 := by
    have h1 : -(r : ℝ) ^ 2 / 2 ≤ -L := by nlinarith
    have h2 : Real.exp (-(r : ℝ) ^ 2 / 2) ≤ ζ / (6 * (k + 1)) := by
      calc Real.exp (-(r : ℝ) ^ 2 / 2) ≤ Real.exp (-L) := Real.exp_le_exp.mpr h1
        _ = ζ / (6 * (k + 1)) := by
          rw [Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc 2 * k * Real.exp (-(r : ℝ) ^ 2 / 2) ≤ 2 * k * (ζ / (6 * (k + 1))) := by gcongr
      _ = ζ / 3 * (k / (k + 1)) := by field_simp; ring
      _ ≤ ζ / 3 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = ζ / 3 := mul_one _
  -- choose N
  obtain ⟨N, hNgt⟩ := exists_nat_gt (3 * (Fintype.card I * (2 * r) * √(k : ℝ)) / ζ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hNgt
  have hN : 0 < N := by exact_mod_cast hNpos
  have hstripw : Fintype.card I * (2 * (r : ℝ) / N) * √(k : ℝ) ≤ ζ / 3 := by
    rw [div_lt_iff₀ hζ] at hNgt
    have e : Fintype.card I * (2 * (r : ℝ) / N) * √(k : ℝ) =
        Fintype.card I * (2 * r) * √(k : ℝ) / N := by field_simp
    rw [e, div_le_iff₀ hNpos]
    nlinarith
  have hRq : ((r : ℚ) : ℝ) = (r : ℝ) := Rat.cast_natCast r
  rw [← hRq] at htail hstripw hrpos
  obtain ⟨hA, hB, hC, hD⟩ := certified_box_approximation rows v h hv hrpos hN
  have hfin : qPlus rows v h ((r : ℚ) : ℝ) N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hC
  have hfinm : qMinus rows v h ((r : ℚ) : ℝ) N ≠ ⊤ := ne_top_of_le_ne_top hfin (hA.trans hB)
  set a : ℝ := (qMinus rows v h ((r : ℚ) : ℝ) N).toReal with ha
  set b : ℝ := (qPlus rows v h ((r : ℚ) : ℝ) N).toReal with hb
  have hab : b ≤ a + 2 * ζ / 3 := by
    have h1 : qPlus rows v h ((r : ℚ) : ℝ) N ≤ qMinus rows v h ((r : ℚ) : ℝ) N + ENNReal.ofReal (2 * ζ / 3) :=
      hD.trans (by gcongr; linarith)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinm, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add hfinm ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2
  obtain ⟨qlo, hqlo1, hqlo2⟩ := exists_rat_btwn (show a - ζ / 6 < a by linarith)
  obtain ⟨qhi, hqhi1, hqhi2⟩ := exists_rat_btwn (show b < b + ζ / 6 by linarith)
  refine ⟨r, N, qlo, qhi, by exact_mod_cast hrpos, hN, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hfinm]
    exact ENNReal.ofReal_le_ofReal hqlo2.le
  · exact hA
  · exact hB
  · rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hqhi1.le
  · linarith

end Boxes

/-! ### `v13-e-separation`: intersection beats every fixed-mixture scalar tail -/

section Separation

/-- Terminals of the separating prefix DAG: the excluded root has terminals `(out, u)`,
the retained root has terminals `(in, j, u)`, with shared binary suffix `u ∈ {±1}^M`. -/
abbrev Term (M : ℕ) := (Fin M → Bool) ⊕ (Fin M × (Fin M → Bool))

/-- The sign vector of a binary suffix. -/
def sgn {M : ℕ} (u : Fin M → Bool) (i : Fin M) : ℝ := if u i then 1 else -1

/-- The features `φ(out, u) = (0, u)`, `φ(in, j, u) = (-e_j, u) ∈ ℝ^{2M}`
(`eq:structural-risk-12`). -/
def sepφ {M : ℕ} : Term M → (Fin M ⊕ Fin M) → ℝ
  | Sum.inl u => Sum.elim (fun _ => 0) (sgn u)
  | Sum.inr (j, u) => Sum.elim (fun i => if i = j then -1 else 0) (sgn u)

/-- The structural description: retained set = all `(in, j, u)`, one cell containing all
`(out, u)`, and the `M` matching policies `(out, u) ↦ (in, j, u)` with contrast `(e_j, 0)`
and zero residual allowance. -/
noncomputable def sepPf (M : ℕ) (hM : 0 < M) : Portfolio (Term M) (Fin M ⊕ Fin M) where
  S := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  hS := ⟨Sum.inr (⟨0, hM⟩, fun _ => true), Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  K := 1
  M := fun _ => M
  cell := fun _ => Set.range Sum.inl
  y := fun _ j x => Sum.elim (fun u => Sum.inr (j, u)) Sum.inr x
  Δ := fun _ j => Sum.elim (fun i => if i = j then 1 else 0) (fun _ => 0)
  ρ := fun _ _ => 0
  screen := ∅

variable {M : ℕ}

/-- The suffix value `uᵀξ`. -/
def suf (u : Fin M → Bool) (θ : Fin M ⊕ Fin M → ℝ) : ℝ := ∑ i, sgn u i * θ (Sum.inr i)

lemma Fval_out (θ : Fin M ⊕ Fin M → ℝ) (u : Fin M → Bool) :
    Fval sepφ θ 0 (Sum.inl u) = suf u θ := by
  simp [Fval, sepφ, dotProduct, Fintype.sum_sum_type, suf]

lemma Fval_in (θ : Fin M ⊕ Fin M → ℝ) (j : Fin M) (u : Fin M → Bool) :
    Fval sepφ θ 0 (Sum.inr (j, u)) = -θ (Sum.inl j) + suf u θ := by
  simp [Fval, sepφ, dotProduct, Fintype.sum_sum_type, suf, ite_mul]

lemma sepA (hM : 0 < M) (c : Fin 1) (j : Fin M) (θ : Fin M ⊕ Fin M → ℝ) :
    (sepPf M hM).A c j θ = θ (Sum.inl j) := by
  simp [Portfolio.A, sepPf, dotProduct, Fintype.sum_sum_type, ite_mul]

lemma mem_sepS (hM : 0 < M) (x : Term M) : x ∈ (sepPf M hM).S ↔ ∃ p, x = Sum.inr p := by
  simp only [sepPf, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨p, rfl⟩

/-- The `M` matching policies are verified: the structural contract holds. -/
theorem sep_structural (hM : 0 < M) : (sepPf M hM).Structural sepφ where
  cover := by
    intro x hx
    rcases x with u | p
    · exact Or.inr ⟨(0 : Fin 1), u, rfl⟩
    · exact absurd ((mem_sepS hM _).mpr ⟨p, rfl⟩) hx
  mem := by
    intro c j x hc _
    obtain ⟨u, rfl⟩ := hc
    exact (mem_sepS hM _).mpr ⟨(j, u), rfl⟩
  contrast := by
    intro c (j : Fin M) x hc _
    obtain ⟨u, rfl⟩ := hc
    funext i
    rcases i with i | i
    · show (0 : ℝ) - (if i = j then -1 else 0) = if i = j then 1 else 0
      split_ifs <;> norm_num
    · show sgn u i - sgn u i = 0
      ring

/-- Residual zero: the residual contract holds in every environment. -/
theorem sep_residual (hM : 0 < M) (ε : ℝ) (θ : Fin M ⊕ Fin M → ℝ) :
    (sepPf M hM).ResidualOK ε sepφ θ 0 where
  resid := by intro c j x _ _; simp [sepPf]
  screen_safe := by intro x hx; exact absurd hx (by simp [sepPf])

lemma sep_H (hM : 0 < M) (ε : ℝ) :
    (sepPf M hM).H ε = {θ | ∀ j : Fin M, ε < θ (Sum.inl j)} := by
  ext θ
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h
    intro j
    have := hc j
    rwa [sepA hM c j θ] at this
  · intro h
    refine Set.mem_iUnion.mpr ⟨(0 : Fin 1), fun j => ?_⟩
    rw [sepA hM 0 j θ]
    exact h j

/-- In this construction the wrong-action event is exactly the failure intersection:
root regret exceeds `ε` iff `α_j > ε` for every `j`. -/
theorem sep_wrong_eq_H (hM : 0 < M) {ε : ℝ} (hε : 0 ≤ ε) :
    {θ : Fin M ⊕ Fin M → ℝ | (sepPf M hM).Wrong ε (Fval sepφ θ 0)} = (sepPf M hM).H ε := by
  ext θ
  constructor
  · intro hw
    exact Portfolio.wrong_imp_mem_H hε (sep_structural hM) (sep_residual hM ε θ) hw
  · intro hH
    rw [sep_H] at hH
    obtain ⟨u, -, hu⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M → Bool))
      (fun u => suf u θ) Finset.univ_nonempty
    refine ⟨Sum.inl u, ?_⟩
    rw [lt_sub_comm, Finset.sup'_lt_iff]
    intro y hy
    obtain ⟨⟨j, u'⟩, rfl⟩ := (mem_sepS hM y).mp hy
    rw [Fval_in, Fval_out]
    have h1 := hu u' (Finset.mem_univ _)
    have h2 : ε < θ (Sum.inl j) := hH j
    linarith

/-- The exact posterior probability of the failure intersection: independent coordinates
give the product `\overline\Phi(ε)^M`. -/
theorem sep_H_measure (hM : 0 < M) (ε : ℝ) :
    stdPi (Fin M ⊕ Fin M) ((sepPf M hM).H ε) = (gaussianReal 0 1 (Set.Ioi ε)) ^ M := by
  have hset : (sepPf M hM).H ε =
      Set.pi Set.univ (Sum.elim (fun _ : Fin M => Set.Ioi ε) (fun _ : Fin M => Set.univ)) := by
    rw [sep_H]
    ext θ
    simp [Set.mem_pi]
  rw [hset, Measure.pi_pi, Fintype.prod_sum_type]
  simp

/-- Every fixed-mixture Gaussian tail from the `M` policies is at least `\overline\Phi(1)`
when `ε² M ≤ 1`. -/
theorem sep_mixture_tail (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) (hεM : ε ^ 2 * M ≤ 1)
    {p : Fin M → ℝ} (hp1 : ∑ j, p j = 1) :
    ENNReal.ofReal (Phibar 1) ≤
      stdPi (Fin M ⊕ Fin M) ((sepPf M hM).Hmix ε (0 : Fin 1) p) := by
  set w : Fin M ⊕ Fin M → ℝ := Sum.elim p (fun _ => 0) with hw
  have hset : (sepPf M hM).Hmix ε (0 : Fin 1) p =
      (fun θ : Fin M ⊕ Fin M → ℝ => ∑ x, w x * θ x) ⁻¹' Set.Ioi ε := by
    ext θ
    show ε < ∑ j : Fin M, p j * (sepPf M hM).A (0 : Fin 1) j θ ↔ ε < ∑ x, w x * θ x
    have : ∀ j : Fin M, (sepPf M hM).A (0 : Fin 1) j θ = θ (Sum.inl j) :=
      fun j => sepA hM 0 j θ
    simp [this, hw, Fintype.sum_sum_type]
  have hmeas : Measurable fun θ : Fin M ⊕ Fin M → ℝ => ∑ x, w x * θ x := by fun_prop
  have hs2 : ∑ x, w x ^ 2 = ∑ j, p j ^ 2 := by simp [hw, Fintype.sum_sum_type]
  have hcs : (1 : ℝ) ≤ M * ∑ j, p j ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M))) (f := p)
    simp only [Finset.card_univ, Fintype.card_fin, hp1] at h
    simpa using h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : 0 < ∑ j, p j ^ 2 := by
    by_contra hcon
    have : (M : ℝ) * ∑ j, p j ^ 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMr.le (not_lt.mp hcon)
    linarith
  have hnn : (∑ j, p j ^ 2).toNNReal ≠ 0 := by
    simpa [Real.toNNReal_eq_zero, not_le] using hpos
  rw [hset, ← Measure.map_apply hmeas measurableSet_Ioi, map_dot_stdPi, hs2,
    gaussianReal_Ioi 0 hnn ε]
  apply ENNReal.ofReal_le_ofReal
  apply Phibar_anti
  rw [Real.coe_toNNReal _ hpos.le, sub_zero, div_le_one (Real.sqrt_pos.mpr hpos),
    Real.le_sqrt' hε]
  have h1 : ε ^ 2 * M ≤ (∑ j, p j ^ 2) * M := by linarith [mul_comm (M : ℝ) (∑ j, p j ^ 2)]
  exact le_of_mul_le_mul_right h1 hMr

/-- **Intersection beats every fixed-mixture scalar tail (Proposition `v13-e-separation`).**
For every integer `q ≥ 2`, with `M = q²` and `ε = 1/q`, the two-root additive prefix DAG
with terminals `Term M` (`2^M` excluded suffix outcomes), features `sepφ`, the `M` verified
retained matching policies of `sepPf`, zero residual and exact posterior
`θ ~ N(0, I_{2M})` satisfies:

* the structural and residual contracts hold, and the wrong-root event is exactly the
  failure intersection `H`;
* `P(root regret > ε) = \overline\Phi(1/q)^M ≤ 2^{-M} ≤ 1/16` (`eq:structural-risk-11`);
* every fixed-mixture Gaussian tail from these policies is at least
  `\overline\Phi(1) > 1/10`;
* hence the intersection certificate certifies risk tolerance `δ = 1/10` and no
  single-mixture tail certificate does. -/
theorem v13e_separation (q : ℕ) (hq : 2 ≤ q) (hM : 0 < q ^ 2) :
    Fintype.card (Fin (q ^ 2) → Bool) = 2 ^ (q ^ 2) ∧
    (sepPf (q ^ 2) hM).Structural sepφ ∧
    (∀ θ, (sepPf (q ^ 2) hM).ResidualOK (1 / (q : ℝ)) sepφ θ 0) ∧
    {θ : Fin (q ^ 2) ⊕ Fin (q ^ 2) → ℝ |
        (sepPf (q ^ 2) hM).Wrong (1 / (q : ℝ)) (Fval sepφ θ 0)} = (sepPf (q ^ 2) hM).H (1 / q) ∧
    (stdPi (Fin (q ^ 2) ⊕ Fin (q ^ 2))).real
        {θ | (sepPf (q ^ 2) hM).Wrong (1 / (q : ℝ)) (Fval sepφ θ 0)} =
      Phibar (1 / q) ^ (q ^ 2) ∧
    Phibar (1 / q) ^ (q ^ 2) ≤ (1 / 2 : ℝ) ^ (q ^ 2) ∧ (1 / 2 : ℝ) ^ (q ^ 2) ≤ 1 / 16 ∧
    (∀ p : Fin (q ^ 2) → ℝ, (∀ j, 0 ≤ p j) → ∑ j, p j = 1 →
      Phibar 1 ≤ (stdPi (Fin (q ^ 2) ⊕ Fin (q ^ 2))).real
        ((sepPf (q ^ 2) hM).Hmix (1 / q) (0 : Fin 1) p)) ∧
    (1 / 10 : ℝ) < Phibar 1 ∧
    (stdPi (Fin (q ^ 2) ⊕ Fin (q ^ 2))).real ((sepPf (q ^ 2) hM).H (1 / q)) ≤ 1 / 10 ∧
    (∀ p : Fin (q ^ 2) → ℝ, (∀ j, 0 ≤ p j) → ∑ j, p j = 1 →
      (1 / 10 : ℝ) < (stdPi (Fin (q ^ 2) ⊕ Fin (q ^ 2))).real
        ((sepPf (q ^ 2) hM).Hmix (1 / q) (0 : Fin 1) p)) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hε : (0 : ℝ) < 1 / q := by positivity
  have hεM : (1 / (q : ℝ)) ^ 2 * ((q ^ 2 : ℕ) : ℝ) ≤ 1 := by
    push_cast
    have : (q : ℝ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  have hreal : (stdPi (Fin (q ^ 2) ⊕ Fin (q ^ 2))).real ((sepPf (q ^ 2) hM).H (1 / q)) =
      Phibar (1 / q) ^ (q ^ 2) := by
    unfold Measure.real
    rw [sep_H_measure, ENNReal.toReal_pow]
    rfl
  have hhalf : Phibar (1 / q) ^ (q ^ 2) ≤ (1 / 2 : ℝ) ^ (q ^ 2) := by
    have h1 : Phibar (1 / q) ≤ 1 / 2 := by
      rw [← Phibar_zero]; exact Phibar_anti hε.le
    exact pow_le_pow_left₀ (Phibar_nonneg _) h1 _
  have h16 : (1 / 2 : ℝ) ^ (q ^ 2) ≤ 1 / 16 := by
    have h4 : 4 ≤ q ^ 2 := by nlinarith
    calc (1 / 2 : ℝ) ^ (q ^ 2) ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
      _ = 1 / 16 := by norm_num
  have hmix : ∀ p : Fin (q ^ 2) → ℝ, (∀ j, 0 ≤ p j) → ∑ j, p j = 1 →
      Phibar 1 ≤ (stdPi (Fin (q ^ 2) ⊕ Fin (q ^ 2))).real
        ((sepPf (q ^ 2) hM).Hmix (1 / q) (0 : Fin 1) p) := by
    intro p _ hp1
    have h := sep_mixture_tail hM hε hεM hp1
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h
  refine ⟨by simp, sep_structural hM, fun θ => sep_residual hM _ θ, sep_wrong_eq_H hM hε.le,
    ?_, hhalf, h16, hmix, Phibar_one_gt, ?_, ?_⟩
  · rw [sep_wrong_eq_H hM hε.le, hreal]
  · rw [hreal]; linarith [show (1 / 16 : ℝ) ≤ 1 / 10 by norm_num]
  · intro p hp hp1
    exact lt_of_lt_of_le Phibar_one_gt (hmix p hp hp1)

end Separation

/-! ### `prop:factor-conditional`: common-factor structural risk -/

section FactorConditional

/-- The clause event `{x : x_i > t_{ci} for all i ∈ I_c}`; a clause with no conditions is
the whole space. -/
def clauseSet {I C : Type*} (rows : C → Finset I) (t : C → I → ℝ) (c : C) : Set (I → ℝ) :=
  {x | ∀ i ∈ rows c, t c i < x i}

/-- The failure event `H = ⋃_c {X_i > t_{ci} ∀ i ∈ I_c}`; no clauses gives the empty
event. -/
def clauseUnion {I C : Type*} (rows : C → Finset I) (t : C → I → ℝ) : Set (I → ℝ) :=
  ⋃ c, clauseSet rows t c

lemma measurableSet_clauseSet {I C : Type*} [Finite I] (rows : C → Finset I) (t : C → I → ℝ)
    (c : C) : MeasurableSet (clauseSet rows t c) := by
  have : clauseSet rows t c = ⋂ i ∈ rows c, {x : I → ℝ | t c i < x i} := by
    ext x; simp [clauseSet]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_lt measurable_const (measurable_pi_apply i)

variable {r : ℕ} {I C : Type*} [Fintype I]

/-- The factor probability space: `Z ~ N(0, I_r)` and independent standard normal row
noises `E_i`, independent of `Z`. -/
noncomputable abbrev factorP (r : ℕ) (I : Type*) [Fintype I] :
    Measure ((Fin r → ℝ) × (I → ℝ)) :=
  (stdPi (Fin r)).prod (stdPi I)

/-- The factor representation `X_i = μ_i + a_iᵀ Z + s_i E_i`. -/
def factorX (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (ω : (Fin r → ℝ) × (I → ℝ)) (i : I) :
    ℝ :=
  μ i + a i ⬝ᵥ ω.1 + s i * ω.2 i

/-- The conditional row probability `p_{ci}(z) = P(μ_i + a_iᵀ z + s_i E_i > t_{ci})`. -/
noncomputable def rowProb (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (t : C → I → ℝ) (c : C)
    (i : I) (z : Fin r → ℝ) : ℝ≥0∞ :=
  gaussianReal 0 1 {e : ℝ | t c i < μ i + a i ⬝ᵥ z + s i * e}

/-- The conditional clause probability `P_c(z) = ∏_{i ∈ I_c} p_{ci}(z)`. -/
noncomputable def cellProb (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (rows : C → Finset I)
    (t : C → I → ℝ) (c : C) (z : Fin r → ℝ) : ℝ≥0∞ :=
  ∏ i ∈ rows c, rowProb μ a s t c i z

/-- `Q = E[min(1, ∑_c P_c(Z))]`. -/
noncomputable def factorQ [Fintype C] (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ)
    (rows : C → Finset I) (t : C → I → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, min 1 (∑ c, cellProb μ a s rows t c z) ∂stdPi (Fin r)

omit [Fintype I] in
/-- `p_{ci}(z) = \overline\Phi((t_{ci} - μ_i - a_iᵀ z) / s_i)` for a positive-noise row. -/
theorem rowProb_of_pos (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (t : C → I → ℝ) (c : C)
    (i : I) (z : Fin r → ℝ) (hs : 0 < s i) :
    rowProb μ a s t c i z = ENNReal.ofReal (Phibar ((t c i - μ i - a i ⬝ᵥ z) / s i)) := by
  unfold rowProb
  rw [ofReal_Phibar]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> nlinarith

omit [Fintype I] in
/-- For a zero-noise row `p_{ci}(z)` is the strict deterministic indicator. -/
theorem rowProb_of_zero (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (t : C → I → ℝ) (c : C)
    (i : I) (z : Fin r → ℝ) (hs : s i = 0) :
    rowProb μ a s t c i z = if t c i < μ i + a i ⬝ᵥ z then 1 else 0 := by
  unfold rowProb
  by_cases h : t c i < μ i + a i ⬝ᵥ z <;> simp [hs, h]

omit [Fintype I] in
lemma measurable_factorX (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) :
    Measurable (factorX μ a s) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold factorX dotProduct
  fun_prop

/-- Conditional on `Z = z` distinct row noises are independent: the conditional clause
probability is the product. -/
lemma section_clause (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (rows : C → Finset I)
    (t : C → I → ℝ) (c : C) (z : Fin r → ℝ) :
    stdPi I (Prod.mk z ⁻¹' (factorX μ a s ⁻¹' clauseSet rows t c)) =
      cellProb μ a s rows t c z := by
  classical
  have hset : Prod.mk z ⁻¹' (factorX μ a s ⁻¹' clauseSet rows t c) =
      Set.pi Set.univ (fun i => if i ∈ rows c then
        {e : ℝ | t c i < μ i + a i ⬝ᵥ z + s i * e} else Set.univ) := by
    ext e
    simp only [Set.mem_preimage, clauseSet, Set.mem_ofPred_eq, factorX, Set.mem_pi,
      Set.mem_univ, forall_const]
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi
      have := h i
      simp only [hi, ↓reduceIte] at this
      exact this
  rw [hset, Measure.pi_pi]
  have : ∀ i, gaussianReal 0 1 (if i ∈ rows c then
      {e : ℝ | t c i < μ i + a i ⬝ᵥ z + s i * e} else Set.univ) =
      if i ∈ rows c then rowProb μ a s t c i z else 1 := by
    intro i
    split_ifs
    · rfl
    · exact measure_univ
  simp_rw [this]
  exact Fintype.prod_ite_mem (rows c) _

variable [Fintype C]

/-- **Common-factor structural risk (Proposition `prop:factor-conditional`).**  With
`X_i = μ_i + a_iᵀ Z + s_i E_i` (`Z ~ N(0, I_r)`, `E` independent standard normals,
`s_i ≥ 0` or of any sign), `P_c(z) = ∏_{i ∈ I_c} p_{ci}(z)` and
`Q = E[min(1, ∑_c P_c(Z))]`:
`P(X ∈ H) ≤ Q ≤ min(1, ∑_c P(H_c))`, and `P(H_c) = E[P_c(Z)]` for every clause.  Common
factors and repeated rows are shared across clauses; no cell independence is used. -/
theorem factor_conditional (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (rows : C → Finset I)
    (t : C → I → ℝ) :
    factorP r I (factorX μ a s ⁻¹' clauseUnion rows t) ≤ factorQ μ a s rows t ∧
      factorQ μ a s rows t ≤
        min 1 (∑ c, factorP r I (factorX μ a s ⁻¹' clauseSet rows t c)) ∧
      ∀ c, factorP r I (factorX μ a s ⁻¹' clauseSet rows t c) =
        ∫⁻ z, cellProb μ a s rows t c z ∂stdPi (Fin r) := by
  have hX := measurable_factorX μ a s
  have hcellm : ∀ c, MeasurableSet (factorX μ a s ⁻¹' clauseSet rows t c) := fun c =>
    hX (measurableSet_clauseSet rows t c)
  have hcell : ∀ c, factorP r I (factorX μ a s ⁻¹' clauseSet rows t c) =
      ∫⁻ z, cellProb μ a s rows t c z ∂stdPi (Fin r) := by
    intro c
    rw [Measure.prod_apply (hcellm c)]
    exact lintegral_congr fun z => section_clause μ a s rows t c z
  have hmeasCell : ∀ c, Measurable fun z => cellProb μ a s rows t c z := by
    intro c
    have h := measurable_measure_prodMk_left (ν := stdPi I) (hcellm c)
    have he : (fun z => cellProb μ a s rows t c z) =
        fun z => stdPi I (Prod.mk z ⁻¹' (factorX μ a s ⁻¹' clauseSet rows t c)) :=
      funext fun z => (section_clause μ a s rows t c z).symm
    rw [he]; exact h
  refine ⟨?_, le_min ?_ ?_, hcell⟩
  · have hU : MeasurableSet (factorX μ a s ⁻¹' clauseUnion rows t) :=
      hX (MeasurableSet.iUnion fun c => measurableSet_clauseSet rows t c)
    rw [Measure.prod_apply hU]
    refine lintegral_mono fun z => le_min prob_le_one ?_
    have hsub : Prod.mk z ⁻¹' (factorX μ a s ⁻¹' clauseUnion rows t) =
        ⋃ c, Prod.mk z ⁻¹' (factorX μ a s ⁻¹' clauseSet rows t c) := by
      simp [clauseUnion, Set.preimage_iUnion]
    rw [hsub]
    refine (measure_iUnion_fintype_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun c _ => section_clause μ a s rows t c z
  · calc factorQ μ a s rows t ≤ ∫⁻ _z, 1 ∂stdPi (Fin r) :=
          lintegral_mono fun z => min_le_left _ _
      _ = 1 := by simp
  · calc factorQ μ a s rows t ≤ ∫⁻ z, ∑ c, cellProb μ a s rows t c z ∂stdPi (Fin r) :=
          lintegral_mono fun z => min_le_right _ _
      _ = ∑ c, ∫⁻ z, cellProb μ a s rows t c z ∂stdPi (Fin r) :=
          lintegral_finsetSum _ fun c _ => hmeasCell c
      _ = _ := Finset.sum_congr rfl fun c _ => (hcell c).symm

/-- **`prop:factor-conditional`, one clause.**  For a single clause the first inequality is
an equality: `P(X ∈ H) = Q`. -/
theorem factor_conditional_single [Unique C] (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ)
    (rows : C → Finset I) (t : C → I → ℝ) :
    factorP r I (factorX μ a s ⁻¹' clauseUnion rows t) = factorQ μ a s rows t := by
  have hU : clauseUnion rows t = clauseSet rows t default := by
    ext x
    simp only [clauseUnion, Set.mem_iUnion]
    exact ⟨fun ⟨c, hc⟩ => by rwa [Unique.eq_default c] at hc, fun h => ⟨default, h⟩⟩
  rw [hU, (factor_conditional μ a s rows t).2.2 default]
  unfold factorQ
  refine lintegral_congr fun z => ?_
  rw [Fintype.sum_unique, min_eq_right]
  rw [← section_clause]
  exact prob_le_one

end FactorConditional

/-! ### `prop:factor-coupling`: verified one-sided Gaussian transfer -/

section FactorCoupling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {I C : Type*} [Fintype I]

/-- Core of `prop:factor-coupling`: on `X_i - Y_i ≤ b_i` for all rows, `X ∈ H` implies
`Y ∈ H̃_b` (thresholds lowered by `b_i`), hence
`P(X ∈ H) ≤ ∑_i P(X_i - Y_i > b_i) + P(Y ∈ H̃_b)`, once per canonical row.  No
independence of row errors is used. -/
theorem coupling_transfer (X Y : Ω → I → ℝ) (rows : C → Finset I) (t : C → I → ℝ)
    (b : I → ℝ) :
    P (X ⁻¹' clauseUnion rows t) ≤
      ∑ i, P {ω | b i < X ω i - Y ω i} +
        P (Y ⁻¹' clauseUnion rows (fun c i => t c i - b i)) := by
  have hsub : X ⁻¹' clauseUnion rows t ⊆
      (⋃ i, {ω | b i < X ω i - Y ω i}) ∪ Y ⁻¹' clauseUnion rows (fun c i => t c i - b i) := by
    intro ω hω
    by_cases hex : ∃ i, b i < X ω i - Y ω i
    · obtain ⟨i, hi⟩ := hex
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
    · push Not at hex
      right
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hω
      refine Set.mem_iUnion.mpr ⟨c, fun i hi => ?_⟩
      have h1 := hc i hi
      have h2 := hex i
      linarith
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_iUnion_fintype_le _ _) le_rfl))

/-- The coupling error `e_i = P(X_i - Y_i > b_i)` of a row whose difference is
`N(d_i, v_i)`: `\overline\Phi((b_i - d_i)/√v_i)` when `v_i > 0`, and the indicator
`1{d_i > b_i}` otherwise. -/
theorem coupling_error {D : Ω → ℝ} {d : ℝ} {v : ℝ≥0} (hlaw : HasLaw D (gaussianReal d v) P)
    (b : ℝ) :
    P {ω | b < D ω} =
      if v = 0 then (if b < d then 1 else 0) else ENNReal.ofReal (Phibar ((b - d) / √(v : ℝ))) := by
  have h1 : P {ω | b < D ω} = gaussianReal d v (Set.Ioi b) := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi]
    rfl
  rw [h1]
  split_ifs with hv h
  · rw [hv, gaussianReal_zero_var, Measure.dirac_apply' _ measurableSet_Ioi]
    simp [h]
  · rw [hv, gaussianReal_zero_var, Measure.dirac_apply' _ measurableSet_Ioi]
    simp [h]
  · exact gaussianReal_Ioi d hv b

/-- **Verified one-sided Gaussian transfer (Proposition `prop:factor-coupling`),
`eq:coupled-risk`.**  If the root risk satisfies `q ≤ min{1, η + P(X ∈ H)}`, the row
differences `X_i - Y_i` are `N(d_i, v_i)` (as they are under a joint Gaussian coupling),
`e_i` are the one-sided difference tails, `ē ≥ min(1, ∑_i e_i)` and
`Q̄_b ≥ P(Y ∈ H̃_b)`, then `q ≤ min{1, η + ē + Q̄_b}`. -/
theorem factor_coupling [IsProbabilityMeasure P] (X Y : Ω → I → ℝ) (rows : C → Finset I)
    (t : C → I → ℝ) (b d : I → ℝ) (v : I → ℝ≥0)
    (hlaw : ∀ i, HasLaw (fun ω => X ω i - Y ω i) (gaussianReal (d i) (v i)) P)
    {q η ebar Qbar : ℝ≥0∞} (hq : q ≤ min 1 (η + P (X ⁻¹' clauseUnion rows t)))
    (he : min 1 (∑ i, if v i = 0 then (if b i < d i then (1 : ℝ≥0∞) else 0)
      else ENNReal.ofReal (Phibar ((b i - d i) / √(v i : ℝ)))) ≤ ebar)
    (hQ : P (Y ⁻¹' clauseUnion rows (fun c i => t c i - b i)) ≤ Qbar) :
    q ≤ min 1 (η + ebar + Qbar) := by
  refine le_min (hq.trans (min_le_left _ _)) ?_
  have hsum : (∑ i, if v i = 0 then (if b i < d i then (1 : ℝ≥0∞) else 0)
      else ENNReal.ofReal (Phibar ((b i - d i) / √(v i : ℝ)))) =
      ∑ i, P {ω | b i < X ω i - Y ω i} :=
    Finset.sum_congr rfl fun i _ => (coupling_error (hlaw i) (b i)).symm
  rw [hsum] at he
  have h1 := coupling_transfer (P := P) X Y rows t b
  have h2 : P (X ⁻¹' clauseUnion rows t) ≤ ebar + Qbar := by
    have h3 : P (X ⁻¹' clauseUnion rows t) ≤
        min 1 (∑ i, P {ω | b i < X ω i - Y ω i}) +
          P (Y ⁻¹' clauseUnion rows (fun c i => t c i - b i)) := by
      rcases le_total (1 : ℝ≥0∞) (∑ i, P {ω | b i < X ω i - Y ω i}) with h | h
      · rw [min_eq_left h]
        exact prob_le_one.trans le_self_add
      · rw [min_eq_right h]; exact h1
    exact h3.trans (add_le_add he hQ)
  calc q ≤ η + P (X ⁻¹' clauseUnion rows t) := hq.trans (min_le_right _ _)
    _ ≤ η + (ebar + Qbar) := by gcongr
    _ = η + ebar + Qbar := (add_assoc _ _ _).symm

end FactorCoupling

/-! ### `prop:structural-intersection-risk` -/

section StructuralIntersectionRisk

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω}

/-- An orthant exceedance event is contained in every fixed-mixture half-space. -/
lemma orthant_le_mixture {J : Type*} (S : Finset J) (f : J → Ω → ℝ) (c : ℝ) {p : J → ℝ}
    (hp : ∀ j ∈ S, 0 ≤ p j) (hp1 : ∑ j ∈ S, p j = 1) :
    ν {ω | ∀ j ∈ S, c < f j ω} ≤ ν {ω | c < ∑ j ∈ S, p j * f j ω} := by
  refine measure_mono fun ω hω => ?_
  show c < ∑ j ∈ S, p j * f j ω
  have hex : ∃ j ∈ S, 0 < p j := by
    by_contra hcon
    push Not at hcon
    have : ∑ j ∈ S, p j = 0 := Finset.sum_eq_zero fun j hj => le_antisymm (hcon j hj) (hp j hj)
    linarith
  obtain ⟨j0, hj0, hpos⟩ := hex
  have h1 : ∑ j ∈ S, p j * c < ∑ j ∈ S, p j * f j ω :=
    Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hω j hj).le (hp j hj))
      ⟨j0, hj0, mul_lt_mul_of_pos_left (hω j0 hj0) hpos⟩
  rwa [← Finset.sum_mul, hp1, one_mul] at h1

/-- The homogeneous scalar-mixture tail `q_QP = inf_{p ∈ Δ_S} P(pᵀ G_S θ > c)`. -/
noncomputable def qQP {J : Type*} (ν : Measure Ω) (S : Finset J) (f : J → Ω → ℝ) (c : ℝ) :
    ℝ≥0∞ :=
  ⨅ p ∈ {p : J → ℝ | (∀ j ∈ S, 0 ≤ p j) ∧ ∑ j ∈ S, p j = 1},
    ν {ω | c < ∑ j ∈ S, p j * f j ω}

lemma orthant_le_min {J : Type*} (S : Finset J) (f : J → Ω → ℝ) (c : ℝ) :
    ν {ω | ∀ j ∈ S, c < f j ω} ≤ min (qQP ν S f c) (ν {ω | ∀ j ∈ S, c < f j ω}) :=
  le_min (le_iInf₂ fun _ hp => orthant_le_mixture S f c hp.1 hp.2) le_rfl

variable {Z ι : Type*} [Fintype ι]

/-- **`prop:structural-intersection-risk` (1), symbolic exchange intersection,
`eq:struct-inter-bound`.**  `θ` has the posterior law under `ν`.  The completions of the
excluded cell are `Lmain ∪ Lw`; each of the exchange maps `e j` sends every completion of
`Lmain` outside `L(a)` to a retained completion in `L(a)` at constant contrast row `g j`;
the wrong-variant completions `Lw` fail with probability at most `p_wrong`.  Then for
every subset `S` of the rows the cell failure probability is at most
`p_wrong + min{q_QP(G_S, ε), P(G_S θ > ε 1)}`. -/
theorem exchange_intersection_bound {J : Type*} (θ : Ω → ι → ℝ) (φ : Z → ι → ℝ)
    (La : Finset Z) (hLa : La.Nonempty) (Lmain Lw : Set Z) (g : J → ι → ℝ) (e : J → Z → Z)
    (hmem : ∀ j, ∀ z ∈ Lmain, z ∉ La → e j z ∈ La)
    (hcon : ∀ j, ∀ z ∈ Lmain, z ∉ La → φ z - φ (e j z) = g j) {ε : ℝ} (hε : 0 ≤ ε)
    {pw : ℝ≥0∞}
    (hpw : ν {ω | ∃ z ∈ Lw, ε < φ z ⬝ᵥ θ ω - La.sup' hLa (fun y => φ y ⬝ᵥ θ ω)} ≤ pw)
    (S : Finset J) :
    ν {ω | ∃ z ∈ Lmain ∪ Lw, ε < φ z ⬝ᵥ θ ω - La.sup' hLa (fun y => φ y ⬝ᵥ θ ω)} ≤
      pw + min (qQP ν S (fun j ω => g j ⬝ᵥ θ ω) ε) (ν {ω | ∀ j ∈ S, ε < g j ⬝ᵥ θ ω}) := by
  have hsub : {ω | ∃ z ∈ Lmain ∪ Lw, ε < φ z ⬝ᵥ θ ω - La.sup' hLa (fun y => φ y ⬝ᵥ θ ω)} ⊆
      {ω | ∃ z ∈ Lw, ε < φ z ⬝ᵥ θ ω - La.sup' hLa (fun y => φ y ⬝ᵥ θ ω)} ∪
        {ω | ∀ j ∈ S, ε < g j ⬝ᵥ θ ω} := by
    rintro ω ⟨z, hz, hgap⟩
    rcases hz with hz | hz
    · right
      intro j _
      have hzL : z ∉ La := by
        intro hmem'
        have := Finset.le_sup' (fun y => φ y ⬝ᵥ θ ω) hmem'
        linarith
      have hy : φ (e j z) ⬝ᵥ θ ω ≤ La.sup' hLa (fun y => φ y ⬝ᵥ θ ω) :=
        Finset.le_sup' (fun y => φ y ⬝ᵥ θ ω) (hmem j z hz hzL)
      have hΔ : g j ⬝ᵥ θ ω = φ z ⬝ᵥ θ ω - φ (e j z) ⬝ᵥ θ ω := by
        rw [← hcon j z hz hzL, sub_dotProduct]
      rw [hΔ]
      linarith
    · exact Or.inl ⟨z, hz, hgap⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hpw (orthant_le_min S _ ε)))

/-- **`prop:structural-intersection-risk` (2), general materialized-witness
intersection.**  `c_P` is the accumulated prefix feature, `s̄` a deterministic bound on the
remaining completion bonus valid on an event `B` with `P(Bᶜ) ≤ α_sl`, and `W ⊆ L(a)` a
finite set of materialized retained witnesses with rows `c_P - φ(y)`.  Then the cell risk
is at most `α_sl + min{q_QP(G_W, ε - s̄), P(G_W θ > (ε - s̄) 1)}`. -/
theorem witness_intersection_bound (θ : Ω → ι → ℝ) (φ : Z → ι → ℝ) (La : Finset Z)
    (hLa : La.Nonempty) (LP : Set Z) (cP : ι → ℝ) (sbar : ℝ) (B : Set Ω)
    (hB : ∀ ω ∈ B, ∀ z ∈ LP, φ z ⬝ᵥ θ ω ≤ cP ⬝ᵥ θ ω + sbar) {α : ℝ≥0∞} (hα : ν Bᶜ ≤ α)
    (W : Finset Z) (hW : W ⊆ La) (ε : ℝ) :
    ν {ω | ∃ z ∈ LP, ε < φ z ⬝ᵥ θ ω - La.sup' hLa (fun y => φ y ⬝ᵥ θ ω)} ≤
      α + min (qQP ν W (fun y ω => (cP - φ y) ⬝ᵥ θ ω) (ε - sbar))
        (ν {ω | ∀ y ∈ W, ε - sbar < (cP - φ y) ⬝ᵥ θ ω}) := by
  have hsub : {ω | ∃ z ∈ LP, ε < φ z ⬝ᵥ θ ω - La.sup' hLa (fun y => φ y ⬝ᵥ θ ω)} ⊆
      Bᶜ ∪ {ω | ∀ y ∈ W, ε - sbar < (cP - φ y) ⬝ᵥ θ ω} := by
    rintro ω ⟨z, hz, hgap⟩
    by_cases hω : ω ∈ B
    · right
      intro y hy
      have h1 := hB ω hω z hz
      have h2 : φ y ⬝ᵥ θ ω ≤ La.sup' hLa (fun y => φ y ⬝ᵥ θ ω) :=
        Finset.le_sup' (fun y => φ y ⬝ᵥ θ ω) (hW hy)
      rw [sub_dotProduct]
      linarith
    · exact Or.inl hω
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hα (orthant_le_min W _ (ε - sbar))))

/-- **`prop:structural-intersection-risk` (3), safe numerical direction.**  Validated
upper enclosures `ub P` of the cell probabilities may be summed over the excluded cover,
clipped at one and charged the structural failure probability `η`; and a partial
nonnegative sum exceeding `δ` already rejects the proposed certificate. -/
theorem safe_numerical_direction [IsProbabilityMeasure ν] {B : Type*} [Fintype B]
    (Wrong G : Set Ω) (Fail : B → Set Ω) (hcov : Wrong ∩ G ⊆ ⋃ P, Fail P) {η : ℝ≥0∞}
    (hη : ν Gᶜ ≤ η) (ub : B → ℝ≥0∞) (hub : ∀ P, ν (Fail P) ≤ ub P) :
    ν Wrong ≤ min 1 (η + ∑ P, ub P) ∧
      ∀ (T : Finset B) (δ : ℝ≥0∞), δ < ∑ P ∈ T, ub P → δ < η + ∑ P, ub P := by
  refine ⟨le_min prob_le_one ?_, fun T δ h => ?_⟩
  · have hsub : Wrong ⊆ Gᶜ ∪ ⋃ P, Fail P := by
      intro ω hω
      by_cases hg : ω ∈ G
      · exact Or.inr (hcov ⟨hω, hg⟩)
      · exact Or.inl hg
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add hη ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun P _ => hub P))))
  · exact lt_of_lt_of_le h
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ T)).trans le_add_self)

end StructuralIntersectionRisk

/-! ### Joint Gaussian laws for `prop:factor-conditional` and `prop:factor-coupling` -/

section JointGaussian

open scoped RealInnerProductSpace
open Matrix

/-- The law of a linear functional of a multivariate Gaussian `N(m, S)`:
`⟨x, V⟩ ~ N(⟨x, m⟩, xᵀ S x)`. -/
theorem map_inner_multivariateGaussian {J : Type*} [Fintype J] [DecidableEq J]
    (m : EuclideanSpace ℝ J) {S : Matrix J J ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ J) :
    (multivariateGaussian m S).map (fun ω => ⟪x, ω⟫) =
      gaussianReal ⟪x, m⟫ (x.ofLp ⬝ᵥ S *ᵥ x.ofLp).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian m S) (innerSL ℝ x)
  have hfun : (fun ω : EuclideanSpace ℝ J => ⟪x, ω⟫) = ⇑(innerSL ℝ x) := by
    ext ω; simp [innerSL_apply_apply]
  rw [hfun, h]
  congr 1
  · rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
    simp [innerSL_apply_apply]
  · congr 1
    have hv : Var[⇑(innerSL ℝ x); multivariateGaussian m S] =
        cov[fun u => ⟪x, u⟫, fun u => ⟪x, u⟫; multivariateGaussian m S] := by
      rw [covariance_self (by fun_prop)]
      rfl
    rw [hv, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {I C : Type*} [Fintype I]

/-- Under a joint Gaussian coupling of `(X, Y)` with means `(μ, μ̃)` and block covariance
`[[C, K₀], [K₀ᵀ, C̃]] ⪰ 0`, each row difference `X_i - Y_i` is
`N(d_i, v_i)` with `d_i = μ_i - μ̃_i` and `v_i = C_ii + C̃_ii - 2 (K₀)_ii`. -/
theorem coupling_row_law [DecidableEq I] (X Y : Ω → I → ℝ) (μ μt : I → ℝ)
    (Cm Ct K0 : Matrix I I ℝ) (hS : (Matrix.fromBlocks Cm K0 K0.transpose Ct).PosSemidef)
    (hlaw : HasLaw (fun ω => WithLp.toLp 2 (Sum.elim (X ω) (Y ω)))
      (multivariateGaussian (WithLp.toLp 2 (Sum.elim μ μt))
        (Matrix.fromBlocks Cm K0 K0.transpose Ct)) P) (i : I) :
    HasLaw (fun ω => X ω i - Y ω i)
      (gaussianReal (μ i - μt i) (Cm i i + Ct i i - 2 * K0 i i).toNNReal) P := by
  set x : EuclideanSpace ℝ (I ⊕ I) :=
    WithLp.toLp 2 (Pi.single (Sum.inl i) 1 - Pi.single (Sum.inr i) 1) with hx
  have hinner : ∀ w : I ⊕ I → ℝ, ⟪x, (WithLp.toLp 2 w : EuclideanSpace ℝ (I ⊕ I))⟫ =
      w (Sum.inl i) - w (Sum.inr i) := by
    intro w
    simp [hx, PiLp.inner_apply, mul_sub, mul_ite, Finset.sum_sub_distrib]
  have hfun : (fun ω => X ω i - Y ω i) =
      (fun v : EuclideanSpace ℝ (I ⊕ I) => ⟪x, v⟫) ∘
        (fun ω => WithLp.toLp 2 (Sum.elim (X ω) (Y ω))) := by
    funext ω
    simp [hinner]
  have hquad : x.ofLp ⬝ᵥ (Matrix.fromBlocks Cm K0 K0.transpose Ct) *ᵥ x.ofLp =
      Cm i i + Ct i i - 2 * K0 i i := by
    simp [hx, dotProduct, Matrix.mulVec, mul_sub, sub_mul, mul_ite, ite_mul,
      Finset.sum_sub_distrib]
    ring
  have hmean : ⟪x, (WithLp.toLp 2 (Sum.elim μ μt) : EuclideanSpace ℝ (I ⊕ I))⟫ =
      μ i - μt i := by
    rw [hinner]; rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (Measurable.aemeasurable (by fun_prop)).comp_aemeasurable hlaw.aemeasurable
  · rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (Measurable.aemeasurable (by fun_prop))
      hlaw.aemeasurable, hlaw.map_eq, map_inner_multivariateGaussian _ hS, hquad, hmean]

/-- **Verified one-sided Gaussian transfer (`prop:factor-coupling`) for a verified joint
Gaussian coupling.**  `(X, Y)` is jointly Gaussian with means `(μ, μ̃)` and positive
semidefinite block covariance `[[C, K₀], [K₀ᵀ, C̃]]`; `d_i = μ_i - μ̃_i`,
`v_i = C_ii + C̃_ii - 2 (K₀)_ii`, `e_i = \overline\Phi((b_i - d_i)/√v_i)` if `v_i > 0` and
`1{d_i > b_i}` otherwise.  If `q ≤ min{1, η + P(X ∈ H)}`, `ē ≥ min(1, ∑_i e_i)` and
`Q̄_b ≥ P(Y ∈ H̃_b)`, then `q ≤ min{1, η + ē + Q̄_b}` (`eq:coupled-risk`). -/
theorem factor_coupling_gaussian [IsProbabilityMeasure P] [DecidableEq I] (X Y : Ω → I → ℝ)
    (μ μt : I → ℝ) (Cm Ct K0 : Matrix I I ℝ)
    (hS : (Matrix.fromBlocks Cm K0 K0.transpose Ct).PosSemidef)
    (hlaw : HasLaw (fun ω => WithLp.toLp 2 (Sum.elim (X ω) (Y ω)))
      (multivariateGaussian (WithLp.toLp 2 (Sum.elim μ μt))
        (Matrix.fromBlocks Cm K0 K0.transpose Ct)) P)
    (rows : C → Finset I) (t : C → I → ℝ) (b : I → ℝ) {q η ebar Qbar : ℝ≥0∞}
    (hq : q ≤ min 1 (η + P (X ⁻¹' clauseUnion rows t)))
    (he : min 1 (∑ i, if (Cm i i + Ct i i - 2 * K0 i i).toNNReal = 0 then
        (if b i < μ i - μt i then (1 : ℝ≥0∞) else 0)
      else ENNReal.ofReal (Phibar ((b i - (μ i - μt i)) /
        √(((Cm i i + Ct i i - 2 * K0 i i).toNNReal : ℝ≥0) : ℝ)))) ≤ ebar)
    (hQ : P (Y ⁻¹' clauseUnion rows (fun c i => t c i - b i)) ≤ Qbar) :
    q ≤ min 1 (η + ebar + Qbar) :=
  factor_coupling X Y rows t b (fun i => μ i - μt i)
    (fun i => (Cm i i + Ct i i - 2 * K0 i i).toNNReal)
    (fun i => coupling_row_law X Y μ μt Cm Ct K0 hS hlaw i) hq he hQ

/-- A scalar linear form of the factor space: `c + w₁ᵀZ + w₂ᵀE ~ N(c, ‖w₁‖² + ‖w₂‖²)`. -/
theorem factorP_map_linear {r : ℕ} (c : ℝ) (w1 : Fin r → ℝ) (w2 : I → ℝ) :
    (factorP r I).map (fun ω => c + (∑ k, w1 k * ω.1 k + ∑ i, w2 i * ω.2 i)) =
      gaussianReal c ((∑ k, w1 k ^ 2).toNNReal + (∑ i, w2 i ^ 2).toNNReal) := by
  have h1 : HasLaw (fun ω : (Fin r → ℝ) × (I → ℝ) => ∑ k, w1 k * ω.1 k)
      (gaussianReal 0 (∑ k, w1 k ^ 2).toNNReal) (factorP r I) := by
    refine ⟨Measurable.aemeasurable (by fun_prop), ?_⟩
    have : (fun ω : (Fin r → ℝ) × (I → ℝ) => ∑ k, w1 k * ω.1 k) =
        (fun z : Fin r → ℝ => ∑ k, w1 k * z k) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, map_dot_stdPi]
  have h2 : HasLaw (fun ω : (Fin r → ℝ) × (I → ℝ) => ∑ i, w2 i * ω.2 i)
      (gaussianReal 0 (∑ i, w2 i ^ 2).toNNReal) (factorP r I) := by
    refine ⟨Measurable.aemeasurable (by fun_prop), ?_⟩
    have : (fun ω : (Fin r → ℝ) × (I → ℝ) => ∑ i, w2 i * ω.2 i) =
        (fun e : I → ℝ => ∑ i, w2 i * e i) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, map_dot_stdPi]
  have hind : IndepFun (fun ω : (Fin r → ℝ) × (I → ℝ) => ∑ k, w1 k * ω.1 k)
      (fun ω : (Fin r → ℝ) × (I → ℝ) => ∑ i, w2 i * ω.2 i) (factorP r I) :=
    indepFun_prod (X := fun z : Fin r → ℝ => ∑ k, w1 k * z k)
      (Y := fun e : I → ℝ => ∑ i, w2 i * e i) (by fun_prop) (by fun_prop)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hcomp : (fun ω : (Fin r → ℝ) × (I → ℝ) =>
      c + (∑ k, w1 k * ω.1 k + ∑ i, w2 i * ω.2 i)) =
      (fun y : ℝ => c + y) ∘ ((fun ω : (Fin r → ℝ) × (I → ℝ) => ∑ k, w1 k * ω.1 k) +
        fun ω : (Fin r → ℝ) × (I → ℝ) => ∑ i, w2 i * ω.2 i) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add c) (by fun_prop), hsum,
    gaussianReal_map_const_add]
  simp

/-- **`prop:factor-conditional`, the factor representation in law.**  If
`C = A Aᵀ + diag(s_i²)`, then `X = μ + A Z + s ⊙ E` has the law `N(μ, C)`. -/
theorem factorX_law [DecidableEq I] {r : ℕ} (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) :
    (factorP r I).map (fun ω => (WithLp.toLp 2 (factorX μ a s ω) : EuclideanSpace ℝ I)) =
      multivariateGaussian (WithLp.toLp 2 μ)
        (Matrix.of a * (Matrix.of a).transpose + Matrix.diagonal fun i => s i ^ 2) := by
  have hS : (Matrix.of a * (Matrix.of a).transpose +
      Matrix.diagonal fun i => s i ^ 2).PosSemidef := by
    refine Matrix.PosSemidef.add ?_ (Matrix.PosSemidef.diagonal fun i => sq_nonneg (s i))
    have := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of a)
    simpa using this
  have hXm : Measurable fun ω : (Fin r → ℝ) × (I → ℝ) =>
      (WithLp.toLp 2 (factorX μ a s ω) : EuclideanSpace ℝ I) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_factorX μ a s)
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_map_eq_charFun_map_inner_one hXm.aemeasurable, charFun_multivariateGaussian hS]
  have hfun : (fun ω : (Fin r → ℝ) × (I → ℝ) =>
      ⟪(WithLp.toLp 2 (factorX μ a s ω) : EuclideanSpace ℝ I), u⟫) =
      fun ω => (∑ i, u i * μ i) + (∑ k, (∑ i, u i * a i k) * ω.1 k +
        ∑ i, (u i * s i) * ω.2 i) := by
    funext ω
    have e1 : ∀ i, u i * (μ i + ∑ k, a i k * ω.1 k + s i * ω.2 i) =
        u i * μ i + ∑ k, u i * a i k * ω.1 k + u i * s i * ω.2 i := by
      intro i
      rw [mul_add, mul_add, Finset.mul_sum,
        show ∑ k, u i * (a i k * ω.1 k) = ∑ k, u i * a i k * ω.1 k from
          Finset.sum_congr rfl fun k _ => by ring]
      ring
    have e2 : ∑ i, ∑ k, u i * a i k * ω.1 k = ∑ k, (∑ i, u i * a i k) * ω.1 k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    calc ⟪(WithLp.toLp 2 (factorX μ a s ω) : EuclideanSpace ℝ I), u⟫
        = ∑ i, u i * (μ i + ∑ k, a i k * ω.1 k + s i * ω.2 i) := by
          simp only [PiLp.inner_apply, factorX, dotProduct, RCLike.inner_apply, conj_trivial]
      _ = _ := by
          simp_rw [e1, Finset.sum_add_distrib, e2]
          ring
  rw [hfun, factorP_map_linear, charFun_gaussianReal]
  have hquad : u.ofLp ⬝ᵥ (Matrix.of a * (Matrix.of a).transpose +
      Matrix.diagonal fun i => s i ^ 2) *ᵥ u.ofLp =
      ∑ k, (∑ i, u i * a i k) ^ 2 + ∑ i, (u i * s i) ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
    congr 1
    · simp [dotProduct, Matrix.vecMul, sq]
    · simp [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hmean : ⟪u, (WithLp.toLp 2 μ : EuclideanSpace ℝ I)⟫ = ∑ i, u i * μ i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hquad, hmean]
  congr 1
  have h1 : 0 ≤ ∑ k, (∑ i, u i * a i k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i, (u i * s i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]

end JointGaussian

/-! ### `thm:factor-frontier`: exact conditional union by a bounded-width frontier -/

section Frontier

open Classical

variable {C : Type*} [Fintype C]

/-- The set of clauses whose test at row `k` passes (or which have no test at row `k`) when
the row value is `y`.  It depends on `y` only through the bin of `y` among the thresholds
`t c k` of row `k`. -/
noncomputable def pset (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (k : ℕ) (y : ℝ) : Finset C :=
  Finset.univ.filter fun c => k ∈ rows c → t c k < y

/-- One transition of the frontier diagram at row `k`: introduce the clauses beginning at
`k`, discard the active clauses failing the row test, accept if a surviving clause ends at
`k`, otherwise keep the surviving clauses.  `none` is the absorbing accepting state. -/
noncomputable def fnext (f l : C → ℕ) (k : ℕ) (A S : Finset C) : Option (Finset C) :=
  if ∃ c ∈ (A ∪ Finset.univ.filter fun c => f c = k) ∩ S, l c = k then none
  else some ((A ∪ Finset.univ.filter fun c => f c = k) ∩ S)

/-- The transition function of the diagram on reading the value `y` of row `k`. -/
noncomputable def fstep (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (k : ℕ) (y : ℝ) :
    Option (Finset C) → Option (Finset C)
  | none => none
  | some A => fnext f l k A (pset rows t k y)

/-- The state of the diagram after reading rows `0, …, k-1` of `x`. -/
noncomputable def frun (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (x : ℕ → ℝ) :
    ℕ → Option (Finset C)
  | 0 => some ∅
  | k + 1 => fstep rows t f l k (x k) (frun rows t f l x k)

/-- The clause `c` holds at `x`: all its strict tests pass. -/
def passes (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (c : C) (x : ℕ → ℝ) : Prop :=
  ∀ i ∈ rows c, t c i < x i

/-- The clauses crossing the cut before row `k` all of whose processed tests have passed. -/
noncomputable def alive (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (k : ℕ)
    (x : ℕ → ℝ) : Finset C :=
  Finset.univ.filter fun c => f c < k ∧ k ≤ l c ∧ ∀ i ∈ rows c, i < k → t c i < x i

/-- The frontier at the cut before row `k` (the manuscript's `𝓕_{k-1}`): clauses that have
started and not yet ended. -/
noncomputable def frontier (f l : C → ℕ) (k : ℕ) : Finset C :=
  Finset.univ.filter fun c => f c < k ∧ k ≤ l c

variable {rows : C → Finset ℕ} {t : C → ℕ → ℝ} {f l : C → ℕ}

/-- **Frontier invariant (`thm:factor-frontier`).**  After `k` rows the diagram is in the
accepting state iff some clause ending before `k` holds; otherwise its state is exactly
the set of surviving crossing clauses. -/
theorem frun_spec (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i) (hl : ∀ c, ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ c, f c ≤ l c) (x : ℕ → ℝ) (k : ℕ) :
    (frun rows t f l x k = none ↔ ∃ c, l c < k ∧ passes rows t c x) ∧
      (∀ A, frun rows t f l x k = some A → A = alive rows t f l k x) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [frun]
    · intro A hA
      simp only [frun, Option.some.injEq] at hA
      rw [← hA]
      ext c; simp [alive]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases hk : frun rows t f l x k with
    | none =>
      have hnone : frun rows t f l x (k + 1) = none := by
        show fstep rows t f l k (x k) (frun rows t f l x k) = none
        rw [hk]; rfl
      refine ⟨?_, ?_⟩
      · rw [hnone]
        simp only [true_iff]
        obtain ⟨c, hc1, hc2⟩ := ih1.mp hk
        exact ⟨c, by omega, hc2⟩
      · intro A hA; rw [hnone] at hA; cases hA
    | some A =>
      have hA := ih2 A hk
      have hno : ¬ ∃ c, l c < k ∧ passes rows t c x := by
        intro h
        have := ih1.mpr h
        rw [hk] at this
        cases this
      obtain ⟨surv, hsurv⟩ : ∃ s, s = (A ∪ Finset.univ.filter fun c => f c = k) ∩
          pset rows t k (x k) := ⟨_, rfl⟩
      have hmem : ∀ c, c ∈ surv ↔
          f c ≤ k ∧ k ≤ l c ∧ ∀ i ∈ rows c, i ≤ k → t c i < x i := by
        intro c
        rw [hsurv, hA]
        simp only [Finset.mem_inter, Finset.mem_union, alive, pset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · refine ⟨h1.1.le, h1.2.1, fun i hi hik => ?_⟩
            rcases Nat.lt_or_eq_of_le hik with h | h
            · exact h1.2.2 i hi h
            · rw [h]; exact h2 (by rw [← h]; exact hi)
          · refine ⟨h1.le, h1 ▸ hfl c, fun i hi hik => ?_⟩
            have := hf c i hi
            have hik' : i = k := by omega
            rw [hik']; exact h2 (by rw [← hik']; exact hi)
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, fun hi => h3 k hi le_rfl⟩
          rcases Nat.lt_or_eq_of_le h1 with h | h
          · exact Or.inl ⟨h, h2, fun i hi hik => h3 i hi hik.le⟩
          · exact Or.inr h
      have hstep : frun rows t f l x (k + 1) =
          if ∃ c ∈ surv, l c = k then none else some surv := by
        show fstep rows t f l k (x k) (frun rows t f l x k) = _
        rw [hk]
        simp only [fstep, fnext, ← hsurv]
      by_cases hacc : ∃ c ∈ surv, l c = k
      · rw [hstep, ite_eq_left_of_eq_true _ _ (eq_true hacc)]
        refine ⟨?_, fun A' h => by cases h⟩
        simp only [true_iff]
        obtain ⟨c, hc, hlc⟩ := hacc
        refine ⟨c, by omega, fun i hi => ?_⟩
        exact ((hmem c).mp hc).2.2 i hi (hlc ▸ hl c i hi)
      · rw [hstep, ite_eq_right_of_eq_false _ _ (eq_false hacc)]
        refine ⟨?_, ?_⟩
        · constructor
          · intro h; cases h
          · rintro ⟨c, hc1, hc2⟩
            exfalso
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc1) with h | h
            · exact hno ⟨c, h, hc2⟩
            · exact hacc ⟨c, (hmem c).mpr ⟨h ▸ hfl c, h.ge, fun i hi _ => hc2 i hi⟩, h⟩
        · intro A' hA'
          simp only [Option.some.injEq] at hA'
          rw [← hA']
          ext c
          rw [hmem c]
          simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hne : l c ≠ k := fun h => hacc ⟨c, (hmem c).mpr ⟨h1, h2, h3⟩, h⟩
            exact ⟨by omega, by omega, fun i hi hik => h3 i hi (by omega)⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨by omega, by omega, fun i hi hik => h3 i hi (by omega)⟩

omit [Fintype C] in
/-- The canonical choice `f c = min I_c`, `l c = max I_c` for nonempty clauses satisfies
the hypotheses of the frontier theorems. -/
theorem frontier_canonical (rows : C → Finset ℕ) (hne : ∀ c, (rows c).Nonempty) :
    (∀ c, ∀ i ∈ rows c, (rows c).min' (hne c) ≤ i) ∧
      (∀ c, ∀ i ∈ rows c, i ≤ (rows c).max' (hne c)) ∧
      ∀ c, (rows c).min' (hne c) ≤ (rows c).max' (hne c) :=
  ⟨fun _ i hi => Finset.min'_le _ i hi, fun _ i hi => Finset.le_max' _ i hi,
    fun _ => Finset.min'_le _ _ (Finset.max'_mem _ _)⟩

/-- **Acceptance is equivalent to the original union (`thm:factor-frontier`).**  If every
clause ends before row `m`, the diagram accepts after `m` rows iff some clause holds. -/
theorem frun_accept_iff (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i) (hl : ∀ c, ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ c, f c ≤ l c) {m : ℕ} (hm : ∀ c, l c < m) (x : ℕ → ℝ) :
    frun rows t f l x m = none ↔ ∃ c, passes rows t c x := by
  rw [(frun_spec hf hl hfl x m).1]
  exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨c, hm c, hc⟩⟩

/-- **State bound (`thm:factor-frontier`).**  A non-accepting state at the cut before row
`k` is a subset of the frontier, so there are at most `2^{|𝓕|}` of them. -/
theorem frun_state_subset (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i) (hl : ∀ c, ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ c, f c ≤ l c) (x : ℕ → ℝ) (k : ℕ) {A : Finset C}
    (hA : frun rows t f l x k = some A) :
    A ∈ (frontier f l k).powerset ∧
      (frontier f l k).powerset.card = 2 ^ (frontier f l k).card := by
  refine ⟨?_, Finset.card_powerset _⟩
  rw [Finset.mem_powerset, (frun_spec hf hl hfl x k).2 A hA]
  intro c hc
  simp only [alive, frontier, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact ⟨hc.1, hc.2.1⟩

omit [Fintype C] in
/-- **Transition count (`thm:factor-frontier`).**  With `q i + 1` bins at row `i` and at
most `2^{|𝓕_{i-1}|}` non-accepting states before it, the number of transitions is at most
`𝓛 = ∑_i (q_i + 1) 2^{|𝓕_{i-1}|} ≤ 2^w ∑_i (q_i + 1)` when every frontier has at most `w`
clauses. -/
theorem transition_count_le (m : ℕ) (q F : ℕ → ℕ) {w : ℕ} (hw : ∀ i < m, F i ≤ w) :
    ∑ i ∈ Finset.range m, (q i + 1) * 2 ^ F i ≤ 2 ^ w * ∑ i ∈ Finset.range m, (q i + 1) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by norm_num) (hw i (Finset.mem_range.mp hi)))

/-- The diagram reads only rows below `k` in its first `k` steps. -/
theorem frun_congr {x x' : ℕ → ℝ} (k : ℕ) (h : ∀ i < k, x i = x' i) :
    frun rows t f l x k = frun rows t f l x' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show fstep rows t f l k (x k) (frun rows t f l x k) =
      fstep rows t f l k (x' k) (frun rows t f l x' k)
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

lemma measurableSet_pset_eq (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (k : ℕ) (S : Finset C) :
    MeasurableSet {y : ℝ | pset rows t k y = S} := by
  have hset : {y : ℝ | pset rows t k y = S} =
      ⋂ c, {y : ℝ | c ∈ S ↔ (k ∈ rows c → t c k < y)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, pset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h c => (h c).symm, fun h c => (h c).symm⟩
  rw [hset]
  refine MeasurableSet.iInter fun c => ?_
  by_cases hc : c ∈ S <;> by_cases hk : k ∈ rows c
  · have : {y : ℝ | c ∈ S ↔ (k ∈ rows c → t c k < y)} = Set.Ioi (t c k) := by
      ext y; simp [hc, hk]
    rw [this]; exact measurableSet_Ioi
  · have : {y : ℝ | c ∈ S ↔ (k ∈ rows c → t c k < y)} = Set.univ := by
      ext y; simp [hc, hk]
    rw [this]; exact MeasurableSet.univ
  · have : {y : ℝ | c ∈ S ↔ (k ∈ rows c → t c k < y)} = Set.Iic (t c k) := by
      ext y; simp [hc, hk]
    rw [this]; exact measurableSet_Iic
  · have : {y : ℝ | c ∈ S ↔ (k ∈ rows c → t c k < y)} = ∅ := by
      ext y; simp [hc, hk]
    rw [this]; exact MeasurableSet.empty

lemma measurableSet_fstep_eq (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (k : ℕ)
    (σ σ' : Option (Finset C)) : MeasurableSet {y : ℝ | fstep rows t f l k y σ = σ'} := by
  cases σ with
  | none =>
    by_cases h : (none : Option (Finset C)) = σ'
    · have : {y : ℝ | fstep rows t f l k y none = σ'} = Set.univ := by
        ext y; simp [fstep, h]
      rw [this]; exact MeasurableSet.univ
    · have : {y : ℝ | fstep rows t f l k y none = σ'} = ∅ := by
        ext y; simp [fstep, h]
      rw [this]; exact MeasurableSet.empty
  | some A =>
    have : {y : ℝ | fstep rows t f l k y (some A) = σ'} =
        ⋃ S ∈ {S : Finset C | fnext f l k A S = σ'}, {y : ℝ | pset rows t k y = S} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, fstep]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨S, h1, h2⟩ => h2 ▸ h1⟩
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun S _ => measurableSet_pset_eq rows t k S

lemma measurableSet_frun_eq (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (k : ℕ) :
    ∀ σ : Option (Finset C), MeasurableSet {x : ℕ → ℝ | frun rows t f l x k = σ} := by
  induction k with
  | zero =>
    intro σ
    by_cases h : (some ∅ : Option (Finset C)) = σ
    · have : {x : ℕ → ℝ | frun rows t f l x 0 = σ} = Set.univ := by
        ext x; simp [frun, h]
      rw [this]; exact MeasurableSet.univ
    · have : {x : ℕ → ℝ | frun rows t f l x 0 = σ} = ∅ := by
        ext x; simp [frun, h]
      rw [this]; exact MeasurableSet.empty
  | succ k ih =>
    intro σ
    have : {x : ℕ → ℝ | frun rows t f l x (k + 1) = σ} =
        ⋃ τ, {x : ℕ → ℝ | frun rows t f l x k = τ} ∩
          (fun x : ℕ → ℝ => x k) ⁻¹' {y : ℝ | fstep rows t f l k y τ = σ} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨τ, rfl, h⟩; exact h
    rw [this]
    exact MeasurableSet.iUnion fun τ =>
      (ih τ).inter (measurable_pi_apply k (measurableSet_fstep_eq rows t f l k τ σ))

/-- The forward propagation of the diagram: `fdp ρ k σ` is the probability of being in
state `σ` at the cut before row `k`, obtained by multiplying independent row-bin masses
`ρ k {y : transition (σ, y) = σ'}` and adding prefixes arriving at identical states. -/
noncomputable def fdp (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ)
    (ρ : ℕ → Measure ℝ) : ℕ → Option (Finset C) → ℝ≥0∞
  | 0, σ => if σ = some ∅ then 1 else 0
  | k + 1, σ' => ∑ σ, fdp rows t f l ρ k σ * ρ k {y | fstep rows t f l k y σ = σ'}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Propagation is exact for independent rows.**  If each row `X k` (`k < m`) is
independent of the earlier rows, the propagated mass of every state equals the probability
that the diagram is in that state. -/
theorem fdp_eq_measure [IsProbabilityMeasure P] (rows : C → Finset ℕ) (t : C → ℕ → ℝ)
    (f l : C → ℕ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (m : ℕ)
    (hind : ∀ k < m, IndepFun (fun ω (i : Finset.range k) => X i ω) (X k) P) :
    ∀ k ≤ m, ∀ σ, fdp rows t f l (fun i => P.map (X i)) k σ =
      P {ω | frun rows t f l (fun i => X i ω) k = σ} := by
  intro k
  induction k with
  | zero =>
    intro _ σ
    by_cases h : σ = some ∅
    · subst h
      simp [fdp, frun]
    · have : {ω : Ω | frun rows t f l (fun i => X i ω) 0 = σ} = ∅ := by
        ext ω; simp [frun, eq_comm, h]
      rw [this]
      simp [fdp, h]
  | succ k ih =>
    intro hk σ
    have ihk := ih (by omega)
    let ext : (Finset.range k → ℝ) → ℕ → ℝ :=
      fun y i => if h : i ∈ Finset.range k then y ⟨i, h⟩ else 0
    have hext : Measurable ext := by
      refine measurable_pi_iff.mpr fun i => ?_
      by_cases h : i ∈ Finset.range k
      · simp only [ext, h, dite_true]
        exact measurable_pi_apply _
      · simp only [ext, h, dite_false]
        exact measurable_const
    let T : Ω → (Finset.range k → ℝ) := fun ω i => X i ω
    have hE : ∀ τ, {ω | frun rows t f l (fun i => X i ω) k = τ} =
        T ⁻¹' {y | frun rows t f l (ext y) k = τ} := by
      intro τ
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [frun_congr (x := fun i => X i ω) (x' := ext (T ω)) k]
      intro i hi
      simp [ext, T, hi]
    have hS : ∀ τ, MeasurableSet {y : Finset.range k → ℝ | frun rows t f l (ext y) k = τ} :=
      fun τ => hext (measurableSet_frun_eq rows t f l k τ)
    have hB : ∀ τ, MeasurableSet {y : ℝ | fstep rows t f l k y τ = σ} :=
      fun τ => measurableSet_fstep_eq rows t f l k τ σ
    have hT : Measurable T := measurable_pi_iff.mpr fun i => hX i
    have hset : {ω | frun rows t f l (fun i => X i ω) (k + 1) = σ} =
        ⋃ τ, {ω | frun rows t f l (fun i => X i ω) k = τ} ∩
          X k ⁻¹' {y : ℝ | fstep rows t f l k y τ = σ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨τ, rfl, h⟩; exact h
    have hdisj : Pairwise (Function.onFun Disjoint fun τ =>
        {ω | frun rows t f l (fun i => X i ω) k = τ} ∩
          X k ⁻¹' {y : ℝ | fstep rows t f l k y τ = σ}) := by
      intro τ τ' hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h1, -⟩ ⟨h2, -⟩
      exact hne (h1.symm.trans h2)
    have hmeas : ∀ τ, MeasurableSet ({ω | frun rows t f l (fun i => X i ω) k = τ} ∩
        X k ⁻¹' {y : ℝ | fstep rows t f l k y τ = σ}) := by
      intro τ
      rw [hE τ]
      exact (hT (hS τ)).inter (hX k (hB τ))
    rw [hset, measure_iUnion hdisj hmeas, tsum_fintype]
    show ∑ τ, fdp rows t f l (fun i => P.map (X i)) k τ *
        (P.map (X k)) {y | fstep rows t f l k y τ = σ} = _
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [ihk τ, Measure.map_apply (hX k) (hB τ), hE τ]
    exact ((hind k (by omega)).measure_inter_preimage_eq_mul _ _ (hS τ) (hB τ)).symm

/-- **Exact conditional union by the frontier diagram (Theorem `thm:factor-frontier`,
first part).**  For independent rows `X k`, `k < m`, clauses with first and last rows
`f c ≤ l c < m`, the mass propagated into the accepting state equals the probability of
the union of the clause events: a shared clause event is counted once. -/
theorem frontier_exact [IsProbabilityMeasure P] (rows : C → Finset ℕ) (t : C → ℕ → ℝ)
    (f l : C → ℕ) (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i) (hl : ∀ c, ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ c, f c ≤ l c) {m : ℕ} (hm : ∀ c, l c < m) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hind : ∀ k < m, IndepFun (fun ω (i : Finset.range k) => X i ω) (X k) P) :
    fdp rows t f l (fun i => P.map (X i)) m none =
      P {ω | ∃ c, ∀ i ∈ rows c, t c i < X i ω} := by
  rw [fdp_eq_measure rows t f l X hX m hind m le_rfl none]
  congr 1
  ext ω
  exact frun_accept_iff hf hl hfl hm _

end Frontier

/-! ### `thm:factor-frontier`: certified factor integration (box bracket and width) -/

section FrontierBoxes

open Classical

variable {r : ℕ} {I C : Type*} [Fintype I]

/-- The set of row noises `e` for which the rows `m_i + s_i e_i` satisfy the union `H`. -/
def UcondSet (s : I → ℝ) (rows : C → Finset I) (t : C → I → ℝ) (m : I → ℝ) : Set (I → ℝ) :=
  {e | (fun i => m i + s i * e i) ∈ clauseUnion rows t}

/-- The conditional union probability at conditional row means `m`:
`U = P(m + s ⊙ E ∈ H)`; `U(z) = Ucond (μ + A z)`. -/
noncomputable def Ucond (s : I → ℝ) (rows : C → Finset I) (t : C → I → ℝ) (m : I → ℝ) : ℝ≥0∞ :=
  stdPi I (UcondSet s rows t m)

lemma measurableSet_UcondSet [Fintype C] (s : I → ℝ) (rows : C → Finset I) (t : C → I → ℝ)
    (m : I → ℝ) : MeasurableSet (UcondSet s rows t m) := by
  have hm : Measurable fun e : I → ℝ => fun i => m i + s i * e i :=
    measurable_pi_iff.mpr fun i => by fun_prop
  exact hm (MeasurableSet.iUnion fun c => measurableSet_clauseSet rows t c)

/-- Monotonicity of the event in each coordinate. -/
lemma Ucond_mono (s : I → ℝ) (rows : C → Finset I) (t : C → I → ℝ) {m m' : I → ℝ}
    (h : ∀ i, m i ≤ m' i) : Ucond s rows t m ≤ Ucond s rows t m' := by
  refine measure_mono fun e he => ?_
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp he
  refine Set.mem_iUnion.mpr ⟨c, fun i hi => ?_⟩
  have h1 : t c i < m i + s i * e i := hc i hi
  show t c i < m' i + s i * e i
  linarith [h i]

/-- Coordinatewise minimal conditional row mean on a box. -/
noncomputable def meanLo (μ : I → ℝ) (a : I → Fin r → ℝ) (R : ℝ) (N : ℕ) (n : Fin r → Fin N)
    (i : I) : ℝ :=
  rowMin a (fun i => -μ i) R N n i

/-- Coordinatewise maximal conditional row mean on a box. -/
noncomputable def meanHi (μ : I → ℝ) (a : I → Fin r → ℝ) (R : ℝ) (N : ℕ) (n : Fin r → Fin N)
    (i : I) : ℝ :=
  rowMax a (fun i => -μ i) R N n i

omit [Fintype I] in
lemma mean_bounds (μ : I → ℝ) (a : I → Fin r → ℝ) {R : ℝ} {N : ℕ} {n : Fin r → Fin N}
    {z : Fin r → ℝ} (hz : z ∈ box R N n) (i : I) :
    meanLo μ a R N n i ≤ μ i + a i ⬝ᵥ z ∧ μ i + a i ⬝ᵥ z ≤ meanHi μ a R N n i := by
  have := row_bounds a (fun i => -μ i) hz i
  unfold meanLo meanHi
  constructor <;> linarith [this.1, this.2]

omit [Fintype I] in
lemma meanHi_sub_meanLo (μ : I → ℝ) (a : I → Fin r → ℝ) (R : ℝ) (N : ℕ) (n : Fin r → Fin N)
    (i : I) : meanHi μ a R N n i - meanLo μ a R N n i = 2 * R / N * ∑ k, |a i k| :=
  rowMax_sub_rowMin a (fun i => -μ i) R N n i

/-- `q_- = ∑_B w_B U_B^-`. -/
noncomputable def qfMinus (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (rows : C → Finset I)
    (t : C → I → ℝ) (R : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n) * Ucond s rows t (meanLo μ a R N n)

/-- `q_+ = w_tail + ∑_B w_B U_B^+`. -/
noncomputable def qfPlus (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ) (rows : C → Finset I)
    (t : C → I → ℝ) (R : ℝ) (N : ℕ) : ℝ≥0∞ :=
  stdPi (Fin r) (cube r R)ᶜ +
    ∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n) * Ucond s rows t (meanHi μ a R N n)

/-- **Certified factor integration, bracket (`thm:factor-frontier`).**  Evaluating `U` at
the coordinatewise minimum and maximum mean vectors of each box gives
`q_- = ∑_B w_B U_B^- ≤ P(X ∈ H) ≤ q_+ = w_tail + ∑_B w_B U_B^+`, even if the coordinatewise
mean extrema are not jointly attained. -/
theorem factor_box_bracket [Fintype C] (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ)
    (rows : C → Finset I) (t : C → I → ℝ) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) :
    qfMinus μ a s rows t R N ≤ factorP r I (factorX μ a s ⁻¹' clauseUnion rows t) ∧
      factorP r I (factorX μ a s ⁻¹' clauseUnion rows t) ≤ qfPlus μ a s rows t R N := by
  have hU : MeasurableSet (factorX μ a s ⁻¹' clauseUnion rows t) :=
    measurable_factorX μ a s (MeasurableSet.iUnion fun c => measurableSet_clauseSet rows t c)
  set g : (Fin r → ℝ) → ℝ≥0∞ := fun z => Ucond s rows t (fun i => μ i + a i ⬝ᵥ z) with hg
  have hP : factorP r I (factorX μ a s ⁻¹' clauseUnion rows t) = ∫⁻ z, g z ∂stdPi (Fin r) :=
    Measure.prod_apply hU
  have hgm : Measurable g := measurable_measure_prodMk_left (ν := stdPi I) hU
  have hQ : ∫⁻ z in ⋃ n ∈ (Finset.univ : Finset (Fin r → Fin N)), box R N n, g z
      ∂stdPi (Fin r) = ∑ n : Fin r → Fin N, ∫⁻ z in box R N n, g z ∂stdPi (Fin r) :=
    lintegral_biUnion_finset (fun n _ n' _ hne => box_disjoint hR hN hne)
      (fun n _ => measurableSet_box R N n) g
  have hQm : MeasurableSet (⋃ n ∈ (Finset.univ : Finset (Fin r → Fin N)), box R N n) :=
    Finset.measurableSet_biUnion _ fun n _ => measurableSet_box R N n
  rw [hP]
  constructor
  · calc qfMinus μ a s rows t R N
        ≤ ∑ n : Fin r → Fin N, ∫⁻ z in box R N n, g z ∂stdPi (Fin r) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [mul_comm, ← setLIntegral_const]
          exact setLIntegral_mono hgm fun z hz =>
            Ucond_mono s rows t fun i => (mean_bounds μ a hz i).1
      _ = ∫⁻ z in ⋃ n ∈ (Finset.univ : Finset (Fin r → Fin N)), box R N n, g z
            ∂stdPi (Fin r) := hQ.symm
      _ ≤ ∫⁻ z, g z ∂stdPi (Fin r) := setLIntegral_le_lintegral _ _
  · rw [← lintegral_add_compl g hQm, hQ, add_comm]
    unfold qfPlus
    refine add_le_add ?_ ?_
    · calc ∫⁻ z in (⋃ n ∈ (Finset.univ : Finset (Fin r → Fin N)), box R N n)ᶜ, g z
            ∂stdPi (Fin r)
          ≤ ∫⁻ _z in (⋃ n ∈ (Finset.univ : Finset (Fin r → Fin N)), box R N n)ᶜ, 1
            ∂stdPi (Fin r) := lintegral_mono fun z => prob_le_one
        _ = stdPi (Fin r) (⋃ n ∈ (Finset.univ : Finset (Fin r → Fin N)), box R N n)ᶜ := by
            rw [setLIntegral_one]
        _ ≤ stdPi (Fin r) (Set.pi Set.univ fun _ : Fin r => Set.Ioc (-R) R)ᶜ := by
            refine measure_mono (Set.compl_subset_compl.mpr fun z hz => ?_)
            obtain ⟨n, hn⟩ := exists_box hR hN hz
            exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_univ _, hn⟩
        _ ≤ stdPi (Fin r) (cube r R)ᶜ := Ioc_cube_compl_le R
    · refine Finset.sum_le_sum fun n _ => ?_
      rw [mul_comm, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun z hz =>
        Ucond_mono s rows t fun i => (mean_bounds μ a hz i).2

/-- Integrating out one coordinate: if every section of `D` along coordinate `i` has
Gaussian mass at most `c`, then `D` has mass at most `c`. -/
lemma pi_le_of_section_le {D : Set (I → ℝ)} (hD : MeasurableSet D) (i : I) (c : ℝ≥0∞)
    (h : ∀ x : I → ℝ, gaussianReal 0 1 {y | Function.update x i y ∈ D} ≤ c) :
    stdPi I D ≤ c := by
  have h1 : ∫⁻ x, D.indicator (fun _ => (1 : ℝ≥0∞)) x ∂stdPi I ≤ ∫⁻ _x, c ∂stdPi I := by
    refine lintegral_le_of_lmarginal_le (μ := fun _ : I => gaussianReal 0 1) {i}
      (measurable_const.indicator hD) measurable_const ?_
    rw [lmarginal_singleton, lmarginal_singleton]
    intro x
    have hm : MeasurableSet {y : ℝ | Function.update x i y ∈ D} := (measurable_update x) hD
    calc ∫⁻ y, D.indicator (fun _ => (1 : ℝ≥0∞)) (Function.update x i y) ∂gaussianReal 0 1
        = ∫⁻ y, {y : ℝ | Function.update x i y ∈ D}.indicator (fun _ => (1 : ℝ≥0∞)) y
            ∂gaussianReal 0 1 := lintegral_congr fun y => rfl
      _ = gaussianReal 0 1 {y | Function.update x i y ∈ D} := by
          rw [lintegral_indicator_const hm, one_mul]
      _ ≤ c := h x
      _ = ∫⁻ _y, c ∂gaussianReal 0 1 := by simp
  have h2 : ∫⁻ x, D.indicator (fun _ => (1 : ℝ≥0∞)) x ∂stdPi I = stdPi I D := by
    rw [lintegral_indicator_const hD, one_mul]
  rw [← h2]
  exact h1.trans (by simp)

omit [Fintype I] in
lemma upd_affine (s m e0 : I → ℝ) (i : I) (y : ℝ) :
    (fun j => m j + s j * Function.update e0 i y j) =
      Function.update (fun j => m j + s j * e0 j) i (m i + s i * y) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- Increasing the conditional mean of one positive-noise row by `u` changes the union
probability by at most `u / (s_i √(2π))`: conditionally on the other rows, its monotone
Boolean test is a threshold or a constant. -/
lemma Ucond_one_row_pos [Fintype C] (s : I → ℝ) (rows : C → Finset I) (t : C → I → ℝ)
    {m m' : I → ℝ} (i : I) (hagree : ∀ j, j ≠ i → m j = m' j) (hs : 0 < s i) :
    Ucond s rows t m' ≤ Ucond s rows t m +
      ENNReal.ofReal ((m' i - m i) / (s i * √(2 * Real.pi))) := by
  have hAm := measurableSet_UcondSet s rows t m
  have hA'm := measurableSet_UcondSet s rows t m'
  have hsub : UcondSet s rows t m' ⊆
      UcondSet s rows t m ∪ (UcondSet s rows t m' \ UcondSet s rows t m) := fun e he => by
    by_cases h : e ∈ UcondSet s rows t m
    · exact Or.inl h
    · exact Or.inr ⟨he, h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine pi_le_of_section_le (hA'm.diff hAm) i _ fun e0 => ?_
  set xb : I → ℝ := fun j => m' j + s j * e0 j with hxb
  set T : Set ℝ := {u | Function.update xb i u ∈ clauseUnion rows t} with hT
  have hTup : ∀ u u', u ≤ u' → u ∈ T → u' ∈ T := by
    intro u u' huu hu
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hu
    refine Set.mem_iUnion.mpr ⟨c, fun j hj => ?_⟩
    have h1 : t c j < Function.update xb i u j := hc j hj
    show t c j < Function.update xb i u' j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at h1 ⊢
      linarith
    · rw [Function.update_of_ne hji] at h1 ⊢
      exact h1
  have hx' : ∀ y, (fun j => m' j + s j * Function.update e0 i y j) =
      Function.update xb i (m' i + s i * y) := fun y => upd_affine s m' e0 i y
  have hx : ∀ y, (fun j => m j + s j * Function.update e0 i y j) =
      Function.update xb i (m i + s i * y) := by
    intro y
    rw [upd_affine s m e0 i y]
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hxb, hagree j hji]
  have hS : {y | Function.update e0 i y ∈ UcondSet s rows t m' \ UcondSet s rows t m} =
      {y | m' i + s i * y ∈ T ∧ m i + s i * y ∉ T} := by
    ext y
    show ((fun j => m' j + s j * Function.update e0 i y j) ∈ clauseUnion rows t ∧
        (fun j => m j + s j * Function.update e0 i y j) ∉ clauseUnion rows t) ↔
      (Function.update xb i (m' i + s i * y) ∈ clauseUnion rows t ∧
        Function.update xb i (m i + s i * y) ∉ clauseUnion rows t)
    rw [hx' y, hx y]
  rw [hS]
  by_cases hne : ∃ y0, m' i + s i * y0 ∈ T ∧ m i + s i * y0 ∉ T
  · obtain ⟨y0, hy0, hy0'⟩ := hne
    have hTne : T.Nonempty := ⟨_, hy0⟩
    have hTbdd : BddBelow T := ⟨m i + s i * y0, fun u hu => by
      by_contra hcon
      exact hy0' (hTup u _ (not_le.mp hcon).le hu)⟩
    have hsubI : {y | m' i + s i * y ∈ T ∧ m i + s i * y ∉ T} ⊆
        Set.Icc ((sInf T - m' i) / s i) ((sInf T - m i) / s i) := by
      rintro y ⟨h1, h2⟩
      have hθ1 : sInf T ≤ m' i + s i * y := csInf_le hTbdd h1
      have hθ2 : m i + s i * y ≤ sInf T := le_csInf hTne fun u hu => by
        by_contra hcon
        exact h2 (hTup u _ (not_le.mp hcon).le hu)
      constructor
      · rw [div_le_iff₀ hs]; linarith
      · rw [le_div_iff₀ hs]; linarith
    have hab : (sInf T - m' i) / s i ≤ (sInf T - m i) / s i := by
      have hθ1 : sInf T ≤ m' i + s i * y0 := csInf_le hTbdd hy0
      have hθ2 : m i + s i * y0 ≤ sInf T := le_csInf hTne fun u hu => by
        by_contra hcon
        exact hy0' (hTup u _ (not_le.mp hcon).le hu)
      rw [div_le_div_iff_of_pos_right hs]
      linarith
    refine (measure_mono hsubI).trans ((gaussianReal_Icc_le 0 one_ne_zero hab).trans
      (le_of_eq ?_))
    simp only [NNReal.coe_one, mul_one]
    congr 1
    rw [div_sub_div_same, div_div]
    congr 1
    ring
  · have hem : {y | m' i + s i * y ∈ T ∧ m i + s i * y ∉ T} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨y, h⟩
    rw [hem]
    simp

omit [Fintype I] in
/-- A zero-noise row whose tests are not changed by the mean shift does not change the
union. -/
lemma Ucond_one_row_zero [Fintype I] (s : I → ℝ) (rows : C → Finset I) (t : C → I → ℝ)
    {m m' : I → ℝ} (i : I) (hagree : ∀ j, j ≠ i → m j = m' j) (hs : s i = 0)
    (hz : ∀ c, i ∈ rows c → t c i < m' i → t c i < m i) :
    Ucond s rows t m' ≤ Ucond s rows t m := by
  refine measure_mono fun e he => ?_
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp he
  refine Set.mem_iUnion.mpr ⟨c, fun j hj => ?_⟩
  have h1 : t c j < m' j + s j * e j := hc j hj
  show t c j < m j + s j * e j
  by_cases hji : j = i
  · subst hji
    rw [hs, zero_mul, add_zero] at h1 ⊢
    exact hz c hj h1
  · rw [hagree j hji]; exact h1

/-- Telescoping over unique rows: the union probability is Lipschitz in the conditional
means of the positive-noise rows, as long as no zero-noise test changes. -/
lemma Ucond_lipschitz [Fintype C] (s : I → ℝ) (rows : C → Finset I) (t : C → I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (J : Finset I) :
    ∀ m m' : I → ℝ, (∀ i, m i ≤ m' i) → (∀ j, j ∉ J → m j = m' j) →
      (∀ i ∈ J, s i = 0 → ∀ c, i ∈ rows c → t c i < m' i → t c i < m i) →
      Ucond s rows t m' ≤ Ucond s rows t m +
        ∑ i ∈ J.filter (fun i => 0 < s i),
          ENNReal.ofReal ((m' i - m i) / (s i * √(2 * Real.pi))) := by
  induction J using Finset.induction_on with
  | empty =>
    intro m m' _ hag _
    have : m = m' := funext fun j => hag j (Finset.notMem_empty j)
    subst this
    simp
  | insert i J hi ih =>
    intro m m' hle hag hz
    set m'' : I → ℝ := Function.update m' i (m i) with hm''
    have hmi : m'' i = m i := by simp [hm'']
    have hne : ∀ j, j ≠ i → m'' j = m' j := fun j hj => by
      rw [hm'', Function.update_of_ne hj]
    have h1 : ∀ j, m j ≤ m'' j := fun j => by
      by_cases hj : j = i
      · subst hj; rw [hmi]
      · rw [hne j hj]; exact hle j
    have h2 : ∀ j, j ∉ J → m j = m'' j := fun j hj => by
      by_cases hji : j = i
      · subst hji; rw [hmi]
      · rw [hne j hji]
        exact hag j (by simp [hji, hj])
    have h3 : ∀ j ∈ J, m'' j = m' j := fun j hj => hne j (fun h => hi (h ▸ hj))
    have ihm := ih m m'' h1 h2 (fun j hj hsj c hc hlt =>
      hz j (Finset.mem_insert_of_mem hj) hsj c hc (by rw [← h3 j hj]; exact hlt))
    have hsum : ∑ j ∈ J.filter (fun i => 0 < s i),
        ENNReal.ofReal ((m'' j - m j) / (s j * √(2 * Real.pi))) =
        ∑ j ∈ J.filter (fun i => 0 < s i),
          ENNReal.ofReal ((m' j - m j) / (s j * √(2 * Real.pi))) :=
      Finset.sum_congr rfl fun j hj => by rw [h3 j (Finset.mem_filter.mp hj).1]
    rw [hsum] at ihm
    rcases (hs i).lt_or_eq with hpos | hzero
    · have h4 := Ucond_one_row_pos s rows t (m := m'') (m' := m') i hne hpos
      rw [hmi] at h4
      have hf : (insert i J).filter (fun i => 0 < s i) =
          insert i (J.filter fun i => 0 < s i) := by
        rw [Finset.filter_insert]; simp [hpos]
      rw [hf, Finset.sum_insert (by simp [hi])]
      calc Ucond s rows t m' ≤ Ucond s rows t m'' +
            ENNReal.ofReal ((m' i - m i) / (s i * √(2 * Real.pi))) := h4
        _ ≤ (Ucond s rows t m + ∑ j ∈ J.filter (fun i => 0 < s i),
              ENNReal.ofReal ((m' j - m j) / (s j * √(2 * Real.pi)))) +
            ENNReal.ofReal ((m' i - m i) / (s i * √(2 * Real.pi))) := add_le_add ihm le_rfl
        _ = _ := by ring
    · have h4 := Ucond_one_row_zero s rows t (m := m'') (m' := m') i hne hzero.symm
        (fun c hc hlt => by
          rw [hmi]; exact hz i (Finset.mem_insert_self i J) hzero.symm c hc hlt)
      have hf : (insert i J).filter (fun i => 0 < s i) = J.filter fun i => 0 < s i := by
        rw [Finset.filter_insert]; simp [← hzero]
      rw [hf]
      exact h4.trans ihm

/-- The distinct thresholds of row `i`. -/
noncomputable def thr (rows : C → Finset I) (t : C → I → ℝ) [Fintype C] (i : I) : Finset ℝ :=
  (Finset.univ.filter fun c => i ∈ rows c).image fun c => t c i

/-- `T₀ = ∑_{i : s_i = 0} q_i`: the number of distinct thresholds of zero-noise rows. -/
noncomputable def T0 [Fintype C] (s : I → ℝ) (rows : C → Finset I) (t : C → I → ℝ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => s i = 0), (thr rows t i).card

/-- **Certified factor integration, width (`thm:factor-frontier`),
`eq:factor-frontier-bracket`.**  With `s_i ≥ 0`, zero-noise rows nonconstant (`a_i ≠ 0`
when `s_i = 0`: constant rows are resolved beforehand), boxes of side `h = 2R/N`:
`q_+ - q_- ≤ 2r e^{-R²/2} + h (∑_{i : s_i > 0} ‖a_i‖₁ / (s_i √(2π)) + T₀ √r)`. -/
theorem factor_box_width [Fintype C] (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ)
    (rows : C → Finset I) (t : C → I → ℝ) (hs : ∀ i, 0 ≤ s i) (ha : ∀ i, s i = 0 → a i ≠ 0)
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) :
    qfPlus μ a s rows t R N ≤ qfMinus μ a s rows t R N +
      ENNReal.ofReal (2 * r * Real.exp (-R ^ 2 / 2) +
        2 * R / N * (∑ i ∈ Finset.univ.filter (fun i => 0 < s i),
          (∑ k, |a i k|) / (s i * √(2 * Real.pi)) + T0 s rows t * √(r : ℝ))) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < 2 * R / N := by positivity
  set dpos : ℝ≥0∞ := ∑ i ∈ Finset.univ.filter (fun i => 0 < s i),
    ENNReal.ofReal (2 * R / N * ((∑ k, |a i k|) / (s i * √(2 * Real.pi)))) with hdpos
  let Crossing : (Fin r → Fin N) → Prop := fun n =>
    ∃ i, s i = 0 ∧ ∃ c, i ∈ rows c ∧ meanLo μ a R N n i ≤ t c i ∧ t c i < meanHi μ a R N n i
  have hbox : ∀ n, Ucond s rows t (meanHi μ a R N n) ≤
      Ucond s rows t (meanLo μ a R N n) + dpos + (if Crossing n then 1 else 0) := by
    intro n
    by_cases hc : Crossing n
    · simp only [hc, ite_true]
      exact prob_le_one.trans le_add_self
    · simp only [hc, ite_false, add_zero]
      have hle : ∀ i, meanLo μ a R N n i ≤ meanHi μ a R N n i := by
        intro i
        have h1 := meanHi_sub_meanLo μ a R N n i
        have h2 : 0 ≤ 2 * R / N * ∑ k, |a i k| :=
          mul_nonneg hh.le (Finset.sum_nonneg fun k _ => abs_nonneg _)
        linarith
      have h := Ucond_lipschitz s rows t hs Finset.univ (meanLo μ a R N n) (meanHi μ a R N n)
        hle (fun j hj => absurd (Finset.mem_univ j) hj)
        (fun i _ hsi c hci hlt => by
          by_contra hcon
          exact hc ⟨i, hsi, c, hci, not_lt.mp hcon, hlt⟩)
      refine h.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [meanHi_sub_meanLo, mul_div_assoc]
  have hsumbox : ∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n) ≤ 1 := by
    rw [← measure_biUnion_finset (fun n _ n' _ hne => box_disjoint hR hN hne)
      (fun n _ => measurableSet_box R N n)]
    exact prob_le_one
  have hcross : ∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n) *
      (if Crossing n then (1 : ℝ≥0∞) else 0) ≤
      (T0 s rows t : ℝ≥0∞) * ENNReal.ofReal (2 * R / N * √(r : ℝ)) := by
    have e1 : ∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n) *
        (if Crossing n then (1 : ℝ≥0∞) else 0) =
        ∑ n ∈ Finset.univ.filter Crossing, stdPi (Fin r) (box R N n) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    rw [e1, ← measure_biUnion_finset (fun n _ n' _ hne => box_disjoint hR hN hne)
      (fun n _ => measurableSet_box R N n)]
    have hsub : (⋃ n ∈ Finset.univ.filter Crossing, box R N n) ⊆
        ⋃ i ∈ Finset.univ.filter (fun i => s i = 0), ⋃ θ ∈ thr rows t i,
          {z : Fin r → ℝ | |a i ⬝ᵥ z - (θ - μ i)| ≤ 2 * R / N * ∑ k, |a i k|} := by
      intro z hz
      obtain ⟨n, hn, hzn⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨i, hsi, c, hci, h1, h2⟩ := (Finset.mem_filter.mp hn).2
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩,
        Set.mem_iUnion₂.mpr ⟨t c i, ?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, rfl⟩
      · have hb := mean_bounds μ a hzn i
        have hd := meanHi_sub_meanLo μ a R N n i
        show |a i ⬝ᵥ z - (t c i - μ i)| ≤ 2 * R / N * ∑ k, |a i k|
        rw [abs_le]
        constructor <;> linarith [hb.1, hb.2]
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    calc ∑ i ∈ Finset.univ.filter (fun i => s i = 0), stdPi (Fin r) (⋃ θ ∈ thr rows t i,
          {z : Fin r → ℝ | |a i ⬝ᵥ z - (θ - μ i)| ≤ 2 * R / N * ∑ k, |a i k|})
        ≤ ∑ i ∈ Finset.univ.filter (fun i => s i = 0),
            ((thr rows t i).card : ℝ≥0∞) * ENNReal.ofReal (2 * R / N * √(r : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hsi : s i = 0 := (Finset.mem_filter.mp hi).2
          refine (measure_biUnion_finset_le _ _).trans ?_
          calc ∑ θ ∈ thr rows t i, stdPi (Fin r)
                {z : Fin r → ℝ | |a i ⬝ᵥ z - (θ - μ i)| ≤ 2 * R / N * ∑ k, |a i k|}
              ≤ ∑ _θ ∈ thr rows t i, ENNReal.ofReal (2 * R / N * √(r : ℝ)) :=
                Finset.sum_le_sum fun θ _ => strip_le (a i) (ha i hsi) (θ - μ i) hh.le
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          unfold T0
          rw [Nat.cast_sum, Finset.sum_mul]
  have hS0 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < s i),
      (∑ k, |a i k|) / (s i * √(2 * Real.pi)) :=
    Finset.sum_nonneg fun i _ => div_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)
      (mul_nonneg (hs i) (Real.sqrt_nonneg _))
  have he : ENNReal.ofReal (2 * r * Real.exp (-R ^ 2 / 2) +
      2 * R / N * (∑ i ∈ Finset.univ.filter (fun i => 0 < s i),
        (∑ k, |a i k|) / (s i * √(2 * Real.pi)) + T0 s rows t * √(r : ℝ))) =
      (r : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) + dpos +
        (T0 s rows t : ℝ≥0∞) * ENNReal.ofReal (2 * R / N * √(r : ℝ)) := by
    have e1 : ENNReal.ofReal (2 * R / N * ∑ i ∈ Finset.univ.filter (fun i => 0 < s i),
        (∑ k, |a i k|) / (s i * √(2 * Real.pi))) = dpos := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro i _
      exact mul_nonneg hh.le (div_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)
        (mul_nonneg (hs i) (Real.sqrt_nonneg _)))
    rw [← e1, ← ofReal_nat_mul, ← ofReal_nat_mul, ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg hh.le hS0), ← ENNReal.ofReal_add
      (add_nonneg (by positivity) (mul_nonneg hh.le hS0)) (by positivity)]
    congr 1
    ring
  rw [he]
  unfold qfPlus
  calc stdPi (Fin r) (cube r R)ᶜ +
        ∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n) * Ucond s rows t (meanHi μ a R N n)
      ≤ (r : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) +
        ∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n) *
          (Ucond s rows t (meanLo μ a R N n) + dpos + (if Crossing n then 1 else 0)) :=
        add_le_add (cube_compl_le hR.le)
          (Finset.sum_le_sum fun n _ => mul_le_mul' le_rfl (hbox n))
    _ = (r : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) +
        (qfMinus μ a s rows t R N +
          (∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n)) * dpos +
          ∑ n : Fin r → Fin N, stdPi (Fin r) (box R N n) *
            (if Crossing n then (1 : ℝ≥0∞) else 0)) := by
        unfold qfMinus
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (r : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) +
        (qfMinus μ a s rows t R N + 1 * dpos +
          (T0 s rows t : ℝ≥0∞) * ENNReal.ofReal (2 * R / N * √(r : ℝ))) := by
        gcongr
    _ = _ := by ring

end FrontierBoxes

/-! ### `thm:factor-frontier`: the diagram evaluates `U(z)`; attainable width -/

section FrontierGlue

open Classical

variable {C : Type*} [Fintype C] {m : ℕ}

/-- The rows of a clause as natural numbers (the chosen order of the `m` canonical rows). -/
noncomputable def rowsN (rows : C → Finset (Fin m)) (c : C) : Finset ℕ :=
  (rows c).map Fin.valEmbedding

/-- The thresholds indexed by natural numbers. -/
noncomputable def tN (t : C → Fin m → ℝ) (c : C) (k : ℕ) : ℝ :=
  if h : k < m then t c ⟨k, h⟩ else 0

/-- The conditional row `k` on the noise space: `m_k + s_k E_k`. -/
noncomputable def XN (mv s : Fin m → ℝ) (k : ℕ) (e : Fin m → ℝ) : ℝ :=
  if h : k < m then mv ⟨k, h⟩ + s ⟨k, h⟩ * e ⟨k, h⟩ else 0

lemma measurable_XN (mv s : Fin m → ℝ) (k : ℕ) : Measurable (XN mv s k) := by
  unfold XN
  by_cases h : k < m
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; exact measurable_const

/-- The law of the conditional row `k`: `N(m_k, s_k²)`; the row-bin probabilities of the
diagram are Gaussian interval masses. -/
theorem XN_law (mv s : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    (stdPi (Fin m)).map (XN mv s k) =
      gaussianReal (mv ⟨k, hk⟩) ⟨s ⟨k, hk⟩ ^ 2, sq_nonneg _⟩ := by
  have hfun : XN mv s k = (fun y : ℝ => mv ⟨k, hk⟩ + y) ∘ (fun y : ℝ => s ⟨k, hk⟩ * y) ∘
      (fun e : Fin m → ℝ => e ⟨k, hk⟩) := by
    funext e; simp [XN, hk]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) ⟨k, hk⟩).map_eq,
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp only [mul_one]
    rfl

/-- Each conditional row is independent of the earlier rows. -/
theorem XN_indep (mv s : Fin m → ℝ) (k : ℕ) (hk : k < m) :
    IndepFun (fun e (i : Finset.range k) => XN mv s i e) (XN mv s k) (stdPi (Fin m)) := by
  have hi : iIndepFun (fun (i : Fin m) (e : Fin m → ℝ) => e i) (stdPi (Fin m)) :=
    iIndepFun_pi (X := fun _ : Fin m => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  let S : Finset (Fin m) := Finset.univ.filter fun i => i.val < k
  let T : Finset (Fin m) := {⟨k, hk⟩}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S]
  have h := hi.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  have hlt : ∀ j : Finset.range k, (j : ℕ) < m := fun j => (Finset.mem_range.mp j.2).trans hk
  have hmemS : ∀ j : Finset.range k, (⟨j, hlt j⟩ : Fin m) ∈ S := fun j =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp j.2⟩
  let φ : (S → ℝ) → (Finset.range k → ℝ) := fun y j =>
    mv ⟨j, hlt j⟩ + s ⟨j, hlt j⟩ * y ⟨⟨j, hlt j⟩, hmemS j⟩
  let ψ : (T → ℝ) → ℝ := fun w =>
    mv ⟨k, hk⟩ + s ⟨k, hk⟩ * w ⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun j =>
    ((measurable_pi_apply _).const_mul _).const_add _
  have hψ : Measurable ψ := ((measurable_pi_apply _).const_mul _).const_add _
  have hcomp := h.comp hφ hψ
  have e1 : (fun e (i : Finset.range k) => XN mv s i e) =
      φ ∘ fun (e : Fin m → ℝ) (i : S) => e i := by
    funext e j
    simp [XN, φ, hlt j]
  have e2 : XN mv s k = ψ ∘ fun (e : Fin m → ℝ) (i : T) => e i := by
    funext e
    simp [XN, ψ, hk]
  rw [e1, e2]
  exact hcomp

/-- **Exact conditional union and certified factor integration (Theorem
`thm:factor-frontier`), the diagram evaluates `U(z)`.**  For the `m` canonical rows in
their chosen order, clauses with first and last rows `f c ≤ l c < m` (e.g.
`f c = min I_c`, `l c = max I_c`), and conditional row means `mv = μ + A z`, the frontier
diagram propagating the independent Gaussian row-bin probabilities returns exactly
`U(z) = P(X ∈ H | Z = z)`. -/
theorem Ucond_eq_frontier (rows : C → Finset (Fin m)) (t : C → Fin m → ℝ) (s mv : Fin m → ℝ)
    (f l : C → ℕ) (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i.val) (hl : ∀ c, ∀ i ∈ rows c, i.val ≤ l c)
    (hfl : ∀ c, f c ≤ l c) (hlm : ∀ c, l c < m) :
    Ucond s rows t mv =
      fdp (rowsN rows) (tN t) f l (fun k => (stdPi (Fin m)).map (XN mv s k)) m none := by
  have hf' : ∀ c, ∀ i ∈ rowsN rows c, f c ≤ i := by
    intro c i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hf c j hj
  have hl' : ∀ c, ∀ i ∈ rowsN rows c, i ≤ l c := by
    intro c i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hl c j hj
  rw [frontier_exact (P := stdPi (Fin m)) (rowsN rows) (tN t) f l hf' hl' hfl hlm (XN mv s)
    (measurable_XN mv s) (fun k hk => XN_indep mv s k hk)]
  unfold Ucond
  congr 1
  ext e
  show (fun i => mv i + s i * e i) ∈ clauseUnion rows t ↔
    ∃ c, ∀ i ∈ rowsN rows c, tN t c i < XN mv s i e
  simp only [clauseUnion, Set.mem_iUnion, clauseSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have := hc j hj
    simpa [tN, XN, j.isLt] using this
  · rintro ⟨c, hc⟩
    refine ⟨c, fun j hj => ?_⟩
    have := hc j.val (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
    simpa [tN, XN, j.isLt] using this

end FrontierGlue

section FrontierAttain

variable {r : ℕ} {I C : Type*} [Fintype I] [Fintype C]

lemma exists_radius (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ R : ℕ, (0 : ℝ) < R ∧ 2 * k * Real.exp (-(R : ℝ) ^ 2 / 2) ≤ ζ := by
  set L : ℝ := Real.log (2 * (k + 1) / ζ) with hL
  obtain ⟨R, hR⟩ := exists_nat_gt (max 1 (2 * L))
  have hr1 : (1 : ℝ) < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hr2 : 2 * L < R := lt_of_le_of_lt (le_max_right _ _) hR
  refine ⟨R, by linarith, ?_⟩
  have h1 : -(R : ℝ) ^ 2 / 2 ≤ -L := by nlinarith
  have h2 : Real.exp (-(R : ℝ) ^ 2 / 2) ≤ ζ / (2 * (k + 1)) := by
    calc Real.exp (-(R : ℝ) ^ 2 / 2) ≤ Real.exp (-L) := Real.exp_le_exp.mpr h1
      _ = ζ / (2 * (k + 1)) := by
        rw [Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc 2 * k * Real.exp (-(R : ℝ) ^ 2 / 2) ≤ 2 * k * (ζ / (2 * (k + 1))) := by gcongr
    _ = ζ * (k / (k + 1)) := by field_simp
    _ ≤ ζ * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = ζ := mul_one _

open Classical in
/-- **`thm:factor-frontier`, attainability.**  Any positive bracket width is attained by
finite choices of a rational `R` and an integer `N` (`N^r` boxes). -/
theorem factor_box_width_attainable (μ : I → ℝ) (a : I → Fin r → ℝ) (s : I → ℝ)
    (rows : C → Finset I) (t : C → I → ℝ) (hs : ∀ i, 0 ≤ s i) (ha : ∀ i, s i = 0 → a i ≠ 0)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (R : ℚ) (N : ℕ), 0 < R ∧ 0 < N ∧ Fintype.card (Fin r → Fin N) = N ^ r ∧
      qfMinus μ a s rows t R N ≤ factorP r I (factorX μ a s ⁻¹' clauseUnion rows t) ∧
      factorP r I (factorX μ a s ⁻¹' clauseUnion rows t) ≤ qfPlus μ a s rows t R N ∧
      qfPlus μ a s rows t R N ≤ qfMinus μ a s rows t R N + ENNReal.ofReal ζ := by
  obtain ⟨R, hRpos, hRtail⟩ := exists_radius r (half_pos hζ)
  set K : ℝ := ∑ i ∈ Finset.univ.filter (fun i => 0 < s i),
    (∑ k, |a i k|) / (s i * √(2 * Real.pi)) + T0 s rows t * √(r : ℝ) with hK
  have hK0 : 0 ≤ K := by
    refine add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg
      (Finset.sum_nonneg fun k _ => abs_nonneg _) (mul_nonneg (hs i) (Real.sqrt_nonneg _)))
      (by positivity)
  obtain ⟨N, hNgt⟩ := exists_nat_gt (4 * R * K / ζ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hNgt
  have hN : 0 < N := by exact_mod_cast hNpos
  have hw : 2 * (R : ℝ) / N * K ≤ ζ / 2 := by
    rw [div_lt_iff₀ hζ] at hNgt
    have e : 2 * (R : ℝ) / N * K = 2 * R * K / N := by field_simp
    rw [e, div_le_iff₀ hNpos]
    nlinarith
  have hRq : ((R : ℚ) : ℝ) = (R : ℝ) := Rat.cast_natCast R
  rw [← hRq] at hRpos hRtail hw
  obtain ⟨hA, hB⟩ := factor_box_bracket μ a s rows t hRpos hN
  refine ⟨R, N, by exact_mod_cast hRpos, hN, by simp, hA, hB, ?_⟩
  refine (factor_box_width μ a s rows t hs ha hRpos hN).trans ?_
  gcongr
  rw [← hK]
  linarith

end FrontierAttain

end JointRootCert.NewV13e
