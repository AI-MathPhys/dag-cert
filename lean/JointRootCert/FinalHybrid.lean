/-
Audit round 3, final pass: `prop:hybrid-growing-safety` (manuscript, "Anytime validity of the
hybrid structural--statistical certifier"), part (a) proved on a probability space with every
hypothesis of `NewGrow.hybrid_valid` derived, and part (b) with its interval coverage derived.

Modelling choices (all stated in the theorems):

* **Sampling.**  At step `s` the (adaptive, possibly randomised) policy queries a terminal
  `x_s`, predictable with respect to a filtration `ℱ` (`{x_s = z} ∈ ℱ_s`), and observes
  `y_s = μ*(x_s) + η_s`.
* **Noise** ("`σ`-Gaussian noise").  `η_s ∼ N(0, σ²)`, `ℱ_{s+1}`-measurable and independent of
  `ℱ_s`.  Mutual independence of the `η_s` and conditional sub-Gaussianity are derived
  (`iIndepFun_of_filtration`, `CondSubG.of_indep_gaussian`).
* **Linear model with bounded residual.**  `μ*(z) = φ(z)ᵀθ* + δ*(z)`, `‖θ*‖ ≤ B_θ`,
  `|δ*(z)| ≤ ξ̄_work` for all `z` (the hypothesis of part (a)); `|μ*(z)| ≤ U_max` on terminals.
* **Ellipsoid** (budget `δ/2`).  `Θ_t = {θ : ‖θ̂_t - θ‖_{V_t} ≤ β_t}` with the ridge estimate and
  the residual-inflated radius of `thm:growing-separation`(a) at confidence `δ/2`.
* **Per-terminal intervals** (budget `δ/4`).  The manuscript says "Empirical Bernstein /
  sub-Gaussian intervals".  An empirical-Bernstein interval needs bounded observations and is
  not valid under Gaussian noise; the interval proved here is the anytime sub-Gaussian
  (Gaussian-mixture, self-normalised) interval
  `ȳ_t(z) ± σ √((v₀ + N)(2 log(1/α_z) + log((v₀ + N)/v₀))) / N`, `N = N_t(z)`,
  with `α_z = (δ/4) w_z`, `∑_{z ∈ Z*} w_z ≤ 1`, and `[-U_max, U_max]` when `N = 0`.  It is valid
  for every adaptive policy and has width `O(√(log N / N))`.
* **Residual detector** (budget `δ/4`).  `S_t = ∑_{s<t} (|y_s - φ_{x_s}ᵀθ̂_s| -
  β_s‖φ_{x_s}‖_{V_s⁻¹} - ξ̄_work)_+² / σ²` (`θ̂_s, V_s, β_s` use the first `s` observations), and
  the alarm fires at `t ≥ 1` if `S_t > q_t`, where `q_t` is any number with
  `P(χ²_t > q_t) ≤ 3δ / (2π² t²)` (the `χ²_{t, 1 - 3δ/(2π²t²)}` quantile, or the explicit
  Laurent--Massart value `lmQuantile`).  The second alarm fires if some terminal has its
  interval disjoint from its linear interval `φ(z)ᵀθ̂_t ± (β_t‖φ(z)‖_{V_t⁻¹} + ξ̄_work)`.
* **`R^{EB+lin}`** (not defined in the manuscript; this is what
  `run_hybrid_growing_campaign` computes): see `REBlin`, `uHyb`, `lHyb`, `uLin`, `lLin`.
-/
import JointRootCert.NewGrow
import JointRootCert.CloseGrow
import JointRootCert.FinalST
import JointRootCert.GaussianTracking

namespace JointRootCert.FinalHybrid

open Finset Matrix MeasureTheory ProbabilityTheory
open JointRootCert.NewGrow
open scoped Classical

noncomputable section

/-! ## Probability lemmas -/

section Prob

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μP : Measure Ω}

/-- Noise that is adapted (`η_s` is `ℱ_{s+1}`-measurable) and independent of the past
(`η_s ⟂ ℱ_s`) is mutually independent. -/
theorem iIndepFun_of_filtration [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0)
    {η : ℕ → Ω → ℝ} (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hind : ∀ s, Indep (MeasurableSpace.comap (η s) inferInstance) (ℱ s) μP) :
    iIndepFun η μP := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert m S' hmax ih =>
    intro hsets
    have hm : m ∉ S' := fun h => lt_irrefl _ (hmax m h)
    rw [Finset.prod_insert hm, Finset.set_biInter_insert]
    have hA : MeasurableSet[ℱ m] (⋂ i ∈ S', η i ⁻¹' sets i) :=
      S'.measurableSet_biInter (fun i hi =>
        ℱ.mono (Nat.succ_le_of_lt (hmax i hi)) _
          (hη i (hsets i (mem_insert_of_mem hi))))
    have h1 := (Indep_iff _ _ μP).mp (hind m) (η m ⁻¹' sets m) (⋂ i ∈ S', η i ⁻¹' sets i)
      ⟨sets m, hsets m (mem_insert_self _ _), rfl⟩ hA
    rw [h1, ih (fun i hi => hsets i (mem_insert_of_mem hi))]

/-- **The `χ²` union bound over `t ≥ 1`** (`∑_{t ≥ 1} 6/(π² t²) = 1`).  For i.i.d. `N(0, σ²)`
noise and thresholds `q_t` with `P(χ²_t > q_t) ≤ 3δ/(2π² t²)`,
`P(∃ t ≥ 1, ∑_{s<t} η_s²/σ² > q_t) ≤ δ/4`. -/
theorem chi_union [IsProbabilityMeasure μP] {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ)
    {η : ℕ → Ω → ℝ} (hindep : iIndepFun η μP)
    (hlaw : ∀ s, HasLaw (η s) (gaussianReal 0 (Real.toNNReal (σ ^ 2))) μP) (q : ℕ → ℝ)
    (hq : ∀ t : ℕ, 1 ≤ t → chiSqMeasure t (Set.Ioi (q t)) ≤
      ENNReal.ofReal (3 * δ / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2))) :
    μP {ω | ∃ t : ℕ, 1 ≤ t ∧ q t < ∑ s ∈ range t, (η s ω) ^ 2 / σ ^ 2} ≤
      ENNReal.ofReal (δ / 4) := by
  have hg : ∀ s, HasLaw (fun ω => η s ω / σ) (gaussianReal 0 1) μP := by
    intro s
    have h := gaussianReal_div_const (hlaw s) σ
    have e : Real.toNNReal (σ ^ 2) / NNReal.mk (σ ^ 2) (sq_nonneg _) = 1 := by
      have : Real.toNNReal (σ ^ 2) = NNReal.mk (σ ^ 2) (sq_nonneg _) := by
        ext
        simp [Real.coe_toNNReal _ (sq_nonneg σ)]
      rw [this]
      exact div_self (by
        intro h0
        have := congrArg NNReal.toReal h0
        simp at this
        exact hσ.ne' this)
    rw [zero_div, e] at h
    exact h
  have hgi : iIndepFun (fun s ω => η s ω / σ) μP :=
    hindep.comp (fun _ x => x / σ) (fun _ => measurable_id.div_const σ)
  have hE : ∀ k : ℕ, μP {ω | q (k + 1) < ∑ s ∈ range (k + 1), (η s ω) ^ 2 / σ ^ 2} ≤
      ENNReal.ofReal ((3 * δ / (2 * Real.pi ^ 2)) / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hL := hasLaw_sum_sq_chiSq hgi hg (range (k + 1))
    rw [card_range] at hL
    have hset : {ω | q (k + 1) < ∑ s ∈ range (k + 1), (η s ω) ^ 2 / σ ^ 2} =
        (fun ω => ∑ i ∈ range (k + 1), (η i ω / σ) ^ 2) ⁻¹' Set.Ioi (q (k + 1)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, div_pow]
    rw [hset, ← Measure.map_apply_of_aemeasurable hL.aemeasurable measurableSet_Ioi, hL.map_eq]
    refine (hq (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).trans (le_of_eq ?_)
    congr 1
    push_cast
    rw [div_div]
  have hsub : {ω | ∃ t : ℕ, 1 ≤ t ∧ q t < ∑ s ∈ range t, (η s ω) ^ 2 / σ ^ 2} ⊆
      ⋃ k : ℕ, {ω | q (k + 1) < ∑ s ∈ range (k + 1), (η s ω) ^ 2 / σ ^ 2} := by
    rintro ω ⟨t, ht, h⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact Set.mem_iUnion.mpr ⟨k, h⟩
  have hs := hasSum_inv_succ_sq (3 * δ / (2 * Real.pi ^ 2))
  have hnn : ∀ k : ℕ, 0 ≤ (3 * δ / (2 * Real.pi ^ 2)) / ((k : ℝ) + 1) ^ 2 :=
    fun k => by positivity
  calc μP {ω | ∃ t : ℕ, 1 ≤ t ∧ q t < ∑ s ∈ range t, (η s ω) ^ 2 / σ ^ 2}
      ≤ μP (⋃ k : ℕ, {ω | q (k + 1) < ∑ s ∈ range (k + 1), (η s ω) ^ 2 / σ ^ 2}) :=
        measure_mono hsub
    _ ≤ ∑' k : ℕ, μP {ω | q (k + 1) < ∑ s ∈ range (k + 1), (η s ω) ^ 2 / σ ^ 2} :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((3 * δ / (2 * Real.pi ^ 2)) / ((k : ℝ) + 1) ^ 2) :=
        tsum_le_tsum hE
    _ = ENNReal.ofReal (∑' k : ℕ, (3 * δ / (2 * Real.pi ^ 2)) / ((k : ℝ) + 1) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn hs.summable).symm
    _ = ENNReal.ofReal (δ / 4) := by
        rw [hs.tsum_eq]
        congr 1
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
        ring

/-- **An explicit `χ²` threshold (Laurent--Massart).**
`P(χ²_k > k + 2√(k u) + 2u) ≤ exp(-u)` for `u ≥ 0`. -/
theorem chiSq_quantile_LM (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    chiSqMeasure k (Set.Ioi ((k : ℝ) + 2 * Real.sqrt (k * u) + 2 * u)) ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  unfold chiSqMeasure
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hind : iIndepFun (fun (i : Fin k) (x : Fin k → ℝ) => x i)
      (Measure.pi fun _ : Fin k => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have hg : ∀ i : Fin k, HasLaw (fun x : Fin k → ℝ => x i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin k => gaussianReal 0 1) := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i).map_eq⟩
  have h := chiSq_upper_tail hind hg univ hu
  rw [card_univ, Fintype.card_fin] at h
  refine (measure_mono ?_).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr h)
  intro x hx
  exact le_of_lt (Set.mem_Ioi.mp (Set.mem_preimage.mp hx))

/-- The explicit detector threshold `q_t = t + 2√(t u_t) + 2 u_t`,
`u_t = log(2π² t² / (3δ))`. -/
def lmQuantile (δ : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) + 2 * Real.sqrt (t * Real.log (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 / (3 * δ))) +
    2 * Real.log (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 / (3 * δ))

/-- `lmQuantile` is a valid `1 - 3δ/(2π² t²)` upper quantile of `χ²_t` for `0 < δ ≤ 1`. -/
theorem lmQuantile_spec {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℕ) (ht : 1 ≤ t) :
    chiSqMeasure t (Set.Ioi (lmQuantile δ t)) ≤
      ENNReal.ofReal (3 * δ / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2)) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpos : 0 < 2 * Real.pi ^ 2 * (t : ℝ) ^ 2 / (3 * δ) := by positivity
  have hge : 1 ≤ 2 * Real.pi ^ 2 * (t : ℝ) ^ 2 / (3 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [sq_nonneg ((t : ℝ) - 1), sq_nonneg (Real.pi - 3)]
  have h := chiSq_quantile_LM t (Real.log_nonneg hge)
  have e : Real.exp (-Real.log (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 / (3 * δ))) =
      3 * δ / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2) := by
    rw [Real.exp_neg, Real.exp_log hpos, inv_div]
  rw [e] at h
  exact h

end Prob

/-! ## The run: observations, per-terminal anytime intervals -/

section Intervals

variable {Ω V : Type*}

/-- Observation `y_s = μ*(x_s) + η_s`. -/
def obs (μ : V → ℝ) (x : ℕ → Ω → V) (η : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : ℝ := μ (x s ω) + η s ω

/-- `N_t(z)`: number of the first `t` queries made at terminal `z`. -/
def cnt (x : ℕ → Ω → V) (z : V) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ range t, (if x s ω = z then (1 : ℝ) else 0)

/-- Sum of the observations made at terminal `z` among the first `t` queries. -/
def obsSum (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (z : V) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ range t, (if x s ω = z then y s ω else 0)

/-- Anytime sub-Gaussian (mixture) radius
`σ √((v₀ + N)(2 log(1/α) + log((v₀ + N)/v₀))) / N`. -/
def ebRad (σ v0 α N : ℝ) : ℝ :=
  σ * Real.sqrt ((v0 + N) * (2 * Real.log (1 / α) + Real.log ((v0 + N) / v0))) / N

/-- Lower end `l_t^{EB}(z)` of the per-terminal interval (`-U_max` if `z` is unsampled). -/
def lEB (σ v0 Umax : ℝ) (α : V → ℝ) (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (z : V) (t : ℕ)
    (ω : Ω) : ℝ :=
  if cnt x z t ω = 0 then -Umax
  else obsSum x y z t ω / cnt x z t ω - ebRad σ v0 (α z) (cnt x z t ω)

/-- Upper end `u_t^{EB}(z)` of the per-terminal interval (`U_max` if `z` is unsampled). -/
def uEB (σ v0 Umax : ℝ) (α : V → ℝ) (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (z : V) (t : ℕ)
    (ω : Ω) : ℝ :=
  if cnt x z t ω = 0 then Umax
  else obsSum x y z t ω / cnt x z t ω + ebRad σ v0 (α z) (cnt x z t ω)

/-- Failure event of the self-normalised bound for the noise accumulated at terminal `z`. -/
def ebBad (σ v0 : ℝ) (α : V → ℝ) (x : ℕ → Ω → V) (η : ℕ → Ω → ℝ) (z : V) : Set Ω :=
  {ω | ∃ t : ℕ, σ ^ 2 * (2 * Real.log (1 / α z) +
      Real.log ((v0 + ∑ s ∈ range t, (if x s ω = z then (1 : ℝ) else 0) ^ 2) / v0)) ≤
    (∑ s ∈ range t, η s ω * (if x s ω = z then (1 : ℝ) else 0)) ^ 2 /
      (v0 + ∑ s ∈ range t, (if x s ω = z then (1 : ℝ) else 0) ^ 2)}

/-- Off `ebBad z`, the interval of `z` covers `μ*(z)` at every time. -/
lemma eb_det {σ v0 Umax : ℝ} (hσ : 0 < σ) (hv0 : 0 < v0) (μ : V → ℝ) (x : ℕ → Ω → V)
    (η : ℕ → Ω → ℝ) (α : V → ℝ) (z : V) (hU : |μ z| ≤ Umax) (t : ℕ) (ω : Ω)
    (h : ¬ (σ ^ 2 * (2 * Real.log (1 / α z) +
        Real.log ((v0 + ∑ s ∈ range t, (if x s ω = z then (1 : ℝ) else 0) ^ 2) / v0)) ≤
      (∑ s ∈ range t, η s ω * (if x s ω = z then (1 : ℝ) else 0)) ^ 2 /
        (v0 + ∑ s ∈ range t, (if x s ω = z then (1 : ℝ) else 0) ^ 2))) :
    lEB σ v0 Umax α x (obs μ x η) z t ω ≤ μ z ∧ μ z ≤ uEB σ v0 Umax α x (obs μ x η) z t ω := by
  have hsq : ∑ s ∈ range t, (if x s ω = z then (1 : ℝ) else 0) ^ 2 = cnt x z t ω := by
    unfold cnt
    refine sum_congr rfl (fun s _ => ?_)
    split_ifs <;> simp
  rw [hsq] at h
  have hN0 : 0 ≤ cnt x z t ω := sum_nonneg (fun s _ => by split_ifs <;> norm_num)
  have hobs : obsSum x (obs μ x η) z t ω = cnt x z t ω * μ z +
      ∑ s ∈ range t, η s ω * (if x s ω = z then (1 : ℝ) else 0) := by
    unfold obsSum cnt obs
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl (fun s _ => ?_)
    split_ifs with hz
    · rw [hz]
      ring
    · ring
  unfold lEB uEB
  by_cases hN : cnt x z t ω = 0
  · rw [ite_eq_left hN, ite_eq_left hN]
    exact ⟨(abs_le.mp hU).1, (abs_le.mp hU).2⟩
  · rw [ite_eq_right hN, ite_eq_right hN]
    have hNpos : 0 < cnt x z t ω := lt_of_le_of_ne hN0 (Ne.symm hN)
    have h1 := not_le.mp h
    have hvN : 0 < v0 + cnt x z t ω := by positivity
    have h2 : (∑ s ∈ range t, η s ω * (if x s ω = z then (1 : ℝ) else 0)) ^ 2 ≤
        σ ^ 2 * ((v0 + cnt x z t ω) * (2 * Real.log (1 / α z) +
          Real.log ((v0 + cnt x z t ω) / v0))) := by
      have := (div_lt_iff₀ hvN).mp h1
      nlinarith
    have h3 := Real.abs_le_sqrt h2
    rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le] at h3
    have h4 : obsSum x (obs μ x η) z t ω / cnt x z t ω = μ z +
        (∑ s ∈ range t, η s ω * (if x s ω = z then (1 : ℝ) else 0)) / cnt x z t ω := by
      rw [hobs]
      field_simp
    have h5 : |(∑ s ∈ range t, η s ω * (if x s ω = z then (1 : ℝ) else 0)) / cnt x z t ω| ≤
        ebRad σ v0 (α z) (cnt x z t ω) := by
      unfold ebRad
      rw [abs_div, abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right h3 hNpos.le
    rw [h4]
    constructor <;> linarith [(abs_le.mp h5).1, (abs_le.mp h5).2]

variable [Fintype V]

/-- A function of a finitely-valued map with measurable fibres is measurable. -/
lemma measurable_comp_of_fibers {β : Type*} [MeasurableSpace β] {m : MeasurableSpace Ω}
    {x : Ω → V} (hx : ∀ z, MeasurableSet[m] {ω | x ω = z}) (g : V → β) :
    Measurable[m] (fun ω => g (x ω)) := by
  intro T _
  have e : (fun ω => g (x ω)) ⁻¹' T = ⋃ z ∈ (univ.filter (fun z => g z ∈ T)), {ω | x ω = z} := by
    ext ω
    simp
  rw [e]
  exact Finset.measurableSet_biUnion _ (fun z _ => hx z)

variable {m0 : MeasurableSpace Ω} {μP : Measure Ω}

/-- **Simultaneous anytime coverage of the per-terminal intervals under adaptive sampling.**
For every predictable sampling rule and conditionally `σ`-sub-Gaussian noise, with
probability at least `1 - ∑_{z ∈ Zs} α_z`, for all `t` and all `z ∈ Zs`,
`μ*(z) ∈ [l_t^{EB}(z), u_t^{EB}(z)]`.  No feature model is used. -/
theorem eb_coverage_adaptive [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) {σ v0 Umax : ℝ}
    (hσ : 0 < σ) (hv0 : 0 < v0) {η : ℕ → Ω → ℝ} {x : ℕ → Ω → V}
    (hx : ∀ s z, MeasurableSet[ℱ s] {ω | x s ω = z}) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μP (ℱ s) (η s) σ) (μ : V → ℝ) (Zs : Finset V)
    (hU : ∀ z ∈ Zs, |μ z| ≤ Umax) (α : V → ℝ) (hα : ∀ z ∈ Zs, 0 < α z) :
    μP {ω | ∃ t : ℕ, ∃ z ∈ Zs, ¬ (lEB σ v0 Umax α x (obs μ x η) z t ω ≤ μ z ∧
        μ z ≤ uEB σ v0 Umax α x (obs μ x η) z t ω)} ≤ ENNReal.ofReal (∑ z ∈ Zs, α z) := by
  have hB : ∀ z ∈ Zs, μP (ebBad σ v0 α x η z) ≤ ENNReal.ofReal (α z) := fun z hz =>
    self_normalized_scalar ℱ hσ hv0 (hα z hz)
      (φ := fun s ω => if x s ω = z then (1 : ℝ) else 0)
      (fun s => measurable_comp_of_fibers (hx s) (fun v => if v = z then (1 : ℝ) else 0)) hη hsub
  rw [ENNReal.ofReal_sum_of_nonneg (fun z hz => (hα z hz).le)]
  refine (measure_mono ?_).trans
    ((measure_biUnion_finset_le Zs (ebBad σ v0 α x η)).trans (sum_le_sum hB))
  rintro ω ⟨t, z, hz, hbad⟩
  simp only [Set.mem_iUnion]
  refine ⟨z, hz, t, ?_⟩
  by_contra hcon
  exact hbad (eb_det hσ hv0 μ x η α z (hU z hz) t ω hcon)

end Intervals

/-! ## Ridge ellipsoid and the predictive-innovation statistic -/

section Linear

variable {Ω V : Type*} {n : Type*} [Fintype n] [DecidableEq n]

/-- `V_t = λ I + ∑_{s<t} φ(x_s) φ(x_s)ᵀ`. -/
def Vt (lam : ℝ) (φ : V → n → ℝ) (x : ℕ → Ω → V) (t : ℕ) (ω : Ω) : Matrix n n ℝ :=
  ridgeDesign lam (fun s : Fin t => φ (x s ω))

/-- Ridge estimate `θ̂_t = V_t⁻¹ ∑_{s<t} y_s φ(x_s)`. -/
def thetaHat (lam : ℝ) (φ : V → n → ℝ) (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    n → ℝ :=
  (Vt lam φ x t ω)⁻¹ *ᵥ ∑ s : Fin t, y s ω • φ (x s ω)

/-- Residual-inflated radius `β_t = √λ B_θ + σ √(2 log(1/δ') + log(det V_t / λ^d)) + ξ̄ √t`. -/
def betaRob (σ lam δ' B ξw : ℝ) (φ : V → n → ℝ) (x : ℕ → Ω → V) (t : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt lam * B + σ * Real.sqrt (2 * Real.log (1 / δ') +
    Real.log ((Vt lam φ x t ω).det / lam ^ Fintype.card n)) + ξw * Real.sqrt t

/-- The ellipsoid event at time `t`: `θ* ∈ Θ_t`, i.e. `‖θ̂_t - θ*‖_{V_t} ≤ β_t`. -/
def Cov (σ lam δ' B ξw : ℝ) (φ : V → n → ℝ) (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (θs : n → ℝ)
    (t : ℕ) (ω : Ω) : Prop :=
  Real.sqrt ((thetaHat lam φ x y t ω - θs) ⬝ᵥ Vt lam φ x t ω *ᵥ (thetaHat lam φ x y t ω - θs)) ≤
    betaRob σ lam δ' B ξw φ x t ω

/-- Thresholded predictive innovation
`(|y_s - φ(x_s)ᵀθ̂_s| - β_s ‖φ(x_s)‖_{V_s⁻¹} - ξ̄_work)_+` (computed before the update). -/
def innov (σ lam δ' B ξw : ℝ) (φ : V → n → ℝ) (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (s : ℕ)
    (ω : Ω) : ℝ :=
  max (|y s ω - φ (x s ω) ⬝ᵥ thetaHat lam φ x y s ω| -
    betaRob σ lam δ' B ξw φ x s ω * Real.sqrt (qinv (Vt lam φ x s ω) (φ (x s ω))) - ξw) 0

/-- The residual-test statistic `S_t = ∑_{s<t} innov_s² / σ²`. -/
def Sstat (σ lam δ' B ξw : ℝ) (φ : V → n → ℝ) (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  ∑ s ∈ range t, (innov σ lam δ' B ξw φ x y s ω) ^ 2 / σ ^ 2

/-- On the ellipsoid event at step `s`, the thresholded innovation is dominated by the
noise. -/
lemma innov_sq_le {σ lam δ' B ξw : ℝ} (hlam : 0 < lam) (φ : V → n → ℝ) (x : ℕ → Ω → V)
    (η : ℕ → Ω → ℝ) (θs : n → ℝ) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ z, |δs z| ≤ ξw) (s : ℕ) (ω : Ω)
    (hcov : Cov σ lam δ' B ξw φ x (obs μ x η) θs s ω) :
    (innov σ lam δ' B ξw φ x (obs μ x η) s ω) ^ 2 ≤ (η s ω) ^ 2 := by
  have h := innovation_le (ridgeDesign_coercive lam (fun i : Fin s => φ (x i ω))) hlam θs
    (thetaHat lam φ x (obs μ x η) s ω) (φ (x s ω)) hcov (η := η s ω) (hδs (x s ω))
  rw [← hμ (x s ω)] at h
  exact h

/-- On the ellipsoid events up to `t`, `S_t ≤ ∑_{s<t} η_s² / σ²`. -/
lemma Sstat_le {σ lam δ' B ξw : ℝ} (hlam : 0 < lam) (φ : V → n → ℝ) (x : ℕ → Ω → V)
    (η : ℕ → Ω → ℝ) (θs : n → ℝ) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ z, |δs z| ≤ ξw) (t : ℕ) (ω : Ω)
    (hcov : ∀ s, Cov σ lam δ' B ξw φ x (obs μ x η) θs s ω) :
    Sstat σ lam δ' B ξw φ x (obs μ x η) t ω ≤ ∑ s ∈ range t, (η s ω) ^ 2 / σ ^ 2 :=
  sum_le_sum (fun s _ => div_le_div_of_nonneg_right
    (innov_sq_le hlam φ x η θs δs μ hμ hδs s ω (hcov s)) (sq_nonneg σ))

variable [Fintype V] {m0 : MeasurableSpace Ω} {μP : Measure Ω}

/-- **Ellipsoid branch.**  With probability at least `1 - δ'`, `θ* ∈ Θ_t` for all `t`
(`misspec_radius_whp` for the adaptive terminal-sampling model). -/
theorem ellipsoid_whp [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) {σ lam δ' B ξw : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hδ' : 0 < δ') (hB : 0 ≤ B) (hξ : 0 ≤ ξw)
    {η : ℕ → Ω → ℝ} {x : ℕ → Ω → V} (hx : ∀ s z, MeasurableSet[ℱ s] {ω | x s ω = z})
    (hη : ∀ s, Measurable[ℱ (s + 1)] (η s)) (hsub : ∀ s, CondSubG μP (ℱ s) (η s) σ)
    (φ : V → n → ℝ) (θs : n → ℝ) (hθ : θs ⬝ᵥ θs ≤ B ^ 2) (δs μ : V → ℝ)
    (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z) (hδs : ∀ z, |δs z| ≤ ξw) :
    μP {ω | ∃ t : ℕ, ¬ Cov σ lam δ' B ξw φ x (obs μ x η) θs t ω} ≤ ENNReal.ofReal δ' := by
  have hfeat : ∀ s, Measurable[ℱ s] (fun ω => φ (x s ω)) :=
    fun s => measurable_comp_of_fibers (hx s) φ
  refine (measure_mono ?_).trans (misspec_radius_whp ℱ hσ hlam hδ' hB hξ
    (fun s ω => δs (x s ω)) θs hθ (fun s ω => hδs _) hfeat hη hsub)
  rintro ω ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have h := not_le.mp ht
  unfold thetaHat betaRob Vt obs at h
  simp only [hμ] at h
  exact h

end Linear

/-! ## The bound `R^{EB+lin}` and its deterministic soundness -/

section Det

variable {V A : Type*} [Fintype V] {G : Implicit V A} {n : Type*} [Fintype n] [DecidableEq n]

/-- Linear upper bound of an outside sink `v`, in split-envelope form:
`u^{lin}(v) = xopt(v)ᵀθ̂ + β‖xopt(v)‖_{V⁻¹} + s(v) + ξ̄(v)`, where the slack `s(v)` dominates
`sup_{x ∈ Φ̂(v)} [(x - xopt)ᵀθ̂ + β‖x - xopt‖_{V⁻¹}]` (`SlackSound`).  For a terminal
(`Φ̂(v) = {φ(v)}`, `xopt = φ(v)`, `s = 0`) this is `φ(v)ᵀθ̂ + β‖φ(v)‖_{V⁻¹} + ξ̄(v)`. -/
def uLin (θh : n → ℝ) (Vm : Matrix n n ℝ) (β : ℝ) (ξ : V → ℝ) (xopt : V → n → ℝ)
    (sl : V → ℝ) (v : V) : ℝ :=
  xopt v ⬝ᵥ θh + β * Real.sqrt (qinv Vm (xopt v)) + sl v + ξ v

/-- Linear lower bound of a materialised terminal:
`l^{lin}(y) = φ(y)ᵀθ̂ - β‖φ(y)‖_{V⁻¹} - ξ̄(y)`. -/
def lLin (θh : n → ℝ) (Vm : Matrix n n ℝ) (β : ℝ) (ξ : V → ℝ) (φ : V → n → ℝ) (y : V) : ℝ :=
  φ y ⬝ᵥ θh - β * Real.sqrt (qinv Vm (φ y)) - ξ y

/-- The structural slack of every outside sink is sound. -/
def SlackSound (P : Prefix G) (a : A) (Φ : V → Set (n → ℝ)) (θh : n → ℝ) (Vm : Matrix n n ℝ)
    (β : ℝ) (xopt : V → n → ℝ) (sl : V → ℝ) : Prop :=
  ∀ v ∈ P.O a, ∀ x ∈ Φ v, (x - xopt v) ⬝ᵥ θh + β * Real.sqrt (qinv Vm (x - xopt v)) ≤ sl v

/-- Model-free upper bound of a sink: the interval end `u^{EB}(v)` at a materialised terminal,
the global ceiling `U_max` at an unexpanded frontier node. -/
def uFb (G : Implicit V A) (Umax : ℝ) (uE : V → ℝ) (v : V) : ℝ :=
  if v ∈ G.term then uE v else Umax

/-- Hybrid upper bound of an outside sink: `min(u^{EB}(v), u^{lin}(v))` at a terminal,
`min(U_max, u^{lin}(v))` at a frontier node. -/
def uHyb (G : Implicit V A) (Umax : ℝ) (uE ul : V → ℝ) (v : V) : ℝ := min (uFb G Umax uE v) (ul v)

/-- Hybrid lower bound of an inside terminal: `max(l^{EB}(y), l^{lin}(y))`. -/
def lHyb (lE ll : V → ℝ) (y : V) : ℝ := max (lE y) (ll y)

/-- `[max_{v outside} ub(v) - max_{y ∈ T_t(a)} lb(y)]_+` (`0` if there is no outside sink). -/
def intervalRegret (P : Prefix G) (a : A) (hT : (P.Ta a).Nonempty) (ub lb : V → ℝ) : ℝ :=
  if hO : (P.O a).Nonempty then max 0 ((P.O a).sup' hO ub - (P.Ta a).sup' hT lb) else 0

/-- **Definition of `R_t^{EB+lin}(a)`** (the manuscript uses it without defining it; this is
the quantity computed by `run_hybrid_growing_campaign`):
`R^{EB+lin}(a) = [max_{v ∈ (T_t∖T_t(a)) ∪ (F_t∖F_t(a))} ū(v) - max_{y ∈ T_t(a)} l̲(y)]_+`,
`ū(v) = min(u^{EB}(v), u^{lin}(v))` for a terminal `v`, `ū(v) = min(U_max, u^{lin}(v))` for a
frontier node `v`, and `l̲(y) = max(l^{EB}(y), l^{lin}(y))`. -/
def REBlin (P : Prefix G) (a : A) (hT : (P.Ta a).Nonempty) (Umax : ℝ) (uE lE : V → ℝ)
    (θh : n → ℝ) (Vm : Matrix n n ℝ) (β : ℝ) (ξ : V → ℝ) (φ : V → n → ℝ) (xopt : V → n → ℝ)
    (sl : V → ℝ) : ℝ :=
  intervalRegret P a hT (uHyb G Umax uE (uLin θh Vm β ξ xopt sl)) (lHyb lE (lLin θh Vm β ξ φ))

/-- The fallback bound of part (b): per-terminal intervals plus the global ceiling `U_max` on
frontier nodes, `[max_{v outside} (u^{EB}(v) or U_max) - max_{y ∈ T_t(a)} l^{EB}(y)]_+`. -/
def Rfb (P : Prefix G) (a : A) (hT : (P.Ta a).Nonempty) (Umax : ℝ) (uE lE : V → ℝ) : ℝ :=
  intervalRegret P a hT (uFb G Umax uE) lE

/-- Soundness of an interval regret bound (`NewGrow.interval_sound` for the explicit value). -/
theorem intervalRegret_sound (P : Prefix G) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (μ ub lb : V → ℝ) (a : A) (hub : ∀ v ∈ P.O a, ∀ z ∈ G.Zof v, μ z ≤ ub v)
    (hlb : ∀ y ∈ P.Ta a, lb y ≤ μ y) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty)
    (hT : (P.Ta a).Nonempty) : trueRegret G μ a hZ hS ≤ intervalRegret P a hT ub lb := by
  refine interval_sound P hroot μ ub lb a hub hlb hZ hS hT ?_ ?_
  · unfold intervalRegret
    split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  · intro v hv
    have hO : (P.O a).Nonempty := ⟨v, hv⟩
    unfold intervalRegret
    rw [dite_eq_left hO]
    exact (sub_le_sub_right (le_sup' ub hv) _).trans (le_max_right _ _)

lemma uFb_sound (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u) (μ : V → ℝ) {Umax : ℝ}
    (hU : ∀ z ∈ G.term, μ z ≤ Umax) (uE : V → ℝ) (hE : ∀ z ∈ G.term, μ z ≤ uE z) (v : V) :
    ∀ z ∈ G.Zof v, μ z ≤ uFb G Umax uE v := by
  intro z hz
  have hz' : z ∈ G.term ∧ G.Reach v z := by simpa [Implicit.Zof] using hz
  unfold uFb
  by_cases hv : v ∈ G.term
  · have hzv : z = v := by
      rcases Relation.ReflTransGen.cases_head hz'.2 with h | ⟨c, hc, -⟩
      · exact h.symm
      · exact absurd hc (hleaf v hv c)
    simp only [hv, ↓reduceIte]
    rw [hzv]
    exact hE v hv
  · simp only [hv, ↓reduceIte]
    exact hU z hz'.1

lemma uLin_sound {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    (θs θh : n → ℝ) {β : ℝ} (hcov : Real.sqrt ((θh - θs) ⬝ᵥ Vm *ᵥ (θh - θs)) ≤ β)
    (φ : V → n → ℝ) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z) (P : Prefix G) (a : A)
    (Φ : V → Set (n → ℝ)) (ξ : V → ℝ)
    (hsound : ∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v) (xopt : V → n → ℝ)
    (sl : V → ℝ) (hslack : SlackSound P a Φ θh Vm β xopt sl) :
    ∀ v ∈ P.O a, ∀ z ∈ G.Zof v, μ z ≤ uLin θh Vm β ξ xopt sl v := by
  intro v hv z hz
  have hvs : P.sink v := by
    have : P.sink v ∧ ¬ P.reach a v := by simpa [Prefix.O] using hv
    exact this.1
  obtain ⟨hφ, hδ⟩ := hsound v hvs z hz
  have hβ : 0 ≤ β := (Real.sqrt_nonneg _).trans hcov
  have h1 := width_le hV hlam hcov (φ z)
  rw [dotProduct_sub] at h1
  have h2 := hslack v hv (φ z) hφ
  have h3 : Real.sqrt (qinv Vm (φ z)) ≤
      Real.sqrt (qinv Vm (φ z - xopt v)) + Real.sqrt (qinv Vm (xopt v)) := by
    have := hV.sqrt_qinv_add_le hlam (φ z - xopt v) (xopt v)
    rwa [sub_add_cancel] at this
  have h4 : φ z ⬝ᵥ θh = (φ z - xopt v) ⬝ᵥ θh + xopt v ⬝ᵥ θh := by
    rw [sub_dotProduct]
    ring
  have h5 := mul_le_mul_of_nonneg_left h3 hβ
  unfold uLin
  rw [hμ z]
  linarith [(abs_le.mp h1).1, (abs_le.mp hδ).2]

omit [Fintype V] in
lemma lLin_sound {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    (θs θh : n → ℝ) {β : ℝ} (hcov : Real.sqrt ((θh - θs) ⬝ᵥ Vm *ᵥ (θh - θs)) ≤ β)
    (φ : V → n → ℝ) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z) (ξ : V → ℝ) (y : V)
    (hy : |δs y| ≤ ξ y) : lLin θh Vm β ξ φ y ≤ μ y := by
  have h1 := width_le hV hlam hcov (φ y)
  rw [dotProduct_sub] at h1
  unfold lLin
  rw [hμ y]
  linarith [(abs_le.mp h1).2, (abs_le.mp hy).1]

/-- Failure of the growing (linear split-envelope) certificate at a given state: some
prefix-DAG with sound envelopes has a certificate `R̂^{grow}(a) ≤ ε` although `r*(a) > ε`. -/
def GrowFailAt (G : Implicit V A) (φ : V → n → ℝ) (δs μ : V → ℝ) (θh : n → ℝ)
    (Vm : Matrix n n ℝ) (β : ℝ) : Prop :=
  ∃ (P : Prefix G) (Φ : V → Set (n → ℝ)) (ξ : V → ℝ) (a : A) (ε : ℝ) (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar a).Nonempty),
    (∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v) ∧ 0 ≤ ε ∧
      GrowCert P φ Φ ξ θh Vm β a ε ∧ ε < trueRegret G μ a hZ hS

/-- Failure of `R^{EB+lin}` at a given state: on some prefix-DAG with sound envelopes and
sound slacks, `R^{EB+lin}(a) < r*(a)`. -/
def EBlinFailAt (G : Implicit V A) (φ : V → n → ℝ) (δs μ : V → ℝ) (Umax : ℝ) (θh : n → ℝ)
    (Vm : Matrix n n ℝ) (β : ℝ) (uE lE : V → ℝ) : Prop :=
  ∃ (P : Prefix G) (Φ : V → Set (n → ℝ)) (ξ : V → ℝ) (a : A) (xopt : V → n → ℝ) (sl : V → ℝ)
    (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) (hT : (P.Ta a).Nonempty),
    (∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v) ∧
      SlackSound P a Φ θh Vm β xopt sl ∧
      REBlin P a hT Umax uE lE θh Vm β ξ φ xopt sl < trueRegret G μ a hZ hS

/-- Failure of the fallback bound at a given state: `R^{fb}(a) < r*(a)` on some prefix-DAG. -/
def FbFailAt (G : Implicit V A) (μ : V → ℝ) (Umax : ℝ) (uE lE : V → ℝ) : Prop :=
  ∃ (P : Prefix G) (a : A) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty)
    (hT : (P.Ta a).Nonempty), Rfb P a hT Umax uE lE < trueRegret G μ a hZ hS

/-- The interval-disjointness alarm at a given state: some terminal has its per-terminal
interval disjoint from its linear interval `φ(z)ᵀθ̂ ± (β‖φ(z)‖_{V⁻¹} + ξ̄_work)`. -/
def AlarmDisjAt (G : Implicit V A) (φ : V → n → ℝ) (ξw : ℝ) (θh : n → ℝ) (Vm : Matrix n n ℝ)
    (β : ℝ) (uE lE : V → ℝ) : Prop :=
  ∃ z ∈ G.term, uE z < φ z ⬝ᵥ θh - β * Real.sqrt (qinv Vm (φ z)) - ξw ∨
    φ z ⬝ᵥ θh + β * Real.sqrt (qinv Vm (φ z)) + ξw < lE z

/-- On the ellipsoid event the growing certificate is sound (`growCert_sound`). -/
theorem grow_ok (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z) {Vm : Matrix n n ℝ}
    {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam) (θs θh : n → ℝ) {β : ℝ}
    (hcov : Real.sqrt ((θh - θs) ⬝ᵥ Vm *ᵥ (θh - θs)) ≤ β) (φ : V → n → ℝ) (δs μ : V → ℝ)
    (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z) : ¬ GrowFailAt G φ δs μ θh Vm β := by
  rintro ⟨P, Φ, ξ, a, ε, hZ, hS, hsound, hε, hcert, hlt⟩
  exact absurd hlt (not_lt.mpr
    (growCert_sound P hroot hV hlam θs θh hcov φ Φ ξ δs μ hμ hsound a hε hcert hZ hS))

/-- **Deterministic soundness of `R^{EB+lin}`.**  On the ellipsoid event and the interval
coverage event, `r*(a) ≤ R^{EB+lin}(a)` on every prefix-DAG with sound envelopes. -/
theorem eblin_ok (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u) {Vm : Matrix n n ℝ} {lam : ℝ}
    (hV : Coercive Vm lam) (hlam : 0 < lam) (θs θh : n → ℝ) {β : ℝ}
    (hcov : Real.sqrt ((θh - θs) ⬝ᵥ Vm *ᵥ (θh - θs)) ≤ β) (φ : V → n → ℝ) (δs μ : V → ℝ)
    (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z) {Umax : ℝ} (hU : ∀ z ∈ G.term, μ z ≤ Umax)
    (uE lE : V → ℝ) (hEB : ∀ z ∈ G.term, lE z ≤ μ z ∧ μ z ≤ uE z) :
    ¬ EBlinFailAt G φ δs μ Umax θh Vm β uE lE := by
  rintro ⟨P, Φ, ξ, a, xopt, sl, hZ, hS, hT, hsound, hslack, hlt⟩
  refine absurd hlt (not_lt.mpr (intervalRegret_sound P hroot μ _ _ a ?_ ?_ hZ hS hT))
  · intro v hv z hz
    exact le_min (uFb_sound hleaf μ hU uE (fun z hz => (hEB z hz).2) v z hz)
      (uLin_sound hV hlam θs θh hcov φ δs μ hμ P a Φ ξ hsound xopt sl hslack v hv z hz)
  · intro y hy
    have hy' : P.sink y ∧ y ∈ G.term ∧ P.reach a y := by simpa [Prefix.Ta] using hy
    have hyy : y ∈ G.Zof y := by
      simp only [Implicit.Zof, mem_filter, mem_univ, true_and]
      exact ⟨hy'.2.1, Relation.ReflTransGen.refl⟩
    exact max_le (hEB y hy'.2.1).1
      (lLin_sound hV hlam θs θh hcov φ δs μ hμ ξ y (hsound y hy'.1 y hyy).2)

/-- **Deterministic soundness of the fallback bound**: only the interval coverage is used. -/
theorem fb_ok (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u) (μ : V → ℝ) {Umax : ℝ}
    (hU : ∀ z ∈ G.term, μ z ≤ Umax) (uE lE : V → ℝ)
    (hEB : ∀ z ∈ G.term, lE z ≤ μ z ∧ μ z ≤ uE z) : ¬ FbFailAt G μ Umax uE lE := by
  rintro ⟨P, a, hZ, hS, hT, hlt⟩
  refine absurd hlt (not_lt.mpr (intervalRegret_sound P hroot μ _ _ a ?_ ?_ hZ hS hT))
  · intro v _ z hz
    exact uFb_sound hleaf μ hU uE (fun z hz => (hEB z hz).2) v z hz
  · intro y hy
    have hy' : P.sink y ∧ y ∈ G.term ∧ P.reach a y := by simpa [Prefix.Ta] using hy
    exact (hEB y hy'.2.1).1

omit [Fintype V] in
/-- On the ellipsoid event and the interval coverage event no terminal has disjoint
intervals: both intervals contain `μ*(z)`. -/
theorem disj_ok {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    (θs θh : n → ℝ) {β : ℝ} (hcov : Real.sqrt ((θh - θs) ⬝ᵥ Vm *ᵥ (θh - θs)) ≤ β)
    (φ : V → n → ℝ) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z) {ξw : ℝ}
    (hδs : ∀ z, |δs z| ≤ ξw) (uE lE : V → ℝ) (hEB : ∀ z ∈ G.term, lE z ≤ μ z ∧ μ z ≤ uE z) :
    ¬ AlarmDisjAt G φ ξw θh Vm β uE lE := by
  rintro ⟨z, hz, h⟩
  have h1 := width_le hV hlam hcov (φ z)
  rw [dotProduct_sub] at h1
  have h2 := hEB z hz
  rw [hμ z] at h2
  have h3 := abs_le.mp (hδs z)
  have h4 := abs_le.mp h1
  rcases h with h | h <;> linarith

end Det

/-! ## Proposition `prop:hybrid-growing-safety` -/

/-- Parameters of the hybrid certifier: noise scale `σ`, ridge `λ`, norm bound `B_θ`, working
residual `ξ̄_work`, error budget `δ`, mixture scale `v₀` of the per-terminal intervals and
payoff bound `U_max`. -/
structure Params where
  σ : ℝ
  lam : ℝ
  B : ℝ
  ξw : ℝ
  δ : ℝ
  v0 : ℝ
  Umax : ℝ

section Main

variable {Ω V A : Type*} [Fintype V] {n : Type*} [Fintype n] [DecidableEq n]

/-- The residual-test alarm at time `t ≥ 1`: `S_t > q_t`. -/
def AlarmChi (c : Params) (φ : V → n → ℝ) (q : ℕ → ℝ) (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (t : ℕ)
    (ω : Ω) : Prop :=
  1 ≤ t ∧ q t < Sstat c.σ c.lam (c.δ / 2) c.B c.ξw φ x y t ω

/-- The interval-disjointness alarm at time `t`. -/
def AlarmDisj (c : Params) (G : Implicit V A) (φ : V → n → ℝ) (w : V → ℝ) (x : ℕ → Ω → V)
    (y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Prop :=
  AlarmDisjAt G φ c.ξw (thetaHat c.lam φ x y t ω) (Vt c.lam φ x t ω)
    (betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω)
    (fun z => uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x y z t ω)
    (fun z => lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x y z t ω)

/-- Failure of the fallback bound at time `t`. -/
def FbFail (c : Params) (G : Implicit V A) (μ : V → ℝ) (w : V → ℝ) (x : ℕ → Ω → V)
    (y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Prop :=
  FbFailAt G μ c.Umax
    (fun z => uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x y z t ω)
    (fun z => lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x y z t ω)

/-- Failure of the hybrid bound `R^{hyb} = min(R̂^{grow}, R^{EB+lin})` at time `t`: one of the
two components is below `r*(a)` for some prefix-DAG with sound envelopes and some action. -/
def HybFail (c : Params) (G : Implicit V A) (φ : V → n → ℝ) (δs μ : V → ℝ) (w : V → ℝ)
    (x : ℕ → Ω → V) (y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Prop :=
  GrowFailAt G φ δs μ (thetaHat c.lam φ x y t ω) (Vt c.lam φ x t ω)
      (betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω) ∨
    EBlinFailAt G φ δs μ c.Umax (thetaHat c.lam φ x y t ω) (Vt c.lam φ x t ω)
      (betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω)
      (fun z => uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x y z t ω)
      (fun z => lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x y z t ω)

variable {m0 : MeasurableSpace Ω} {μP : Measure Ω}

/-- **Proposition `prop:hybrid-growing-safety`(b), with the interval coverage derived.**
No linear model: arbitrary terminal means with `|μ*(z)| ≤ U_max`, any predictable adaptive
sampling rule, conditionally `σ`-sub-Gaussian noise.  With probability at least `1 - δ/4`,
at every time, on every prefix-DAG and for every root action, the fallback bound
`[max_{v outside} (u_t^{EB}(v) or U_max) - max_{y ∈ T_t(a)} l_t^{EB}(y)]_+` dominates `r*(a)`.
This discharges the hypothesis `hEB` of `NewGrow.hybrid_fallback_valid`. -/
theorem fallback_anytime_valid [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) (c : Params)
    (hσ : 0 < c.σ) (hδ : 0 < c.δ) (hv0 : 0 < c.v0) {η : ℕ → Ω → ℝ} {x : ℕ → Ω → V}
    (hx : ∀ s z, MeasurableSet[ℱ s] {ω | x s ω = z}) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μP (ℱ s) (η s) c.σ) (G : Implicit V A)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z) (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u)
    (μ : V → ℝ) (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax) (w : V → ℝ) (hw : ∀ z ∈ G.term, 0 < w z)
    (hw1 : ∑ z ∈ G.Zall, w z ≤ 1) :
    μP {ω | ∃ t : ℕ, FbFail c G μ w x (obs μ x η) t ω} ≤ ENNReal.ofReal (c.δ / 4) := by
  have hmem : ∀ z, z ∈ G.Zall ↔ z ∈ G.term := fun z => by simp [Implicit.Zall]
  have heb := eb_coverage_adaptive ℱ hσ hv0 hx hη hsub μ G.Zall (Umax := c.Umax)
    (fun z hz => hU z ((hmem z).mp hz)) (fun z => c.δ / 4 * w z)
    (fun z hz => mul_pos (by positivity) (hw z ((hmem z).mp hz)))
  have hsum : ∑ z ∈ G.Zall, c.δ / 4 * w z ≤ c.δ / 4 := by
    rw [← mul_sum]
    nlinarith
  refine (measure_mono ?_).trans (heb.trans (ENNReal.ofReal_le_ofReal hsum))
  rintro ω ⟨t, ht⟩
  by_contra hcon
  refine fb_ok hroot hleaf μ (fun z hz => (abs_le.mp (hU z hz)).2) _ _ ?_ ht
  intro z hz
  by_contra h
  exact hcon ⟨t, z, (hmem z).mpr hz, h⟩

/-- **Proposition `prop:hybrid-growing-safety`(a), on a probability space, nothing assumed
about the three events.**

Model: adaptive predictable terminal queries `x_s`, observations `y_s = μ*(x_s) + η_s`, noise
`η_s ∼ N(0, σ²)` adapted and independent of the past, `μ*(z) = φ(z)ᵀθ* + δ*(z)` with
`‖θ*‖ ≤ B_θ`, `|δ*(z)| ≤ ξ̄_work` globally and `|μ*(z)| ≤ U_max`; thresholds `q_t` with
`P(χ²_t > q_t) ≤ 3δ/(2π² t²)`; interval weights `w_z > 0`, `∑_{z ∈ Z*} w_z ≤ 1`.

Conclusion: with probability at least `1 - δ`, simultaneously for all `t`:
* neither detector fires (false-alarm probability at most `δ`): `S_t ≤ q_t` and no terminal
  has disjoint intervals;
* the hybrid bound is valid: on every prefix-DAG with sound envelopes, for every action and
  every `ε ≥ 0`, a certificate `R̂_t^{grow}(a) ≤ ε` implies `r*(a) ≤ ε`, and
  `r*(a) ≤ R_t^{EB+lin}(a)`; hence `r*(a) ≤ min(R̂_t^{grow}(a), R_t^{EB+lin}(a))`;
* the fallback bound is valid, so the certificate returned by the hybrid rule (the hybrid
  bound while no alarm has fired, the fallback bound afterwards) is valid at every time.

The three failure events are the ellipsoid (`ellipsoid_whp`, `δ/2`), the per-terminal
intervals (`eb_coverage_adaptive`, `δ/4`) and the `χ²` noise envelope (`chi_union`, `δ/4`);
the three implications assumed by `NewGrow.hybrid_valid` are `grow_ok`, `eblin_ok`,
`Sstat_le` + `disj_ok`. -/
theorem hybrid_anytime_valid [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) (c : Params)
    (hσ : 0 < c.σ) (hlam : 0 < c.lam) (hδ : 0 < c.δ) (hB : 0 ≤ c.B) (hξ : 0 ≤ c.ξw)
    (hv0 : 0 < c.v0) {η : ℕ → Ω → ℝ} {x : ℕ → Ω → V}
    (hx : ∀ s z, MeasurableSet[ℱ s] {ω | x s ω = z}) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hlaw : ∀ s, μP.map (η s) = gaussianReal 0 (Real.toNNReal (c.σ ^ 2)))
    (hind : ∀ s, Indep (MeasurableSpace.comap (η s) inferInstance) (ℱ s) μP)
    (G : Implicit V A) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u) (φ : V → n → ℝ) (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ c.B ^ 2) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ z, |δs z| ≤ c.ξw) (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax) (w : V → ℝ)
    (hw : ∀ z ∈ G.term, 0 < w z) (hw1 : ∑ z ∈ G.Zall, w z ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ t : ℕ, 1 ≤ t → chiSqMeasure t (Set.Ioi (q t)) ≤
      ENNReal.ofReal (3 * c.δ / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2))) :
    μP {ω | ∃ t : ℕ, AlarmChi c φ q x (obs μ x η) t ω ∨ AlarmDisj c G φ w x (obs μ x η) t ω ∨
        HybFail c G φ δs μ w x (obs μ x η) t ω ∨ FbFail c G μ w x (obs μ x η) t ω} ≤
      ENNReal.ofReal c.δ := by
  have hmem : ∀ z, z ∈ G.Zall ↔ z ∈ G.term := fun z => by simp [Implicit.Zall]
  have hηm : ∀ s, Measurable (η s) := fun s => (hη s).mono (ℱ.le _) le_rfl
  have hsub : ∀ s, CondSubG μP (ℱ s) (η s) c.σ := by
    intro s
    have h := CondSubG.of_indep_gaussian (hηm s) (hlaw s) (ℱ.le s) (hind s)
    rwa [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hσ.le] at h
  have hindep := iIndepFun_of_filtration ℱ hη hind
  have hlin := ellipsoid_whp ℱ hσ hlam (half_pos hδ) hB hξ hx hη hsub φ θs hθ δs μ hμ hδs
  have heb := eb_coverage_adaptive ℱ hσ hv0 hx hη hsub μ G.Zall (Umax := c.Umax)
    (fun z hz => hU z ((hmem z).mp hz)) (fun z => c.δ / 4 * w z)
    (fun z hz => mul_pos (by positivity) (hw z ((hmem z).mp hz)))
  have hsum : ∑ z ∈ G.Zall, c.δ / 4 * w z ≤ c.δ / 4 := by
    rw [← mul_sum]
    nlinarith
  have heb' := heb.trans (ENNReal.ofReal_le_ofReal hsum)
  have hchi := chi_union hσ hδ.le hindep (fun s => ⟨(hηm s).aemeasurable, hlaw s⟩) q hq
  have hsubset : {ω | ∃ t : ℕ, AlarmChi c φ q x (obs μ x η) t ω ∨
        AlarmDisj c G φ w x (obs μ x η) t ω ∨ HybFail c G φ δs μ w x (obs μ x η) t ω ∨
        FbFail c G μ w x (obs μ x η) t ω} ⊆
      {ω | ∃ t : ℕ, ¬ Cov c.σ c.lam (c.δ / 2) c.B c.ξw φ x (obs μ x η) θs t ω} ∪
      ({ω | ∃ t : ℕ, ∃ z ∈ G.Zall,
          ¬ (lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω ≤ μ z ∧
            μ z ≤ uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω)} ∪
        {ω | ∃ t : ℕ, 1 ≤ t ∧ q t < ∑ s ∈ range t, (η s ω) ^ 2 / c.σ ^ 2}) := by
    rintro ω ⟨t, ht⟩
    by_contra hcon
    have h1 : ∀ s, Cov c.σ c.lam (c.δ / 2) c.B c.ξw φ x (obs μ x η) θs s ω := by
      intro s
      by_contra h
      exact hcon (Or.inl ⟨s, h⟩)
    have h2 : ∀ z ∈ G.term,
        lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω ≤ μ z ∧
          μ z ≤ uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω := by
      intro z hz
      by_contra h
      exact hcon (Or.inr (Or.inl ⟨t, z, (hmem z).mpr hz, h⟩))
    have h3 : ¬ (1 ≤ t ∧ q t < ∑ s ∈ range t, (η s ω) ^ 2 / c.σ ^ 2) :=
      fun h => hcon (Or.inr (Or.inr ⟨t, h⟩))
    have hV : Coercive (Vt c.lam φ x t ω) c.lam := ridgeDesign_coercive _ _
    have hUm : ∀ z ∈ G.term, μ z ≤ c.Umax := fun z hz => (abs_le.mp (hU z hz)).2
    rcases ht with h | h | h | h
    · exact h3 ⟨h.1, lt_of_lt_of_le h.2 (Sstat_le hlam φ x η θs δs μ hμ hδs t ω h1)⟩
    · exact disj_ok hV hlam θs _ (h1 t) φ δs μ hμ hδs _ _ h2 h
    · rcases h with h | h
      · exact grow_ok hroot hV hlam θs _ (h1 t) φ δs μ hμ h
      · exact eblin_ok hroot hleaf hV hlam θs _ (h1 t) φ δs μ hμ hUm _ _ h2 h
    · exact fb_ok hroot hleaf μ hUm _ _ h2 h
  have h := (measure_mono hsubset).trans ((measure_union_le _ _).trans
    (add_le_add hlin ((measure_union_le _ _).trans (add_le_add heb' hchi))))
  refine h.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **`prop:hybrid-growing-safety`(a) with the explicit Laurent--Massart threshold**
`q_t = t + 2√(t u_t) + 2u_t`, `u_t = log(2π² t²/(3δ))`, `0 < δ ≤ 1`: no quantile hypothesis. -/
theorem hybrid_anytime_valid_explicit [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0)
    (c : Params) (hσ : 0 < c.σ) (hlam : 0 < c.lam) (hδ : 0 < c.δ) (hδ1 : c.δ ≤ 1)
    (hB : 0 ≤ c.B) (hξ : 0 ≤ c.ξw) (hv0 : 0 < c.v0) {η : ℕ → Ω → ℝ} {x : ℕ → Ω → V}
    (hx : ∀ s z, MeasurableSet[ℱ s] {ω | x s ω = z}) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hlaw : ∀ s, μP.map (η s) = gaussianReal 0 (Real.toNNReal (c.σ ^ 2)))
    (hind : ∀ s, Indep (MeasurableSpace.comap (η s) inferInstance) (ℱ s) μP)
    (G : Implicit V A) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u) (φ : V → n → ℝ) (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ c.B ^ 2) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ z, |δs z| ≤ c.ξw) (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax) (w : V → ℝ)
    (hw : ∀ z ∈ G.term, 0 < w z) (hw1 : ∑ z ∈ G.Zall, w z ≤ 1) :
    μP {ω | ∃ t : ℕ, AlarmChi c φ (lmQuantile c.δ) x (obs μ x η) t ω ∨
        AlarmDisj c G φ w x (obs μ x η) t ω ∨ HybFail c G φ δs μ w x (obs μ x η) t ω ∨
        FbFail c G μ w x (obs μ x η) t ω} ≤ ENNReal.ofReal c.δ :=
  hybrid_anytime_valid ℱ c hσ hlam hδ hB hξ hv0 hx hη hlaw hind G hroot hleaf φ θs hθ δs μ hμ
    hδs hU w hw hw1 (lmQuantile c.δ) (lmQuantile_spec hδ hδ1)

end Main

/-! ## The hypotheses of `NewGrow.hybrid_valid`, discharged -/

section Discharge

variable {Ω V A : Type*} [Fintype V] {n : Type*} [Fintype n] [DecidableEq n]

/-- Failure event of the ellipsoid: `θ* ∉ Θ_t` for some `t`. -/
def Elin (c : Params) (φ : V → n → ℝ) (θs : n → ℝ) (μ : V → ℝ) (x : ℕ → Ω → V)
    (η : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ t : ℕ, ¬ Cov c.σ c.lam (c.δ / 2) c.B c.ξw φ x (obs μ x η) θs t ω}

/-- Failure event of the per-terminal intervals. -/
def Eeb (c : Params) (G : Implicit V A) (μ : V → ℝ) (w : V → ℝ) (x : ℕ → Ω → V)
    (η : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ t : ℕ, ∃ z ∈ G.Zall,
    ¬ (lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω ≤ μ z ∧
      μ z ≤ uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω)}

/-- Failure event of the `χ²` noise envelope. -/
def Echi (c : Params) (q : ℕ → ℝ) (η : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ t : ℕ, 1 ≤ t ∧ q t < ∑ s ∈ range t, (η s ω) ^ 2 / c.σ ^ 2}

variable {m0 : MeasurableSpace Ω} {μP : Measure Ω}

/-- **The error budget `δ/2 + δ/4 + δ/4`, proved.**  The three failure events of
`NewGrow.hybrid_valid` have probabilities at most `δ/2`, `δ/4`, `δ/4`. -/
theorem three_events [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) (c : Params)
    (hσ : 0 < c.σ) (hlam : 0 < c.lam) (hδ : 0 < c.δ) (hB : 0 ≤ c.B) (hξ : 0 ≤ c.ξw)
    (hv0 : 0 < c.v0) {η : ℕ → Ω → ℝ} {x : ℕ → Ω → V}
    (hx : ∀ s z, MeasurableSet[ℱ s] {ω | x s ω = z}) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hlaw : ∀ s, μP.map (η s) = gaussianReal 0 (Real.toNNReal (c.σ ^ 2)))
    (hind : ∀ s, Indep (MeasurableSpace.comap (η s) inferInstance) (ℱ s) μP)
    (G : Implicit V A) (φ : V → n → ℝ) (θs : n → ℝ) (hθ : θs ⬝ᵥ θs ≤ c.B ^ 2)
    (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z) (hδs : ∀ z, |δs z| ≤ c.ξw)
    (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax) (w : V → ℝ) (hw : ∀ z ∈ G.term, 0 < w z)
    (hw1 : ∑ z ∈ G.Zall, w z ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ t : ℕ, 1 ≤ t → chiSqMeasure t (Set.Ioi (q t)) ≤
      ENNReal.ofReal (3 * c.δ / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2))) :
    μP (Elin c φ θs μ x η) ≤ ENNReal.ofReal (c.δ / 2) ∧
      μP (Eeb c G μ w x η) ≤ ENNReal.ofReal (c.δ / 4) ∧
      μP (Echi c q η) ≤ ENNReal.ofReal (c.δ / 4) := by
  have hmem : ∀ z, z ∈ G.Zall ↔ z ∈ G.term := fun z => by simp [Implicit.Zall]
  have hηm : ∀ s, Measurable (η s) := fun s => (hη s).mono (ℱ.le _) le_rfl
  have hsub : ∀ s, CondSubG μP (ℱ s) (η s) c.σ := by
    intro s
    have h := CondSubG.of_indep_gaussian (hηm s) (hlaw s) (ℱ.le s) (hind s)
    rwa [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hσ.le] at h
  have hindep := iIndepFun_of_filtration ℱ hη hind
  have hsum : ∑ z ∈ G.Zall, c.δ / 4 * w z ≤ c.δ / 4 := by
    rw [← mul_sum]
    nlinarith
  exact ⟨ellipsoid_whp ℱ hσ hlam (half_pos hδ) hB hξ hx hη hsub φ θs hθ δs μ hμ hδs,
    (eb_coverage_adaptive ℱ hσ hv0 hx hη hsub μ G.Zall (Umax := c.Umax)
      (fun z hz => hU z ((hmem z).mp hz)) (fun z => c.δ / 4 * w z)
      (fun z hz => mul_pos (by positivity) (hw z ((hmem z).mp hz)))).trans
      (ENNReal.ofReal_le_ofReal hsum),
    chi_union hσ hδ.le hindep (fun s => ⟨(hηm s).aemeasurable, hlaw s⟩) q hq⟩

/-- **Proposition `prop:hybrid-growing-safety`(a) as an instance of `NewGrow.hybrid_valid`,
all of its hypotheses derived.**  For an adaptive run with prefix-DAGs `Pf t ω` (sound
envelopes, sound slacks), a fixed root action `a`, any certified value `Rgrow t ω` of the
growing bound (`R̂_t^{grow}(a) ≤ Rgrow t ω`) and the bound `R_t^{EB+lin}(a)`: with probability
at least `1 - δ`, for all `t`, `r*(a) ≤ min(Rgrow, R^{EB+lin})` and neither alarm fires.
`hlin, heb, hchi` of `hybrid_valid` are `three_events`; `hgrow` is `grow_ok`; `heblin` is
`eblin_ok`; `halarm` is `Sstat_le` and `disj_ok`. -/
theorem hybrid_valid_discharged [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) (c : Params)
    (hσ : 0 < c.σ) (hlam : 0 < c.lam) (hδ : 0 < c.δ) (hB : 0 ≤ c.B) (hξ : 0 ≤ c.ξw)
    (hv0 : 0 < c.v0) {η : ℕ → Ω → ℝ} {x : ℕ → Ω → V}
    (hx : ∀ s z, MeasurableSet[ℱ s] {ω | x s ω = z}) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hlaw : ∀ s, μP.map (η s) = gaussianReal 0 (Real.toNNReal (c.σ ^ 2)))
    (hind : ∀ s, Indep (MeasurableSpace.comap (η s) inferInstance) (ℱ s) μP)
    (G : Implicit V A) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u) (φ : V → n → ℝ) (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ c.B ^ 2) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ z, |δs z| ≤ c.ξw) (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax) (w : V → ℝ)
    (hw : ∀ z ∈ G.term, 0 < w z) (hw1 : ∑ z ∈ G.Zall, w z ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ t : ℕ, 1 ≤ t → chiSqMeasure t (Set.Ioi (q t)) ≤
      ENNReal.ofReal (3 * c.δ / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2)))
    (a : A) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) (Pf : ℕ → Ω → Prefix G)
    (Φ : ℕ → Ω → V → Set (n → ℝ)) (ξ : ℕ → Ω → V → ℝ)
    (hsound : ∀ t ω v, (Pf t ω).sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ t ω v ∧ |δs z| ≤ ξ t ω v)
    (hT : ∀ t ω, ((Pf t ω).Ta a).Nonempty) (xopt : ℕ → Ω → V → n → ℝ) (sl : ℕ → Ω → V → ℝ)
    (hslack : ∀ t ω, SlackSound (Pf t ω) a (Φ t ω) (thetaHat c.lam φ x (obs μ x η) t ω)
      (Vt c.lam φ x t ω) (betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω) (xopt t ω) (sl t ω))
    (Rgrow : ℕ → Ω → ℝ)
    (hRg : ∀ t ω, 0 ≤ Rgrow t ω ∧ GrowCert (Pf t ω) φ (Φ t ω) (ξ t ω)
      (thetaHat c.lam φ x (obs μ x η) t ω) (Vt c.lam φ x t ω)
      (betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω) a (Rgrow t ω)) :
    μP {ω | ∃ t : ℕ, min (Rgrow t ω)
          (REBlin (Pf t ω) a (hT t ω) c.Umax
            (fun z => uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω)
            (fun z => lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω)
            (thetaHat c.lam φ x (obs μ x η) t ω) (Vt c.lam φ x t ω)
            (betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω) (ξ t ω) φ (xopt t ω) (sl t ω)) <
          trueRegret G μ a hZ hS ∨
        (AlarmChi c φ q x (obs μ x η) t ω ∨ AlarmDisj c G φ w x (obs μ x η) t ω)} ≤
      ENNReal.ofReal c.δ := by
  obtain ⟨hlin, heb, hchi⟩ := three_events ℱ c hσ hlam hδ hB hξ hv0 hx hη hlaw hind G φ θs hθ
    δs μ hμ hδs hU w hw hw1 q hq
  have hmem : ∀ z, z ∈ G.Zall ↔ z ∈ G.term := fun z => by simp [Implicit.Zall]
  have hUm : ∀ z ∈ G.term, μ z ≤ c.Umax := fun z hz => (abs_le.mp (hU z hz)).2
  have hcov : ∀ ω, ω ∉ Elin c φ θs μ x η → ∀ s,
      Cov c.σ c.lam (c.δ / 2) c.B c.ξw φ x (obs μ x η) θs s ω := by
    intro ω hω s
    by_contra h
    exact hω ⟨s, h⟩
  have hebc : ∀ ω, ω ∉ Eeb c G μ w x η → ∀ t, ∀ z ∈ G.term,
      lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω ≤ μ z ∧
        μ z ≤ uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (obs μ x η) z t ω := by
    intro ω hω t z hz
    by_contra h
    exact hω ⟨t, z, (hmem z).mpr hz, h⟩
  refine hybrid_valid μP hδ.le (Elin c φ θs μ x η) (Eeb c G μ w x η) (Echi c q η) hlin heb hchi
    (trueRegret G μ a hZ hS) Rgrow _ _ ?_ ?_ ?_
  · intro ω h1 t
    exact growCert_sound (Pf t ω) hroot (ridgeDesign_coercive c.lam _) hlam θs _ (hcov ω h1 t)
      φ (Φ t ω) (ξ t ω) δs μ hμ (hsound t ω) a (hRg t ω).1 (hRg t ω).2 hZ hS
  · intro ω h1 h2 t
    by_contra hlt
    exact eblin_ok hroot hleaf (ridgeDesign_coercive c.lam _) hlam θs _ (hcov ω h1 t) φ δs μ hμ
      hUm _ _ (hebc ω h2 t)
      ⟨Pf t ω, Φ t ω, ξ t ω, a, xopt t ω, sl t ω, hZ, hS, hT t ω, hsound t ω, hslack t ω,
        not_le.mp hlt⟩
  · intro ω h1 h2 h3 t hal
    rcases hal with h | h
    · exact h3 ⟨t, h.1, lt_of_lt_of_le h.2 (Sstat_le hlam φ x η θs δs μ hμ hδs t ω (hcov ω h1))⟩
    · exact disj_ok (ridgeDesign_coercive c.lam _) hlam θs _ (hcov ω h1 t) φ δs μ hμ hδs _ _
        (hebc ω h2 t) h

end Discharge

/-! ## Joint satisfiability of the hypotheses -/

section Instance

open JointRootCert.GaussTrack

/-- On the i.i.d. Gaussian noise tape, the next noise value is independent of the past. -/
lemma indep_coord (k : ℕ) : Indep (MeasurableSpace.comap (fun ω : ℕ → ℝ => ω k)
    (inferInstance : MeasurableSpace ℝ)) (tapeFilt k) gP := by
  have hiind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) gP :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => measurable_id)
  have hdisj : Disjoint ({k} : Finset ℕ) (Finset.range k) := by
    rw [Finset.disjoint_singleton_left]
    simp
  have hind := hiind.indepFun_finset {k} (Finset.range k) hdisj (fun i => measurable_pi_apply i)
  have hle : MeasurableSpace.comap (fun ω : ℕ → ℝ => ω k) (inferInstance : MeasurableSpace ℝ) ≤
      MeasurableSpace.comap (fun (a : ℕ → ℝ) (i : ({k} : Finset ℕ)) => a i)
        MeasurableSpace.pi := by
    have h1 : (fun ω : ℕ → ℝ => ω k) =
        (fun r : (({k} : Finset ℕ)) → ℝ => r ⟨k, Finset.mem_singleton_self k⟩) ∘
          (fun (a : ℕ → ℝ) (i : ({k} : Finset ℕ)) => a i) := rfl
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  exact indep_of_indep_of_le_left hind hle

/-- A one-terminal implicit DAG. -/
def trivG : Implicit Unit Unit where
  edge := fun _ _ => False
  act := fun _ => ()
  term := Set.univ

/-- Instance parameters: `σ = λ = B_θ = v₀ = U_max = 1`, `ξ̄_work = 0`, `δ = 1/20`. -/
def cI : Params := ⟨1, 1, 1, 0, 1 / 20, 1, 1⟩

/-- **The hypotheses of `hybrid_anytime_valid_explicit` are jointly satisfiable**: the i.i.d.
standard Gaussian noise tape with its natural filtration, a one-terminal DAG, zero features
and zero means.  (The instance is degenerate on the search side; it shows that the
probabilistic hypotheses — Gaussian law, adaptedness, independence of the past, predictable
sampling — and the threshold and weight conditions are consistent.) -/
theorem hybrid_instance :
    gP {ω | ∃ t : ℕ,
        AlarmChi cI (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (lmQuantile cI.δ)
          (fun _ _ => ()) (obs (fun _ : Unit => (0 : ℝ)) (fun _ _ => ()) (fun s ω => ω s)) t ω ∨
        AlarmDisj cI trivG (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (fun _ => 1)
          (fun _ _ => ()) (obs (fun _ : Unit => (0 : ℝ)) (fun _ _ => ()) (fun s ω => ω s)) t ω ∨
        HybFail cI trivG (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (fun _ _ => ())
          (obs (fun _ : Unit => (0 : ℝ)) (fun _ _ => ()) (fun s ω => ω s)) t ω ∨
        FbFail cI trivG (fun _ => 0) (fun _ => 1) (fun _ _ => ())
          (obs (fun _ : Unit => (0 : ℝ)) (fun _ _ => ()) (fun s ω => ω s)) t ω} ≤
      ENNReal.ofReal cI.δ := by
  refine hybrid_anytime_valid_explicit (μP := gP) tapeFilt cI (by norm_num [cI])
    (by norm_num [cI]) (by norm_num [cI]) (by norm_num [cI]) (by norm_num [cI])
    (by norm_num [cI]) (by norm_num [cI]) (η := fun s ω => ω s) (x := fun _ _ => ())
    ?_ (fun s => measurable_tapeFilt_coord (Nat.lt_succ_self s)) ?_ indep_coord trivG
    (fun z _ => ⟨(), Relation.ReflTransGen.refl⟩) (fun _ _ _ h => h)
    (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) (fun _ => 0) ?_ (fun _ => 0) (fun _ => 0) ?_ ?_ ?_
    (fun _ => 1) (fun _ _ => one_pos) ?_
  · intro s z
    have e : {ω : ℕ → ℝ | () = z} = Set.univ := by
      ext ω
      simp
    rw [e]
    exact MeasurableSet.univ
  · intro s
    have h : gP.map (fun ω : ℕ → ℝ => ω s) = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 0 1) s
    rw [h]
    congr 1
    simp [cI]
  · simp [cI]
  · intro z
    simp
  · intro z
    simp [cI]
  · intro z _
    simp [cI]
  · simp [Implicit.Zall, trivG]

end Instance

end

end JointRootCert.FinalHybrid
