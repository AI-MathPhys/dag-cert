/-
`thm:c11-total` (Completion and explicit heterogeneous total cost) for the complete policy of
the adaptive coordinate-precision method, on a concrete table of potential observations.

Model.  `Yev j i m ℓ t` / `Ycal j i m ℓ t` is the `t`-th evaluation / calibration observation of
stage `ℓ` of the call of terminal `i` in attempt `j`; `m = 0` is the pilot call
`Estimate(i, r, η_p)` and `m = 1` the validation call `Estimate(i, r, η_{j,i})`
(`r = ε/16`, `η_p = 1/(16K)`).  This is the table of `CloseC12` with "epoch" = attempt and
"round" = pilot / validation, so the observation contracts are `CloseC12.EpochContract` and
`CloseC12.EpochCostContract` (conditional means `θ_i`, conditional variances `≤ s_i`, the past
of a call contains the earlier attempts and, for a validation call, the attempt's pilots; no
independence).  The contracts are the only probabilistic hypotheses.

Policy (`Pol`).  In attempt `j`:
1. the pilot centres `pc j i` are returned by the concrete routine (`stpR`, `ctrR`, `obsR`: first
   stage with `R_ℓ ≤ r`);
2. an arbitrary planner proposes a portfolio `(pact, pU, pp)` from the planning history
   (`planSig j`: all observations of earlier attempts and the pilots of attempt `j`); it is kept
   iff it is valid and passes the gate `ε - (e_z - p_z)ᵀ c ≥ ε/2` for every outsider (`Good`),
   otherwise the fallback is used: the action `fb y*` retaining a pilot maximiser `y*`, with
   `U = {y*}` and `y*` as every mixture witness (`act`, `Uset`, `mix`);
3. the validation calls run with the budgets `eq:c11-validation-budgets` (`etaV`), and the
   action is returned iff `U_z ≤ ε + max_{y ∈ U} L_y` for every outsider (`Acc`).
`reach j` = "attempt `j` is made" = `{H > j}`; `tau` charges every pilot call and every
validation call (of the coordinates outside `S_a` and in `U`) of every attempt made.

Results: `accept_det` (deterministic acceptance, `7ε/8`), `attempt_fail` (conditional failure
`≤ 1/8`), `reach_prob`, `return_ae`, `attempts_expect` (`eq:c11-attempts`), `attempt_cost`,
`total_cost` (`eq:c11-total-cost`), `order_bound` (`eq:c11-order`), the assembled `c11_total`,
`c11_total_order`, and the hypothesis-free instance `c11_total_bernoulli`.
-/
import JointRootCert.CloseGap

namespace JointRootCert.FinalC11

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewC10 JointRootCert.NewDF

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option warn.classDefReducibility false

noncomputable section

/-! ## The coordinate routine `Estimate(i, r, η)` at an arbitrary radius -/

section routine

variable {Ω : Type*}

/-- Stage `ℓ` meets the stopping rule `R_ℓ ≤ r` (`eq:c11-radius`). -/
def StopAtR (Ye Yc : ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ) (r : ℝ) (ℓ : ℕ) (ω : Ω) : Prop :=
  stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω ≤ r

lemma stopR_ex (Ye Yc : ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ) (r : ℝ) (ω : Ω) :
    ∃ N, StopAtR Ye Yc T r N ω ∨ ¬ ∃ n, StopAtR Ye Yc T r n ω := by
  by_cases h : ∃ n, StopAtR Ye Yc T r n ω
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The stopping stage: the first stage with `R_ℓ ≤ r`. -/
def stpR (Ye Yc : ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ) (r : ℝ) (ω : Ω) : ℕ :=
  Nat.find (stopR_ex Ye Yc T r ω)

/-- The returned centre. -/
def ctrR (Ye Yc : ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  stageMean (Ye (stpR Ye Yc T r ω)) (stpR Ye Yc T r ω) ω

/-- Number of observations of the call (calibration and evaluation blocks of all stages run). -/
def obsR (Ye Yc : ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ) (r : ℝ) (ω : Ω) : ℕ :=
  ∑ ℓ ∈ range (stpR Ye Yc T r ω + 1), 2 * 2 ^ ℓ

variable {Ye Yc : ℕ → ℕ → Ω → ℝ} {T : ℕ → ℝ} {r : ℝ}

/-- The routine terminates (`c11_termination`) and stops at a stage meeting the rule. -/
lemma stpR_spec {η : ℝ} (hη : 0 < η) (hr : 0 < r) (hT : CloseC12.TOK η T) (ω : Ω) :
    stageR (Ye (stpR Ye Yc T r ω)) (stageMean (Yc (stpR Ye Yc T r ω)) (stpR Ye Yc T r ω))
      (T (stpR Ye Yc T r ω)) (stpR Ye Yc T r ω) ω ≤ r := by
  classical
  obtain ⟨L0, hL0⟩ := c11_termination (Ω := Ω) hη hr (fun ℓ => (hT ℓ).2)
  have hex : ∃ n, StopAtR Ye Yc T r n ω := ⟨L0, hL0 _ _ ω⟩
  exact (Nat.find_spec (stopR_ex Ye Yc T r ω)).resolve_right (not_not.2 hex)

/-- No earlier stage meets the rule. -/
lemma stpR_min {ℓ : ℕ} {ω : Ω} (h : ℓ < stpR Ye Yc T r ω) :
    r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω := by
  classical
  by_contra hn
  have : StopAtR Ye Yc T r ℓ ω := not_lt.1 hn
  exact absurd (Nat.find_min' (stopR_ex Ye Yc T r ω) (Or.inl this)) (not_le.2 h)

variable [mΩ : MeasurableSpace Ω]

lemma measurable_stpR (hY : ∀ ℓ t, Measurable (Ye ℓ t)) (hC : ∀ ℓ t, Measurable (Yc ℓ t)) :
    Measurable (stpR Ye Yc T r) := by
  classical
  have hS : ∀ k, MeasurableSet {ω | StopAtR Ye Yc T r k ω} := fun k =>
    CloseC12.measurableSet_stageR_le k (hY k) (CloseC12.measurable_stageMean k (hC k)) _ _
  show Measurable fun ω => Nat.find (stopR_ex Ye Yc T r ω)
  refine measurable_find _ fun k => ?_
  have : {ω | StopAtR Ye Yc T r k ω ∨ ¬ ∃ n, StopAtR Ye Yc T r n ω} =
      {ω | StopAtR Ye Yc T r k ω} ∪ (⋃ n, {ω | StopAtR Ye Yc T r n ω})ᶜ := by
    ext ω; simp
  rw [this]
  exact (hS k).union (MeasurableSet.iUnion hS).compl

lemma measurable_ctrR (hY : ∀ ℓ t, Measurable (Ye ℓ t)) (hC : ∀ ℓ t, Measurable (Yc ℓ t)) :
    Measurable (ctrR Ye Yc T r) :=
  (measurable_from_prod_countable_left
    (f := fun p : Ω × ℕ => stageMean (Ye p.2) p.2 p.1)
    (fun n => CloseC12.measurable_stageMean n (hY n))).comp
    (measurable_id.prodMk (measurable_stpR hY hC))

lemma measurable_obsR (hY : ∀ ℓ t, Measurable (Ye ℓ t)) (hC : ∀ ℓ t, Measurable (Yc ℓ t)) :
    Measurable fun ω => (obsR Ye Yc T r ω : ℝ≥0∞) :=
  (measurable_from_nat (f := fun n : ℕ => ((∑ ℓ ∈ range (n + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞))).comp
    (measurable_stpR hY hC)

end routine

/-! ## Cells of a countably-valued index -/

section cells

variable {Ω : Type*}

lemma measurableSet_cells {κ : Type*} [Countable κ] {m : MeasurableSpace Ω} {J : Ω → κ}
    (hJ : ∀ k, MeasurableSet[m] {ω | J ω = k}) {Q : κ → Set Ω}
    (hQ : ∀ k, MeasurableSet[m] (Q k)) : MeasurableSet[m] {ω | ω ∈ Q (J ω)} := by
  have : {ω | ω ∈ Q (J ω)} = ⋃ k, {ω | J ω = k} ∩ Q k := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨J ω, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rw [hk]; exact h
  rw [this]
  exact MeasurableSet.iUnion fun k => (hJ k).inter (hQ k)

lemma measurable_cells {κ : Type*} [Countable κ] {m : MeasurableSpace Ω} {J : Ω → κ}
    (hJ : ∀ k, MeasurableSet[m] {ω | J ω = k}) {β : Type*} [MeasurableSpace β]
    {g : κ → Ω → β} (hg : ∀ k, Measurable[m] (g k)) : Measurable[m] fun ω => g (J ω) ω :=
  fun s hs => measurableSet_cells hJ (Q := fun k => g k ⁻¹' s) fun k => hg k hs

lemma measurableSet_pair {κ κ' : Type*} {m : MeasurableSpace Ω} {J : Ω → κ} {J' : Ω → κ'}
    (hJ : ∀ k, MeasurableSet[m] {ω | J ω = k}) (hJ' : ∀ k, MeasurableSet[m] {ω | J' ω = k})
    (k : κ × κ') : MeasurableSet[m] {ω | (J ω, J' ω) = k} := by
  have : {ω | (J ω, J' ω) = k} = {ω | J ω = k.1} ∩ {ω | J' ω = k.2} := by
    ext ω; simp [Prod.ext_iff]
  rw [this]
  exact (hJ k.1).inter (hJ' k.2)

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Additivity over the cells of a frozen index, for integrals. -/
lemma lintegral_le_of_cells {W : Set Ω} (hW : MeasurableSet W) {κ : Type*} [Countable κ]
    {len : Ω → κ} (hlen : ∀ k, MeasurableSet {ω | len ω = k}) {c : ℝ≥0∞} {f : Ω → ℝ≥0∞}
    (h : ∀ k, ∫⁻ ω in W ∩ {ω | len ω = k}, f ω ∂μ ≤ c * μ (W ∩ {ω | len ω = k})) :
    ∫⁻ ω in W, f ω ∂μ ≤ c * μ W := by
  have e2 : W = ⋃ k, W ∩ {ω | len ω = k} := by
    ext ω
    simp
  have hd : Pairwise (Function.onFun Disjoint fun k => W ∩ {ω | len ω = k}) :=
    fun i j hij => Set.disjoint_left.mpr
      fun ω (h1 : ω ∈ W ∩ {ω | len ω = i}) (h2 : ω ∈ W ∩ {ω | len ω = j}) =>
        hij (h1.2.symm.trans h2.2)
  have hm : ∀ k, MeasurableSet (W ∩ {ω | len ω = k}) := fun k => hW.inter (hlen k)
  calc ∫⁻ ω in W, f ω ∂μ = ∫⁻ ω in ⋃ k, W ∩ {ω | len ω = k}, f ω ∂μ := by rw [← e2]
    _ = ∑' k, ∫⁻ ω in W ∩ {ω | len ω = k}, f ω ∂μ := lintegral_iUnion hm hd f
    _ ≤ ∑' k, c * μ (W ∩ {ω | len ω = k}) := ENNReal.tsum_le_tsum h
    _ = c * μ W := by rw [ENNReal.tsum_mul_left, ← measure_iUnion hd hm, ← e2]

end cells

/-! ## σ-algebras generated by parts of the observation table -/

section sig

variable {Ω : Type*} {K : ℕ}

/-- The σ-algebra generated by the observations of the calls `(h, ·, m)` with `D h m`. -/
def obsSig (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (D : ℕ → ℕ → Prop) : MeasurableSpace Ω :=
  ⨆ (h : ℕ) (i : Fin K) (m : ℕ) (ℓ : ℕ) (t : ℕ) (_ : D h m),
    MeasurableSpace.comap (Yev h i m ℓ t) inferInstance ⊔
      MeasurableSpace.comap (Ycal h i m ℓ t) inferInstance

variable {Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ} {D D' : ℕ → ℕ → Prop}

lemma obsSig_ev {h m : ℕ} (hD : D h m) (i : Fin K) (ℓ t : ℕ) :
    Measurable[obsSig Yev Ycal D] (Yev h i m ℓ t) :=
  (comap_measurable (Yev h i m ℓ t)).mono
    (le_trans le_sup_left (le_iSup_of_le h <| le_iSup_of_le i <| le_iSup_of_le m <|
      le_iSup_of_le ℓ <| le_iSup_of_le t <| le_iSup_of_le hD le_rfl)) le_rfl

lemma obsSig_cal {h m : ℕ} (hD : D h m) (i : Fin K) (ℓ t : ℕ) :
    Measurable[obsSig Yev Ycal D] (Ycal h i m ℓ t) :=
  (comap_measurable (Ycal h i m ℓ t)).mono
    (le_trans le_sup_right (le_iSup_of_le h <| le_iSup_of_le i <| le_iSup_of_le m <|
      le_iSup_of_le ℓ <| le_iSup_of_le t <| le_iSup_of_le hD le_rfl)) le_rfl

lemma obsSig_le {𝓜 : MeasurableSpace Ω}
    (H : ∀ h i m ℓ t, D h m → Measurable[𝓜] (Yev h i m ℓ t) ∧ Measurable[𝓜] (Ycal h i m ℓ t)) :
    obsSig Yev Ycal D ≤ 𝓜 :=
  iSup_le fun h => iSup_le fun i => iSup_le fun m => iSup_le fun ℓ => iSup_le fun t =>
    iSup_le fun hD => sup_le (H h i m ℓ t hD).1.comap_le (H h i m ℓ t hD).2.comap_le

lemma obsSig_mono (H : ∀ h m, D h m → D' h m) : obsSig Yev Ycal D ≤ obsSig Yev Ycal D' :=
  obsSig_le fun h i m ℓ t hD => ⟨obsSig_ev (H h m hD) i ℓ t, obsSig_cal (H h m hD) i ℓ t⟩

end sig

/-! ## The complete policy -/

/-- The data of the complete policy of `thm:c11-total` on a table of potential observations. -/
structure Pol (Ω : Type*) (K : ℕ) (α : Type*) where
  /-- retained set `S_a` of an action -/
  S : α → Finset (Fin K)
  /-- the fallback action retaining a given terminal (known support coverage) -/
  fb : Fin K → α
  /-- evaluation observations: attempt, terminal, pilot (`0`) / validation (`1`), stage, index -/
  Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ
  /-- calibration observations -/
  Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ
  /-- stage budgets `T_ℓ` of a call at confidence `η` (`eq:c11-stage-budget`) -/
  Tb : ℝ → ℕ → ℝ
  /-- the planner's proposed action of attempt `j` -/
  pact : ℕ → Ω → α
  /-- the planner's proposed retained witnesses `U` -/
  pU : ℕ → Ω → Finset (Fin K)
  /-- the planner's proposed mixtures `p_z` (row `z`, weights on `U`) -/
  pp : ℕ → Ω → Fin K → Fin K → ℝ
  /-- tolerance -/
  ε : ℝ
  /-- error budget -/
  δ : ℝ

section argmax

variable {K : ℕ} [NeZero K]

open Classical in
lemma argmax_nonempty (c : Fin K → ℝ) : (univ.filter fun y => ∀ i, c i ≤ c y).Nonempty := by
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image univ c univ_nonempty
  exact ⟨y, by simpa using fun i => hy i (mem_univ i)⟩

open Classical in
/-- The least-index maximiser. -/
def argmaxF (c : Fin K → ℝ) : Fin K := (univ.filter fun y => ∀ i, c i ≤ c y).min' (argmax_nonempty c)

lemma argmaxF_max (c : Fin K → ℝ) (i : Fin K) : c i ≤ c (argmaxF c) := by
  classical
  have := Finset.min'_mem _ (argmax_nonempty c)
  exact (mem_filter.1 this).2 i

lemma argmaxF_eq_iff (c : Fin K → ℝ) (w : Fin K) :
    argmaxF c = w ↔ (∀ i, c i ≤ c w) ∧ ∀ y, y < w → ¬ ∀ i, c i ≤ c y := by
  classical
  constructor
  · rintro rfl
    refine ⟨argmaxF_max c, fun y hy he => ?_⟩
    have : argmaxF c ≤ y := Finset.min'_le _ _ (by simpa using he)
    exact absurd hy (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    have hle : argmaxF c ≤ w := Finset.min'_le _ _ (by simpa using h1)
    rcases hle.lt_or_eq with h | h
    · exact absurd (argmaxF_max c) (h2 _ h)
    · exact h

end argmax

namespace Pol

variable {Ω : Type*} {K : ℕ} [NeZero K] {α : Type*} (P : Pol Ω K α)

/-- `r = ε/16`. -/
def r : ℝ := P.ε / 16

/-- `η_p = 1/(16K)`. -/
def etaP (_P : Pol Ω K α) : ℝ := 1 / (16 * (K : ℝ))

/-- `α_j = δ/((j+1)(j+2))`. -/
def alpha (j : ℕ) : ℝ := P.δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))

/-- The validation confidence levels of `eq:c11-validation-budgets` for the frozen action `a`
and retained set `V`: `min{α_j/2, 1/(16K)}` for outsiders, `min{α_j/(2|V|), 1/(16K)}` on `S_a`. -/
def etaV (j : ℕ) (a : α) (V : Finset (Fin K)) (i : Fin K) : ℝ :=
  if i ∈ P.S a then min (P.alpha j / (2 * (V.card : ℝ))) P.etaP else min (P.alpha j / 2) P.etaP

/-- Stopping stage of the pilot call of terminal `i` in attempt `j`. -/
def pstop (j : ℕ) (i : Fin K) (ω : Ω) : ℕ :=
  stpR (P.Yev j i 0) (P.Ycal j i 0) (P.Tb P.etaP) P.r ω

/-- Pilot centre `c_i` of attempt `j`. -/
def pc (j : ℕ) (i : Fin K) (ω : Ω) : ℝ :=
  ctrR (P.Yev j i 0) (P.Ycal j i 0) (P.Tb P.etaP) P.r ω

/-- Observations of the pilot call. -/
def pobs (j : ℕ) (i : Fin K) (ω : Ω) : ℕ :=
  obsR (P.Yev j i 0) (P.Ycal j i 0) (P.Tb P.etaP) P.r ω

/-- The (least-index) pilot maximiser of attempt `j`. -/
def ystar (j : ℕ) (ω : Ω) : Fin K := argmaxF fun i => P.pc j i ω

/-- A portfolio `(a, V, p)` is valid and passes the gate at the pilot vector `c`: `V` is a
nonempty subset of `S_a` carrying a mixture `p_z` for every outsider `z`, with
`ε - (e_z - p_z)ᵀ c ≥ ε/2`. -/
def GoodAt (a : α) (V : Finset (Fin K)) (p : Fin K → Fin K → ℝ) (c : Fin K → ℝ) : Prop :=
  V.Nonempty ∧ V ⊆ P.S a ∧ ∀ z, z ∉ P.S a →
    (∀ y ∈ V, 0 ≤ p z y) ∧ ∑ y ∈ V, p z y = 1 ∧ c z - ∑ y ∈ V, p z y * c y ≤ P.ε / 2

/-- The planner's proposal of attempt `j` is retained. -/
def Good (j : ℕ) (ω : Ω) : Prop :=
  P.GoodAt (P.pact j ω) (P.pU j ω) (P.pp j ω) (fun i => P.pc j i ω)

open Classical in
/-- The action frozen in attempt `j`: the proposal if retained, the fallback otherwise. -/
def act (j : ℕ) (ω : Ω) : α := if P.Good j ω then P.pact j ω else P.fb (P.ystar j ω)

open Classical in
/-- The retained witnesses frozen in attempt `j`. -/
def Uset (j : ℕ) (ω : Ω) : Finset (Fin K) := if P.Good j ω then P.pU j ω else {P.ystar j ω}

open Classical in
/-- The pilot mixtures of the frozen portfolio. -/
def mix (j : ℕ) (ω : Ω) (z y : Fin K) : ℝ :=
  if P.Good j ω then P.pp j ω z y else if y = P.ystar j ω then 1 else 0

/-- Stopping stage of the validation call of `i` in attempt `j` at the frozen pair `(a, V)`. -/
def vstopF (j : ℕ) (a : α) (V : Finset (Fin K)) (i : Fin K) (ω : Ω) : ℕ :=
  stpR (P.Yev j i 1) (P.Ycal j i 1) (P.Tb (P.etaV j a V i)) P.r ω

/-- Stopping stage of the validation call of `i` in attempt `j`. -/
def vstop (j : ℕ) (i : Fin K) (ω : Ω) : ℕ := P.vstopF j (P.act j ω) (P.Uset j ω) i ω

/-- Validation centre. -/
def vc (j : ℕ) (i : Fin K) (ω : Ω) : ℝ :=
  stageMean (P.Yev j i 1 (P.vstop j i ω)) (P.vstop j i ω) ω

/-- Observations of the validation call. -/
def vobs (j : ℕ) (i : Fin K) (ω : Ω) : ℕ := ∑ ℓ ∈ range (P.vstop j i ω + 1), 2 * 2 ^ ℓ

/-- Upper endpoint `U_z = min{1, c + r}` of the validation interval. -/
def Up (j : ℕ) (z : Fin K) (ω : Ω) : ℝ := min 1 (P.vc j z ω + P.r)

/-- Lower endpoint `L_y = max{0, c - r}` of the validation interval. -/
def Lo (j : ℕ) (y : Fin K) (ω : Ω) : ℝ := max 0 (P.vc j y ω - P.r)

/-- The test `eq:c11-coordinate-test`: attempt `j` returns its action. -/
def Acc (j : ℕ) (ω : Ω) : Prop :=
  ∀ z, z ∉ P.S (P.act j ω) → ∃ y ∈ P.Uset j ω, P.Up j z ω ≤ P.ε + P.Lo j y ω

/-- Attempt `j` is made (all earlier attempts failed): the event `{H > j}`. -/
def reach (j : ℕ) : Set Ω := {ω | ∀ j', j' < j → ¬ P.Acc j' ω}

/-- Observations charged to attempt `j`: all pilot calls, and the validation calls of the
outsiders and of `U`. -/
def cost (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i, (P.pobs j i ω : ℝ≥0∞) +
    ∑ i, Set.indicator {ω | i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω}
      (fun ω => (P.vobs j i ω : ℝ≥0∞)) ω

/-- Total charged observation cost `τ`. -/
def tau (Ninit : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal Ninit + ∑' j, (P.reach j).indicator (P.cost j) ω

/-- The number `H` of attempts, `H = ∑_j 1{H > j}`. -/
def attempts (ω : Ω) : ℝ≥0∞ := ∑' j, (P.reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω

/-- History before attempt `j`: all observations of earlier attempts. -/
def histSig (j : ℕ) : MeasurableSpace Ω := obsSig P.Yev P.Ycal fun h _ => h < j

/-- Planning history of attempt `j`: earlier attempts and the pilots of attempt `j`. -/
def planSig (j : ℕ) : MeasurableSpace Ω :=
  obsSig P.Yev P.Ycal fun h m => h < j ∨ (h = j ∧ m = 0)

lemma histSig_le_planSig (j : ℕ) : P.histSig j ≤ P.planSig j :=
  obsSig_mono fun _ _ h => Or.inl h

lemma planSig_le_histSig (j : ℕ) : P.planSig j ≤ P.histSig (j + 1) :=
  obsSig_mono fun h _ hD => by
    rcases hD with h1 | ⟨h1, -⟩
    · exact Nat.lt_succ_of_lt h1
    · exact h1 ▸ Nat.lt_succ_self _

lemma histSig_mono {j j' : ℕ} (h : j ≤ j') : P.histSig j ≤ P.histSig j' :=
  obsSig_mono fun _ _ hD => lt_of_lt_of_le hD h

/-- **The deterministic side conditions of the policy** (nothing probabilistic): ranges of the
parameters, support coverage for the fallback, admissible stage budgets, and a planner that
uses the planning history only. -/
structure Adm (θ s : Fin K → ℝ) : Prop where
  ε_pos : 0 < P.ε
  ε_le : P.ε ≤ 1
  δ_pos : 0 < P.δ
  δ_le : P.δ ≤ 1
  θ_mem : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1
  s_mem : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4
  fb_mem : ∀ y, y ∈ P.S (P.fb y)
  tok : ∀ η, CloseC12.TOK η (P.Tb η)
  plan_act : ∀ j a, MeasurableSet[P.planSig j] {ω | P.pact j ω = a}
  plan_U : ∀ j V, MeasurableSet[P.planSig j] {ω | P.pU j ω = V}
  plan_p : ∀ j z y, Measurable[P.planSig j] fun ω => P.pp j ω z y

/-! ### Scalar facts -/

lemma K_ge_one : (1 : ℝ) ≤ (K : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne K)

lemma etaP_pos : 0 < P.etaP := by
  have := K_ge_one (K := K)
  unfold etaP; positivity

lemma etaP_le : P.etaP ≤ 1 / 16 := by
  have := K_ge_one (K := K)
  unfold etaP
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma K_mul_etaP : (K : ℝ) * P.etaP = 1 / 16 := by
  have := K_ge_one (K := K)
  unfold etaP
  field_simp

lemma alpha_pos (hδ : 0 < P.δ) (j : ℕ) : 0 < P.alpha j := by
  unfold alpha; positivity

lemma etaV_pos (hδ : 0 < P.δ) (j : ℕ) (a : α) {V : Finset (Fin K)} (hV : V.Nonempty)
    (i : Fin K) : 0 < P.etaV j a V i := by
  have hα := P.alpha_pos hδ j
  have hc : (0 : ℝ) < V.card := by exact_mod_cast card_pos.2 hV
  unfold etaV
  split_ifs
  · exact lt_min (by positivity) P.etaP_pos
  · exact lt_min (by positivity) P.etaP_pos

lemma etaV_le (j : ℕ) (a : α) (V : Finset (Fin K)) (i : Fin K) : P.etaV j a V i ≤ P.etaP := by
  unfold etaV
  split_ifs <;> exact min_le_right _ _

lemma succ_mul_le (j : ℕ) : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 2 * 4 ^ j := by
  have h1 : ((j : ℝ) + 1) ≤ 2 ^ j := by
    exact_mod_cast Nat.lt_two_pow_self (n := j)
  have h2 : ((j : ℝ) + 2) ≤ 2 * 2 ^ j := by
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    linarith
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 2 ^ j * (2 * 2 ^ j) :=
        mul_le_mul h1 h2 (by linarith) (by positivity)
    _ = 2 * 4 ^ j := by
        have : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by
          rw [← mul_pow]; norm_num
        rw [this]; ring

/-- `η_{j,i} ≥ η_{min,j}`, in the form used: `η_p ≤ η_{j,i} · 2·4^j/δ`. -/
lemma etaV_low (hδ : 0 < P.δ) (hδ1 : P.δ ≤ 1) (j : ℕ) (a : α) {V : Finset (Fin K)}
    (hV : V.Nonempty) (i : Fin K) : P.etaP ≤ P.etaV j a V i * (2 * 4 ^ j / P.δ) := by
  have hK := K_ge_one (K := K)
  have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have hW : 1 ≤ 2 * 4 ^ j / P.δ := by
    rw [le_div_iff₀ hδ]; linarith
  have hsm := succ_mul_le j
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have key : ∀ c : ℝ, 1 ≤ c → c ≤ K →
      P.etaP ≤ min (P.alpha j / (2 * c)) P.etaP * (2 * 4 ^ j / P.δ) := by
    intro c hc1 hcK
    have hc0 : 0 < c := by linarith
    rcases le_total (P.alpha j / (2 * c)) P.etaP with h | h
    · rw [min_eq_left h]
      have e : P.alpha j / (2 * c) * (2 * 4 ^ j / P.δ) =
          4 ^ j / ((((j : ℝ) + 1) * ((j : ℝ) + 2)) * c) := by
        unfold alpha
        field_simp
      rw [e]
      unfold etaP
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (((j : ℝ) + 1) * ((j : ℝ) + 2)) * c ≤ 2 * 4 ^ j * K :=
        mul_le_mul hsm hcK hc0.le (by positivity)
      nlinarith
    · rw [min_eq_right h]
      have := P.etaP_pos
      nlinarith
  have hc1 : (1 : ℝ) ≤ V.card := by exact_mod_cast card_pos.2 hV
  have hcK : (V.card : ℝ) ≤ K := by
    have := Finset.card_le_univ V
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  unfold etaV
  split_ifs
  · exact key _ hc1 hcK
  · have := key 1 le_rfl hK
    rwa [mul_one] at this

lemma Dr_nonneg {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hr16 : r ≤ 1 / 16) :
    0 ≤ CloseC10.Dr s r := by
  have := CloseC10.Dr_ge hs hr hr16
  linarith

/-- `B_i(η)` is affine in `log(1/η)` with slope `128 D_i`: the validation budget costs at most
`B_i(η_p) + 128 D_i [log(2/δ) + 2j log 2]`. -/
lemma Br_shift {η ηp s r δ : ℝ} (j : ℕ) (hD : 0 ≤ CloseC10.Dr s r) (hη : 0 < η) (hηp : 0 < ηp)
    (hδ : 0 < δ) (h : ηp ≤ η * (2 * 4 ^ j / δ)) :
    CloseC10.Br η s r ≤ CloseC10.Br ηp s r +
      128 * CloseC10.Dr s r * (Real.log (2 / δ) + 2 * j * Real.log 2) := by
  have hlog : Real.log (8 / η) ≤ Real.log (8 / ηp) + (Real.log (2 / δ) + 2 * j * Real.log 2) := by
    have h1 : 8 / η ≤ 8 / ηp * (2 / δ * 4 ^ j) := by
      rw [div_le_iff₀ hη]
      have : 8 / ηp * (2 / δ * 4 ^ j) * η = 8 * (η * (2 * 4 ^ j / δ)) / ηp := by
        field_simp
      rw [this, le_div_iff₀ hηp]
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4] at h2
    linarith
  unfold CloseC10.Br
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 128 * CloseC10.Dr s r)]

lemma Br_nonneg {η s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hr16 : r ≤ 1 / 16) (hη : 0 < η)
    (hη1 : η ≤ 1) : 0 ≤ CloseC10.Br η s r := by
  have hD := CloseC10.Dr_ge hs hr hr16
  have h1 : 0 ≤ Real.log (8 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log (32 * CloseC10.Dr s r) := Real.log_nonneg (by linarith)
  unfold CloseC10.Br
  have : 0 ≤ 128 * CloseC10.Dr s r * (Real.log (8 / η) + 1 + 2 * Real.log 3 +
      3 * Real.log (32 * CloseC10.Dr s r) + 6) := by
    apply mul_nonneg <;> linarith
  linarith

/-! ### The policy invariant and deterministic acceptance -/

section det

variable {P}

lemma Uset_nonempty (j : ℕ) (ω : Ω) : (P.Uset j ω).Nonempty := by
  unfold Uset
  split_ifs with hg
  · exact hg.1
  · exact singleton_nonempty _

/-- The frozen portfolio (the planner's retained proposal, or the fallback) is valid and passes
the gate at the pilot vector. -/
lemma inv (hε : 0 ≤ P.ε) (hfb : ∀ y, y ∈ P.S (P.fb y)) (j : ℕ) (ω : Ω) :
    P.Uset j ω ⊆ P.S (P.act j ω) ∧ ∀ z, z ∉ P.S (P.act j ω) →
      (∀ y ∈ P.Uset j ω, 0 ≤ P.mix j ω z y) ∧ ∑ y ∈ P.Uset j ω, P.mix j ω z y = 1 ∧
      P.pc j z ω - ∑ y ∈ P.Uset j ω, P.mix j ω z y * P.pc j y ω ≤ P.ε / 2 := by
  by_cases hg : P.Good j ω
  · simp only [act, Uset, mix, if_pos hg]
    exact ⟨hg.2.1, hg.2.2⟩
  · simp only [act, Uset, mix, if_neg hg]
    refine ⟨singleton_subset_iff.2 (hfb _), fun z _ => ⟨?_, ?_, ?_⟩⟩
    · intro y hy
      rw [mem_singleton] at hy
      simp [hy]
    · simp
    · simp only [sum_singleton, if_true, one_mul]
      have h : P.pc j z ω ≤ P.pc j (P.ystar j ω) ω := argmaxF_max (fun i => P.pc j i ω) z
      linarith

/-- **Deterministic acceptance, quantitative form.**  If all pilot centres and all validation
centres of attempt `j` are within `r = ε/16` of the means, then for every outsider
`U_z - ∑_{y ∈ U} p_{z,y} L_y ≤ ε/2 + 6r = 7ε/8`. -/
theorem accept_bound {θ : Fin K → ℝ} (hε : 0 ≤ P.ε) (hfb : ∀ y, y ∈ P.S (P.fb y)) (j : ℕ)
    (ω : Ω) (hp : ∀ i, |P.pc j i ω - θ i| ≤ P.r) (hv : ∀ i, |P.vc j i ω - θ i| ≤ P.r) :
    ∀ z, z ∉ P.S (P.act j ω) →
      (∀ y ∈ P.Uset j ω, 0 ≤ P.mix j ω z y) ∧ ∑ y ∈ P.Uset j ω, P.mix j ω z y = 1 ∧
      P.Up j z ω - ∑ y ∈ P.Uset j ω, P.mix j ω z y * P.Lo j y ω ≤ 7 * P.ε / 8 := by
  intro z hz
  obtain ⟨-, hinv⟩ := inv hε hfb j ω
  obtain ⟨hp0, hp1, hgate⟩ := hinv z hz
  refine ⟨hp0, hp1, ?_⟩
  have hU : P.Up j z ω ≤ θ z + 2 * P.r := by
    have h1 : P.Up j z ω ≤ P.vc j z ω + P.r := min_le_right _ _
    have := (abs_le.1 (hv z)).2
    linarith
  have hL : ∀ y, θ y - 2 * P.r ≤ P.Lo j y ω := fun y => by
    have h1 : P.vc j y ω - P.r ≤ P.Lo j y ω := le_max_right _ _
    have := (abs_le.1 (hv y)).1
    linarith
  have hz' : θ z ≤ P.pc j z ω + P.r := by
    have := (abs_le.1 (hp z)).1
    linarith
  have s1 : ∑ y ∈ P.Uset j ω, P.mix j ω z y * (θ y - 2 * P.r) ≤
      ∑ y ∈ P.Uset j ω, P.mix j ω z y * P.Lo j y ω :=
    sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hL y) (hp0 y hy)
  have s2 : ∑ y ∈ P.Uset j ω, P.mix j ω z y * P.pc j y ω ≤
      ∑ y ∈ P.Uset j ω, P.mix j ω z y * (θ y + P.r) :=
    sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
      (by have := (abs_le.1 (hp y)).2; linarith) (hp0 y hy)
  have e1 : ∑ y ∈ P.Uset j ω, P.mix j ω z y * (θ y - 2 * P.r) =
      ∑ y ∈ P.Uset j ω, P.mix j ω z y * θ y - 2 * P.r := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hp1, one_mul]
  have e2 : ∑ y ∈ P.Uset j ω, P.mix j ω z y * (θ y + P.r) =
      ∑ y ∈ P.Uset j ω, P.mix j ω z y * θ y + P.r := by
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, hp1, one_mul]
  have hr : P.r = P.ε / 16 := rfl
  linarith

/-- **Deterministic acceptance** (step 2 of the proof of `thm:c11-total`): on the pilot-good and
validation-good events the test `eq:c11-coordinate-test` accepts, because `7ε/8 ≤ ε` and a convex
mixture of the lower endpoints is at most their maximum (`mixture_test_le`). -/
theorem accept_det {θ : Fin K → ℝ} (hε : 0 ≤ P.ε) (hfb : ∀ y, y ∈ P.S (P.fb y)) (j : ℕ)
    (ω : Ω) (hp : ∀ i, |P.pc j i ω - θ i| ≤ P.r) (hv : ∀ i, |P.vc j i ω - θ i| ≤ P.r) :
    P.Acc j ω := by
  intro z hz
  obtain ⟨hp0, hp1, hb⟩ := accept_bound hε hfb j ω hp hv z hz
  exact mixture_test_le (Lw := fun y => P.Lo j y ω) hp0 hp1 (by linarith)

end det

/-! ### Measurability -/

/-- Measurability, in a σ-algebra `mΩ`, of everything the planning step of attempt `j` uses. -/
structure PlanM [mΩ : MeasurableSpace Ω] (P : Pol Ω K α) (j : ℕ) : Prop where
  ev : ∀ i ℓ t, Measurable (P.Yev j i 0 ℓ t)
  cal : ∀ i ℓ t, Measurable (P.Ycal j i 0 ℓ t)
  pa : ∀ a, MeasurableSet {ω | P.pact j ω = a}
  pU : ∀ V, MeasurableSet {ω | P.pU j ω = V}
  pp : ∀ z y, Measurable fun ω => P.pp j ω z y

lemma PlanM.mono {m m' : MeasurableSpace Ω} {P : Pol Ω K α} {j : ℕ} (hm : m ≤ m')
    (h : PlanM (mΩ := m) P j) : PlanM (mΩ := m') P j :=
  PlanM.mk (mΩ := m') (fun i ℓ t => (PlanM.ev (mΩ := m) h i ℓ t).mono hm le_rfl)
    (fun i ℓ t => (PlanM.cal (mΩ := m) h i ℓ t).mono hm le_rfl)
    (fun a => hm _ (PlanM.pa (mΩ := m) h a)) (fun V => hm _ (PlanM.pU (mΩ := m) h V))
    (fun z y => (PlanM.pp (mΩ := m) h z y).mono hm le_rfl)

section gen

variable [mΩ : MeasurableSpace Ω] [Countable α] {P} {j : ℕ}

lemma PlanM.pc_meas (h : PlanM P j) (i : Fin K) : Measurable (P.pc j i) :=
  measurable_ctrR (h.ev i) (h.cal i)

lemma PlanM.pobs_meas (h : PlanM P j) (i : Fin K) :
    Measurable fun ω => (P.pobs j i ω : ℝ≥0∞) :=
  measurable_obsR (h.ev i) (h.cal i)

lemma PlanM.ystar_meas (h : PlanM P j) (y : Fin K) : MeasurableSet {ω | P.ystar j ω = y} := by
  have : {ω | P.ystar j ω = y} = (⋂ i, {ω | P.pc j i ω ≤ P.pc j y ω}) ∩
      ⋂ w ∈ {w | w < y}, (⋂ i, {ω | P.pc j i ω ≤ P.pc j w ω})ᶜ := by
    ext ω
    simp [ystar, argmaxF_eq_iff]
  rw [this]
  exact (MeasurableSet.iInter fun i => measurableSet_le (h.pc_meas i) (h.pc_meas y)).inter
    (MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      (MeasurableSet.iInter fun i => measurableSet_le (h.pc_meas i) (h.pc_meas w)).compl)

lemma PlanM.good_meas (h : PlanM P j) : MeasurableSet {ω | P.Good j ω} := by
  refine measurableSet_cells (J := fun ω => (P.pact j ω, P.pU j ω)) (measurableSet_pair h.pa h.pU)
    (Q := fun k => {ω | P.GoodAt k.1 k.2 (P.pp j ω) (fun i => P.pc j i ω)}) fun k => ?_
  obtain ⟨a, V⟩ := k
  have : {ω | P.GoodAt a V (P.pp j ω) (fun i => P.pc j i ω)} =
      {ω | V.Nonempty ∧ V ⊆ P.S a} ∩ ⋂ z ∈ {z | z ∉ P.S a},
        ((⋂ y ∈ {y | y ∈ V}, {ω | 0 ≤ P.pp j ω z y}) ∩ {ω | ∑ y ∈ V, P.pp j ω z y = 1} ∩
          {ω | P.pc j z ω - ∑ y ∈ V, P.pp j ω z y * P.pc j y ω ≤ P.ε / 2}) := by
    ext ω
    simp only [GoodAt, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun z hz => ⟨⟨(h3 z hz).1, (h3 z hz).2.1⟩, (h3 z hz).2.2⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun z hz => ⟨(h3 z hz).1.1, (h3 z hz).1.2, (h3 z hz).2⟩⟩
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
    ((MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (h.pp z y)).inter
      (measurableSet_eq_fun (Finset.measurable_fun_sum _ fun y _ => h.pp z y)
        measurable_const)).inter
    (measurableSet_le ((h.pc_meas z).sub
      (Finset.measurable_fun_sum _ fun y _ => (h.pp z y).mul (h.pc_meas y))) measurable_const))

lemma PlanM.act_meas (h : PlanM P j) (a : α) : MeasurableSet {ω | P.act j ω = a} := by
  have : {ω | P.act j ω = a} = ({ω | P.Good j ω} ∩ {ω | P.pact j ω = a}) ∪
      ({ω | P.Good j ω}ᶜ ∩ {ω | P.fb (P.ystar j ω) = a}) := by
    ext ω
    by_cases hg : P.Good j ω <;> simp [Pol.act, hg]
  rw [this]
  exact (h.good_meas.inter (h.pa a)).union
    (h.good_meas.compl.inter (measurableSet_dep h.ystar_meas fun y => P.fb y = a))

lemma PlanM.Uset_meas (h : PlanM P j) (V : Finset (Fin K)) :
    MeasurableSet {ω | P.Uset j ω = V} := by
  have : {ω | P.Uset j ω = V} = ({ω | P.Good j ω} ∩ {ω | P.pU j ω = V}) ∪
      ({ω | P.Good j ω}ᶜ ∩ {ω | ({P.ystar j ω} : Finset (Fin K)) = V}) := by
    ext ω
    by_cases hg : P.Good j ω <;> simp [Pol.Uset, hg]
  rw [this]
  exact (h.good_meas.inter (h.pU V)).union
    (h.good_meas.compl.inter
      (measurableSet_dep h.ystar_meas fun y => ({y} : Finset (Fin K)) = V))

lemma PlanM.cell (h : PlanM P j) (k : α × Finset (Fin K)) :
    MeasurableSet {ω | (P.act j ω, P.Uset j ω) = k} :=
  measurableSet_pair h.act_meas h.Uset_meas k

lemma PlanM.active_meas (h : PlanM P j) (i : Fin K) :
    MeasurableSet {ω | i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω} :=
  measurableSet_dep (J := fun ω => (P.act j ω, P.Uset j ω)) h.cell
    fun k => i ∉ P.S k.1 ∨ i ∈ k.2

lemma PlanM.vc_meas (h : PlanM P j)
    (h1 : ∀ i ℓ t, Measurable (P.Yev j i 1 ℓ t) ∧ Measurable (P.Ycal j i 1 ℓ t)) (i : Fin K) :
    Measurable (P.vc j i) :=
  measurable_cells (J := fun ω => (P.act j ω, P.Uset j ω)) h.cell
    (g := fun k => ctrR (P.Yev j i 1) (P.Ycal j i 1) (P.Tb (P.etaV j k.1 k.2 i)) P.r)
    fun k => measurable_ctrR (fun ℓ t => (h1 i ℓ t).1) (fun ℓ t => (h1 i ℓ t).2)

lemma PlanM.vobs_meas (h : PlanM P j)
    (h1 : ∀ i ℓ t, Measurable (P.Yev j i 1 ℓ t) ∧ Measurable (P.Ycal j i 1 ℓ t)) (i : Fin K) :
    Measurable fun ω => (P.vobs j i ω : ℝ≥0∞) :=
  measurable_cells (J := fun ω => (P.act j ω, P.Uset j ω)) h.cell
    (g := fun k ω =>
      (obsR (P.Yev j i 1) (P.Ycal j i 1) (P.Tb (P.etaV j k.1 k.2 i)) P.r ω : ℝ≥0∞))
    fun k => measurable_obsR (fun ℓ t => (h1 i ℓ t).1) (fun ℓ t => (h1 i ℓ t).2)

lemma PlanM.acc_meas (h : PlanM P j)
    (h1 : ∀ i ℓ t, Measurable (P.Yev j i 1 ℓ t) ∧ Measurable (P.Ycal j i 1 ℓ t)) :
    MeasurableSet {ω | P.Acc j ω} := by
  have hc : ∀ (k : α × Finset (Fin K)) (i : Fin K), Measurable
      (ctrR (P.Yev j i 1) (P.Ycal j i 1) (P.Tb (P.etaV j k.1 k.2 i)) P.r) := fun k i =>
    measurable_ctrR (fun ℓ t => (h1 i ℓ t).1) (fun ℓ t => (h1 i ℓ t).2)
  refine measurableSet_cells (J := fun ω => (P.act j ω, P.Uset j ω)) h.cell
    (Q := fun k => {ω | ∀ z, z ∉ P.S k.1 → ∃ y ∈ k.2,
      min 1 (ctrR (P.Yev j z 1) (P.Ycal j z 1) (P.Tb (P.etaV j k.1 k.2 z)) P.r ω + P.r) ≤
        P.ε + max 0
          (ctrR (P.Yev j y 1) (P.Ycal j y 1) (P.Tb (P.etaV j k.1 k.2 y)) P.r ω - P.r)})
    fun k => ?_
  obtain ⟨a, V⟩ := k
  have : {ω | ∀ z, z ∉ P.S a → ∃ y ∈ V,
      min 1 (ctrR (P.Yev j z 1) (P.Ycal j z 1) (P.Tb (P.etaV j a V z)) P.r ω + P.r) ≤
        P.ε + max 0
          (ctrR (P.Yev j y 1) (P.Ycal j y 1) (P.Tb (P.etaV j a V y)) P.r ω - P.r)} =
      ⋂ z ∈ {z | z ∉ P.S a}, ⋃ y ∈ {y | y ∈ V}, {ω |
        min 1 (ctrR (P.Yev j z 1) (P.Ycal j z 1) (P.Tb (P.etaV j a V z)) P.r ω + P.r) ≤
          P.ε + max 0
            (ctrR (P.Yev j y 1) (P.Ycal j y 1) (P.Tb (P.etaV j a V y)) P.r ω - P.r)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
  rw [this]
  exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
      measurableSet_le (measurable_const.min ((hc (a, V) z).add_const _))
        ((measurable_const.max ((hc (a, V) y).sub_const _)).const_add _)

lemma PlanM.cost_meas (h : PlanM P j)
    (h1 : ∀ i ℓ t, Measurable (P.Yev j i 1 ℓ t) ∧ Measurable (P.Ycal j i 1 ℓ t)) :
    Measurable (P.cost j) := by
  show Measurable fun ω => ∑ i, (P.pobs j i ω : ℝ≥0∞) +
    ∑ i, Set.indicator {ω | i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω}
      (fun ω => (P.vobs j i ω : ℝ≥0∞)) ω
  exact (Finset.measurable_fun_sum _ fun i _ => h.pobs_meas i).add
    (Finset.measurable_fun_sum _ fun i _ => (h.vobs_meas h1 i).indicator (h.active_meas i))

lemma reach_meas (j : ℕ) (hacc : ∀ j', j' < j → MeasurableSet {ω | P.Acc j' ω}) :
    MeasurableSet (P.reach j) := by
  have : P.reach j = ⋂ j' ∈ {j' | j' < j}, {ω | P.Acc j' ω}ᶜ := by
    ext ω
    simp [reach]
  rw [this]
  exact MeasurableSet.iInter fun j' => MeasurableSet.iInter fun hj' => (hacc j' hj').compl

end gen

section spec

variable [Countable α] {P} {θ s : Fin K → ℝ}

lemma planM_plan (hA : P.Adm θ s) (j : ℕ) : PlanM (mΩ := P.planSig j) P j :=
  PlanM.mk (mΩ := P.planSig j)
    (fun i ℓ t => obsSig_ev (D := fun h m => h < j ∨ (h = j ∧ m = 0)) (Or.inr ⟨rfl, rfl⟩) i ℓ t)
    (fun i ℓ t => obsSig_cal (D := fun h m => h < j ∨ (h = j ∧ m = 0)) (Or.inr ⟨rfl, rfl⟩) i ℓ t)
    (hA.plan_act j) (hA.plan_U j) (hA.plan_p j)

lemma acc_hist (hA : P.Adm θ s) (j : ℕ) : MeasurableSet[P.histSig (j + 1)] {ω | P.Acc j ω} :=
  PlanM.acc_meas (mΩ := P.histSig (j + 1)) ((planM_plan hA j).mono (P.planSig_le_histSig j))
    fun i ℓ t => ⟨obsSig_ev (D := fun h _ => h < j + 1) (Nat.lt_succ_self j) i ℓ t,
      obsSig_cal (D := fun h _ => h < j + 1) (Nat.lt_succ_self j) i ℓ t⟩

/-- `{H > j}` is an event of the history before attempt `j`. -/
lemma reach_hist (hA : P.Adm θ s) (j : ℕ) : MeasurableSet[P.histSig j] (P.reach j) :=
  reach_meas (mΩ := P.histSig j) j fun j' hj' =>
    P.histSig_mono (Nat.succ_le_of_lt hj') _ (acc_hist hA j')

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ 𝒞 : ℕ → Fin K → ℕ → ℕ → Filtration ℕ m0}

lemma obs_meas (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (h : ℕ) (i : Fin K)
    (m ℓ t : ℕ) : Measurable (P.Yev h i m ℓ t) ∧ Measurable (P.Ycal h i m ℓ t) :=
  ⟨(hC.epoch h).ev_meas i m ℓ t, (hC.epoch h).cal_meas i m ℓ t⟩

lemma sig_le_m0 (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (D : ℕ → ℕ → Prop) :
    obsSig P.Yev P.Ycal D ≤ m0 :=
  obsSig_le fun h i m ℓ t _ => obs_meas hC h i m ℓ t

lemma histSig_le_F (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (j : ℕ) (i : Fin K)
    (m ℓ : ℕ) : P.histSig j ≤ ℱ j i m ℓ 0 :=
  obsSig_le fun h i' m' ℓ' t hD => hC.epochs_past j i m ℓ h i' m' ℓ' t hD

lemma planSig_le_F (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (j : ℕ) (i : Fin K)
    (ℓ : ℕ) : P.planSig j ≤ ℱ j i 1 ℓ 0 :=
  obsSig_le fun h i' m' ℓ' t hD => by
    rcases hD with hD | ⟨h1, h2⟩
    · exact hC.epochs_past j i 1 ℓ h i' m' ℓ' t hD
    · subst h1 h2
      exact (hC.epoch h).rounds_past i 1 ℓ i' 0 ℓ' t one_pos

lemma histSig_le_C (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞) (j : ℕ) (i : Fin K)
    (m ℓ : ℕ) : P.histSig j ≤ 𝒞 j i m ℓ 0 :=
  obsSig_le fun h i' m' ℓ' t hD => hK.epochs_past_cal j i m ℓ h i' m' ℓ' t hD

lemma planSig_le_C (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞) (j : ℕ) (i : Fin K)
    (ℓ : ℕ) : P.planSig j ≤ 𝒞 j i 1 ℓ 0 :=
  obsSig_le fun h i' m' ℓ' t hD => by
    rcases hD with hD | ⟨h1, h2⟩
    · exact hK.epochs_past_cal j i 1 ℓ h i' m' ℓ' t hD
    · subst h1 h2
      exact (hK.epoch h).rounds_past_cal i 1 ℓ i' 0 ℓ' t one_pos

lemma reach_m0 (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (j : ℕ) :
    MeasurableSet (P.reach j) :=
  sig_le_m0 hC _ _ (reach_hist hA j)

lemma planM_m0 (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (j : ℕ) :
    PlanM (mΩ := m0) P j :=
  (planM_plan hA j).mono (sig_le_m0 hC _)

end spec

/-! ### Attempts: conditional failure, `eq:c11-attempts`, almost-sure return, safety -/

section prob

variable [Countable α] {P} {θ s : Fin K → ℝ} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ 𝒞 : ℕ → Fin K → ℕ → ℕ → Filtration ℕ m0}

lemma r_pos (hA : P.Adm θ s) : 0 < P.r := by
  have := hA.ε_pos
  unfold r; positivity

lemma r_le (hA : P.Adm θ s) : P.r ≤ 1 / 16 := by
  have := hA.ε_le
  unfold r; linarith

/-- All pilot errors: conditional on the entry history of attempt `j`, the pilot centre of
terminal `i` misses `θ_i` by more than `r` with probability at most `η_p`
(`c11_single_safety`). -/
theorem pilot_cov (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (j : ℕ)
    (i : Fin K) {G : Set Ω} (hG : ∀ ℓ, MeasurableSet[ℱ j i 0 ℓ 0] G) :
    μ (G ∩ {ω | P.r < |P.pc j i ω - θ i|}) ≤ ENNReal.ofReal P.etaP * μ G :=
  c11_single_safety (μ := μ) (ℱ j i 0) (Y := P.Yev j i 0)
    (cal := fun ℓ => stageMean (P.Ycal j i 0 ℓ) ℓ) (θ := θ i) (r := P.r) (η := P.etaP)
    (T := P.Tb P.etaP) (stop := P.pstop j i) (H := G)
    P.etaP_pos (P.etaP_le.trans (by norm_num)) (fun ℓ => (hA.tok _ ℓ).1)
    ((hC.epoch j).ev_adapted i 0) ((hC.epoch j).ev_range i 0)
    ⟨(hA.θ_mem i).1, (hA.θ_mem i).2⟩ ((hC.epoch j).ev_mean i 0)
    (fun ℓ => CloseC12.measurable_stageMean (mΩ := ℱ j i 0 ℓ 0) ℓ ((hC.epoch j).cal_past i 0 ℓ))
    (fun ℓ ω => CloseC12.stageMean_mem ((hC.epoch j).cal_range i 0 ℓ) ℓ ω) hG
    (fun ω _ => stpR_spec P.etaP_pos (r_pos hA) (hA.tok _) ω)

/-- All validation errors: conditional on the planning history of attempt `j`, the validation
centre of terminal `i` misses `θ_i` by more than `r` with probability at most `1/(16K)` (every
confidence level is at most `1/(16K)`; the cells of the frozen pair `(a, U)` cost nothing). -/
theorem val_cov (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (j : ℕ)
    (i : Fin K) {G : Set Ω} (hG : ∀ ℓ, MeasurableSet[ℱ j i 1 ℓ 0] G) :
    μ (G ∩ {ω | P.r < |P.vc j i ω - θ i|}) ≤ ENNReal.ofReal P.etaP * μ G := by
  have hGm : MeasurableSet G := (ℱ j i 1 0).le 0 _ (hG 0)
  have hcellF : ∀ ℓ k, MeasurableSet[ℱ j i 1 ℓ 0] {ω | (P.act j ω, P.Uset j ω) = k} :=
    fun ℓ k => planSig_le_F hC j i ℓ _ (PlanM.cell (mΩ := P.planSig j) (planM_plan hA j) k)
  refine measure_inter_le_of_cells hGm (len := fun ω => (P.act j ω, P.Uset j ω))
    (fun k => (ℱ j i 1 0).le 0 _ (hcellF 0 k)) fun k => ?_
  obtain ⟨a, V⟩ := k
  by_cases hV : V.Nonempty
  · have key := c11_single_safety (μ := μ) (ℱ j i 1) (Y := P.Yev j i 1)
      (cal := fun ℓ => stageMean (P.Ycal j i 1 ℓ) ℓ) (θ := θ i) (r := P.r)
      (η := P.etaV j a V i) (T := P.Tb (P.etaV j a V i)) (stop := P.vstopF j a V i)
      (H := G ∩ {ω | (P.act j ω, P.Uset j ω) = (a, V)})
      (P.etaV_pos hA.δ_pos j a hV i)
      ((P.etaV_le j a V i).trans (P.etaP_le.trans (by norm_num))) (fun ℓ => (hA.tok _ ℓ).1)
      ((hC.epoch j).ev_adapted i 1) ((hC.epoch j).ev_range i 1)
      ⟨(hA.θ_mem i).1, (hA.θ_mem i).2⟩ ((hC.epoch j).ev_mean i 1)
      (fun ℓ => CloseC12.measurable_stageMean (mΩ := ℱ j i 1 ℓ 0) ℓ
        ((hC.epoch j).cal_past i 1 ℓ))
      (fun ℓ ω => CloseC12.stageMean_mem ((hC.epoch j).cal_range i 1 ℓ) ℓ ω)
      (fun ℓ => (hG ℓ).inter (hcellF ℓ (a, V)))
      (fun ω _ => stpR_spec (P.etaV_pos hA.δ_pos j a hV i) (r_pos hA) (hA.tok _) ω)
    refine (measure_mono ?_).trans (key.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (P.etaV_le j a V i)) le_rfl))
    rintro ω ⟨hω, hbad⟩
    refine ⟨hω, ?_⟩
    have hk : (P.act j ω, P.Uset j ω) = (a, V) := hω.2
    have h1 : P.act j ω = a := (Prod.ext_iff.1 hk).1
    have h2 : P.Uset j ω = V := (Prod.ext_iff.1 hk).2
    have e : P.vstop j i ω = P.vstopF j a V i ω := by
      unfold vstop
      rw [h1, h2]
    have hbad' : P.r < |P.vc j i ω - θ i| := hbad
    unfold vc at hbad'
    rw [e] at hbad'
    exact hbad'
  · have hempty : (G ∩ {ω | (P.act j ω, P.Uset j ω) = (a, V)}) ∩
        {ω | P.r < |P.vc j i ω - θ i|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro ω ⟨⟨-, hk⟩, -⟩
      have hk' : (P.act j ω, P.Uset j ω) = (a, V) := hk
      have h2 : P.Uset j ω = V := (Prod.ext_iff.1 hk').2
      exact hV (h2 ▸ Uset_nonempty j ω)
    rw [hempty, measure_empty]
    simp

/-- **Conditional attempt failure `≤ 1/16 + 1/16 = 1/8`** (step 3): conditional on any entry
history `E0 ∩ {H > j}` of attempt `j`, the attempt fails with probability at most `1/8`. -/
theorem attempt_fail (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) (j : ℕ)
    {E0 : Set Ω} (hE0 : ∀ i m ℓ, MeasurableSet[ℱ j i m ℓ 0] E0) :
    μ (E0 ∩ P.reach (j + 1)) ≤ ENNReal.ofReal (1 / 8) * μ (E0 ∩ P.reach j) := by
  have hG : ∀ i m ℓ, MeasurableSet[ℱ j i m ℓ 0] (E0 ∩ P.reach j) := fun i m ℓ =>
    (hE0 i m ℓ).inter (histSig_le_F hC j i m ℓ _ (reach_hist hA j))
  have hsub : E0 ∩ P.reach (j + 1) ⊆
      (⋃ i, (E0 ∩ P.reach j) ∩ {ω | P.r < |P.pc j i ω - θ i|}) ∪
        ⋃ i, (E0 ∩ P.reach j) ∩ {ω | P.r < |P.vc j i ω - θ i|} := by
    rintro ω ⟨hE, hr⟩
    have hrj : ω ∈ P.reach j := fun j' hj' => hr j' (Nat.lt_succ_of_lt hj')
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, not_or,
      not_exists, not_and, not_lt] at hcon
    exact hr j (Nat.lt_succ_self j) (accept_det hA.ε_pos.le hA.fb_mem j ω
      (fun i => hcon.1 i ⟨hE, hrj⟩) (fun i => hcon.2 i ⟨hE, hrj⟩))
  have hsum : ∀ A : Fin K → Set Ω,
      (∀ i, μ ((E0 ∩ P.reach j) ∩ A i) ≤ ENNReal.ofReal P.etaP * μ (E0 ∩ P.reach j)) →
      μ (⋃ i, (E0 ∩ P.reach j) ∩ A i) ≤ ENNReal.ofReal (1 / 16) * μ (E0 ∩ P.reach j) := by
    intro A hAi
    calc μ (⋃ i, (E0 ∩ P.reach j) ∩ A i) ≤ ∑ i, μ ((E0 ∩ P.reach j) ∩ A i) :=
          measure_iUnion_fintype_le μ _
      _ ≤ ∑ _i : Fin K, ENNReal.ofReal P.etaP * μ (E0 ∩ P.reach j) :=
          sum_le_sum fun i _ => hAi i
      _ = ENNReal.ofReal (1 / 16) * μ (E0 ∩ P.reach j) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K), P.K_mul_etaP]
  calc μ (E0 ∩ P.reach (j + 1)) ≤ μ ((⋃ i, (E0 ∩ P.reach j) ∩ {ω | P.r < |P.pc j i ω - θ i|}) ∪
          ⋃ i, (E0 ∩ P.reach j) ∩ {ω | P.r < |P.vc j i ω - θ i|}) := measure_mono hsub
    _ ≤ μ (⋃ i, (E0 ∩ P.reach j) ∩ {ω | P.r < |P.pc j i ω - θ i|}) +
          μ (⋃ i, (E0 ∩ P.reach j) ∩ {ω | P.r < |P.vc j i ω - θ i|}) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / 16) * μ (E0 ∩ P.reach j) +
          ENNReal.ofReal (1 / 16) * μ (E0 ∩ P.reach j) :=
        add_le_add (hsum _ fun i => pilot_cov hA hC j i (hG i 0))
          (hsum _ fun i => val_cov hA hC j i (hG i 1))
    _ = ENNReal.ofReal (1 / 8) * μ (E0 ∩ P.reach j) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- **`eq:c11-attempts`, first half**: conditional on every initial history `E0`,
`P(H > j) ≤ (1/8)^j`. -/
theorem reach_prob (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    {E0 : Set Ω} (hE0 : ∀ j i m ℓ, MeasurableSet[ℱ j i m ℓ 0] E0) (j : ℕ) :
    μ (E0 ∩ P.reach j) ≤ ENNReal.ofReal ((1 / 8) ^ j) * μ E0 := by
  induction j with
  | zero =>
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    exact measure_mono Set.inter_subset_left
  | succ j ih =>
    calc μ (E0 ∩ P.reach (j + 1)) ≤ ENNReal.ofReal (1 / 8) * μ (E0 ∩ P.reach j) :=
          attempt_fail hA hC j (hE0 j)
      _ ≤ ENNReal.ofReal (1 / 8) * (ENNReal.ofReal ((1 / 8) ^ j) * μ E0) :=
          mul_le_mul' le_rfl ih
      _ = ENNReal.ofReal ((1 / 8) ^ (j + 1)) * μ E0 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), pow_succ']

/-- **Almost-sure return**: conditional on every initial history, the policy makes infinitely
many attempts with probability zero. -/
theorem return_ae (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    {E0 : Set Ω} (hE0 : ∀ j i m ℓ, MeasurableSet[ℱ j i m ℓ 0] E0) :
    μ (E0 ∩ ⋂ j, P.reach j) = 0 := by
  have hb : ∀ j, μ (E0 ∩ ⋂ j, P.reach j) ≤ ENNReal.ofReal ((1 / 8) ^ j) * μ E0 := fun j =>
    (measure_mono (Set.inter_subset_inter_right _ (Set.iInter_subset _ j))).trans
      (reach_prob hA hC hE0 j)
  have hlim : Filter.Tendsto (fun j : ℕ => ENNReal.ofReal ((1 / 8 : ℝ) ^ j) * μ E0)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j : ℕ => (1 / 8 : ℝ) ^ j) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1)
      (Or.inr (measure_ne_top μ E0))
    simpa using h3
  exact le_antisymm (ge_of_tendsto' hlim hb) zero_le

lemma tsum_geom_eighth : ∑' j : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ j) = ENNReal.ofReal (8 / 7) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **`eq:c11-attempts`, second half**: conditional on every initial history, `E H ≤ 8/7`. -/
theorem attempts_expect (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    {E0 : Set Ω} (hE0 : ∀ j i m ℓ, MeasurableSet[ℱ j i m ℓ 0] E0) :
    ∫⁻ ω in E0, P.attempts ω ∂μ ≤ ENNReal.ofReal (8 / 7) * μ E0 := by
  have hreach : ∀ j, MeasurableSet (P.reach j) := fun j => reach_m0 hA hC j
  unfold attempts
  rw [lintegral_tsum (fun j => (measurable_const.indicator (hreach j)).aemeasurable)]
  calc ∑' j, ∫⁻ ω in E0, (P.reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      = ∑' j, μ (E0 ∩ P.reach j) := by
        congr 1
        funext j
        rw [CloseC12.setLIntegral_indicator_inter (hreach j), setLIntegral_one]
    _ ≤ ∑' j, ENNReal.ofReal ((1 / 8) ^ j) * μ E0 :=
        ENNReal.tsum_le_tsum fun j => reach_prob hA hC hE0 j
    _ = ENNReal.ofReal (8 / 7) * μ E0 := by rw [ENNReal.tsum_mul_right, tsum_geom_eighth]

/-- **`δ`-safety of the complete policy** (`thm:c11-safety` via `c11_safety_policy`): the
probability that some attempt returns an incorrect action is at most `δ`.  Pilot budgets are not
charged to the error budget. -/
theorem safety (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ) :
    μ (⋃ j, P.reach j ∩ {ω | P.Acc j ω ∧ Incorrect θ P.ε (P.S (P.act j ω))}) ≤
      ENNReal.ofReal P.δ := by
  have key := CloseC10.c11_safety_policy (μ := μ) (ι := Fin K) P.S (θ := θ)
    (fun i => ⟨(hA.θ_mem i).1, (hA.θ_mem i).2⟩) (ε := P.ε) (δ := P.δ) (r := P.r)
    hA.ε_pos.le hA.δ_pos P.planSig (fun j i => ℱ j i 1) (fun j i => P.Yev j i 1)
    (fun j i ℓ => stageMean (P.Ycal j i 1 ℓ) ℓ)
    (fun j i ℓ => planSig_le_F hC j i ℓ) (fun j i => (hC.epoch j).ev_adapted i 1)
    (fun j i => (hC.epoch j).ev_range i 1) (fun j i => (hC.epoch j).ev_mean i 1)
    (fun j i ℓ => CloseC12.measurable_stageMean (mΩ := ℱ j i 1 ℓ 0) ℓ
      ((hC.epoch j).cal_past i 1 ℓ))
    (fun j i ℓ ω => CloseC12.stageMean_mem ((hC.epoch j).cal_range i 1 ℓ) ℓ ω)
    P.act (fun j a => PlanM.act_meas (mΩ := P.planSig j) (planM_plan hA j) a)
    P.Uset (fun j V => PlanM.Uset_meas (mΩ := P.planSig j) (planM_plan hA j) V)
    (fun j ω => (inv hA.ε_pos.le hA.fb_mem j ω).1)
    P.reach (fun j => P.histSig_le_planSig j _ (reach_hist hA j))
    (fun j a V i => P.Tb (P.etaV j a V i))
    (fun j a V z hz ℓ => by
      have h := (hA.tok (P.etaV j a V z) ℓ).1
      have e : P.etaV j a V z = min (P.δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / 2)
          (1 / (16 * (K : ℝ))) := by
        simp only [etaV, if_neg hz, alpha, etaP]
      rw [Fintype.card_fin]
      rw [e] at h
      rw [e]
      exact h)
    (fun j a V y hV hy ℓ => by
      have h := (hA.tok (P.etaV j a V y) ℓ).1
      have e : P.etaV j a V y = min (P.δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / (2 * (V.card : ℝ)))
          (1 / (16 * (K : ℝ))) := by
        simp only [etaV, if_pos (hV hy), alpha, etaP]
      rw [Fintype.card_fin]
      rw [e] at h
      rw [e]
      exact h)
    P.vstop
    (fun j i ω _ => stpR_spec (P.etaV_pos hA.δ_pos j _ (Uset_nonempty j ω) i) (r_pos hA)
      (hA.tok _) ω)
  refine le_trans (measure_mono (Set.iUnion_mono fun j => ?_)) key
  rintro ω ⟨hr, hacc, hinc⟩
  exact ⟨hr, hinc, hacc⟩

end prob

/-! ### Cost: `eq:c11-total-cost` -/

/-- `S_D = ∑_i D_i` (`eq:c11-D` with `r = ε/16`). -/
def SD (s : Fin K → ℝ) : ℝ := ∑ i, CloseC10.Dr (s i) P.r

/-- `S_B = ∑_i B_i(η_p)` (`eq:c11-B`). -/
def SB (s : Fin K → ℝ) : ℝ := ∑ i, CloseC10.Br P.etaP (s i) P.r

/-- The bound `B_i(η_p) + 128 D_i [log(2/δ) + 2j log 2]` on the conditional expected cost of a
validation call of attempt `j`. -/
def Bv (s : Fin K → ℝ) (j : ℕ) (i : Fin K) : ℝ :=
  CloseC10.Br P.etaP (s i) P.r +
    128 * CloseC10.Dr (s i) P.r * (Real.log (2 / P.δ) + 2 * (j : ℝ) * Real.log 2)

section cost

variable [Countable α] {P} {θ s : Fin K → ℝ} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ 𝒞 : ℕ → Fin K → ℕ → ℕ → Filtration ℕ m0}

/-- Every reached pilot call has conditional expected cost at most `B_i(η_p)`
(`c11_single_cost`). -/
theorem pilot_cost (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞) (j : ℕ) (i : Fin K) {G : Set Ω}
    (hG : ∀ ℓ, MeasurableSet[𝒞 j i 0 ℓ 0] G) :
    ∫⁻ ω in G, (P.pobs j i ω : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (CloseC10.Br P.etaP (s i) P.r) * μ G :=
  CloseC10.c11_single_cost (μ := μ) (𝒞 j i 0) (ℱ j i 0) (P.Ycal j i 0) (P.Yev j i 0) (θ i) (s i)
    P.r P.etaP (P.Tb P.etaP) (P.pstop j i) G (r_pos hA) (r_le hA) P.etaP_pos
    (lt_of_le_of_lt P.etaP_le (by norm_num)) (hA.s_mem i).1 (hA.s_mem i).2
    ⟨(hA.θ_mem i).1, (hA.θ_mem i).2⟩ (hA.tok _)
    ((hK.epoch j).cal_adapted i 0) ((hC.epoch j).cal_range i 0) ((hK.epoch j).cal_mean i 0)
    ((hK.epoch j).cal_var i 0) ((hK.epoch j).cal_le i 0) ((hC.epoch j).ev_adapted i 0)
    ((hC.epoch j).ev_range i 0) ((hC.epoch j).ev_mean i 0) ((hK.epoch j).ev_var i 0) hG
    ⟨fun ω => stpR_spec P.etaP_pos (r_pos hA) (hA.tok _) ω, fun ω ℓ hℓ => stpR_min hℓ⟩

/-- Every reached validation call has conditional expected cost at most
`B_i(η_p) + 128 D_i [log(2/δ) + 2j log 2]`: `c11_single_cost` on each cell of the frozen pair
`(a, U)`, `B_i` affine in `log(1/η)` (`Br_shift`), and `η_{j,i} ≥ η_{min,j}` (`etaV_low`).
Coordinates that are not measured cost nothing. -/
theorem val_cost (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞) (j : ℕ) (i : Fin K) {G : Set Ω}
    (hG : ∀ ℓ, MeasurableSet[𝒞 j i 1 ℓ 0] G) :
    ∫⁻ ω in G, Set.indicator {ω | i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω}
        (fun ω => (P.vobs j i ω : ℝ≥0∞)) ω ∂μ ≤ ENNReal.ofReal (P.Bv s j i) * μ G := by
  have hGm : MeasurableSet G := (𝒞 j i 1 0).le 0 _ (hG 0)
  have hcellC : ∀ ℓ k, MeasurableSet[𝒞 j i 1 ℓ 0] {ω | (P.act j ω, P.Uset j ω) = k} :=
    fun ℓ k => planSig_le_C hK j i ℓ _ (PlanM.cell (mΩ := P.planSig j) (planM_plan hA j) k)
  have hcellm : ∀ k, MeasurableSet {ω | (P.act j ω, P.Uset j ω) = k} := fun k =>
    (𝒞 j i 1 0).le 0 _ (hcellC 0 k)
  refine lintegral_le_of_cells hGm (len := fun ω => (P.act j ω, P.Uset j ω)) hcellm fun k => ?_
  obtain ⟨a, V⟩ := k
  by_cases hact : V.Nonempty ∧ (i ∉ P.S a ∨ i ∈ V)
  · obtain ⟨hV, hin⟩ := hact
    have hηpos := P.etaV_pos hA.δ_pos j a hV i
    have key := CloseC10.c11_single_cost (μ := μ) (𝒞 j i 1) (ℱ j i 1) (P.Ycal j i 1)
      (P.Yev j i 1) (θ i) (s i) P.r (P.etaV j a V i) (P.Tb (P.etaV j a V i))
      (P.vstopF j a V i) (G ∩ {ω | (P.act j ω, P.Uset j ω) = (a, V)}) (r_pos hA) (r_le hA)
      hηpos (lt_of_le_of_lt ((P.etaV_le j a V i).trans P.etaP_le) (by norm_num))
      (hA.s_mem i).1 (hA.s_mem i).2 ⟨(hA.θ_mem i).1, (hA.θ_mem i).2⟩ (hA.tok _)
      ((hK.epoch j).cal_adapted i 1) ((hC.epoch j).cal_range i 1) ((hK.epoch j).cal_mean i 1)
      ((hK.epoch j).cal_var i 1) ((hK.epoch j).cal_le i 1) ((hC.epoch j).ev_adapted i 1)
      ((hC.epoch j).ev_range i 1) ((hC.epoch j).ev_mean i 1) ((hK.epoch j).ev_var i 1)
      (fun ℓ => (hG ℓ).inter (hcellC ℓ (a, V)))
      ⟨fun ω => stpR_spec hηpos (r_pos hA) (hA.tok _) ω, fun ω ℓ hℓ => stpR_min hℓ⟩
    have hle : ∫⁻ ω in G ∩ {ω | (P.act j ω, P.Uset j ω) = (a, V)},
        Set.indicator {ω | i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω}
          (fun ω => (P.vobs j i ω : ℝ≥0∞)) ω ∂μ ≤
        ∫⁻ ω in G ∩ {ω | (P.act j ω, P.Uset j ω) = (a, V)},
          ((∑ ℓ ∈ range (P.vstopF j a V i ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ := by
      refine setLIntegral_mono' (hGm.inter (hcellm (a, V))) fun ω hω => ?_
      have hk : (P.act j ω, P.Uset j ω) = (a, V) := hω.2
      have h1 : P.act j ω = a := (Prod.ext_iff.1 hk).1
      have h2 : P.Uset j ω = V := (Prod.ext_iff.1 hk).2
      have e : P.vstop j i ω = P.vstopF j a V i ω := by
        unfold vstop
        rw [h1, h2]
      refine (Set.indicator_le_self _ _ ω).trans ?_
      show ((P.vobs j i ω : ℕ) : ℝ≥0∞) ≤ _
      unfold vobs
      rw [e]
    refine hle.trans (key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
    exact Br_shift j (Dr_nonneg (hA.s_mem i).1 (r_pos hA) (r_le hA)) hηpos P.etaP_pos hA.δ_pos
      (P.etaV_low hA.δ_pos hA.δ_le j a hV i)
  · have hz : ∫⁻ ω in G ∩ {ω | (P.act j ω, P.Uset j ω) = (a, V)},
        Set.indicator {ω | i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω}
          (fun ω => (P.vobs j i ω : ℝ≥0∞)) ω ∂μ ≤
        ∫⁻ _ω in G ∩ {ω | (P.act j ω, P.Uset j ω) = (a, V)}, (0 : ℝ≥0∞) ∂μ := by
      refine setLIntegral_mono' (hGm.inter (hcellm (a, V))) fun ω hω => ?_
      have hk : (P.act j ω, P.Uset j ω) = (a, V) := hω.2
      have h1 : P.act j ω = a := (Prod.ext_iff.1 hk).1
      have h2 : P.Uset j ω = V := (Prod.ext_iff.1 hk).2
      have hnot : ω ∉ {ω | i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω} := by
        intro hmem
        have hmem' : i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω := hmem
        rw [h1, h2] at hmem'
        exact hact ⟨h2 ▸ Uset_nonempty j ω, hmem'⟩
      rw [Set.indicator_of_notMem hnot]
    exact hz.trans (by simp)

lemma Bv_nonneg (hA : P.Adm θ s) (j : ℕ) (i : Fin K) :
    0 ≤ CloseC10.Br P.etaP (s i) P.r ∧ 0 ≤ P.Bv s j i := by
  have hB := Br_nonneg (hA.s_mem i).1 (r_pos hA) (r_le hA) P.etaP_pos
    (P.etaP_le.trans (by norm_num))
  have hD := Dr_nonneg (hA.s_mem i).1 (r_pos hA) (r_le hA)
  have hl : 0 ≤ Real.log (2 / P.δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hA.δ_pos]; linarith [hA.δ_le])
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hB, ?_⟩
  unfold Bv
  positivity

/-- **Conditional cost of a reached attempt**: pilot `≤ S_B`, validation
`≤ S_B + 128 S_D [log(2/δ) + 2j log 2]` (step 4, summed over all terminals, which covers every
selected active subset). -/
theorem attempt_cost (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞) (j : ℕ) {G : Set Ω}
    (hG : ∀ i m ℓ, MeasurableSet[𝒞 j i m ℓ 0] G) :
    ∫⁻ ω in G, P.cost j ω ∂μ ≤
      ENNReal.ofReal (2 * P.SB s + 128 * P.SD s *
        (Real.log (2 / P.δ) + 2 * (j : ℝ) * Real.log 2)) * μ G := by
  have hpl := planM_m0 hA hC j
  have h1 : ∀ i ℓ t, Measurable (P.Yev j i 1 ℓ t) ∧ Measurable (P.Ycal j i 1 ℓ t) :=
    fun i ℓ t => obs_meas hC j i 1 ℓ t
  have hpm : ∀ i, Measurable fun ω => (P.pobs j i ω : ℝ≥0∞) := fun i => hpl.pobs_meas i
  have hvm : ∀ i, Measurable (Set.indicator {ω | i ∉ P.S (P.act j ω) ∨ i ∈ P.Uset j ω}
      (fun ω => (P.vobs j i ω : ℝ≥0∞))) := fun i =>
    (hpl.vobs_meas h1 i).indicator (hpl.active_meas i)
  have e : 2 * P.SB s + 128 * P.SD s * (Real.log (2 / P.δ) + 2 * (j : ℝ) * Real.log 2) =
      ∑ i, (CloseC10.Br P.etaP (s i) P.r + P.Bv s j i) := by
    simp only [Bv, SB, SD, sum_add_distrib, ← sum_mul, ← mul_sum]
    ring
  unfold cost
  rw [lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => hpm i),
    lintegral_finsetSum _ (fun i _ => hpm i), lintegral_finsetSum _ (fun i _ => hvm i),
    ← sum_add_distrib, e,
    ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      add_nonneg (Bv_nonneg hA j i).1 (Bv_nonneg hA j i).2), sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_add (Bv_nonneg hA j i).1 (Bv_nonneg hA j i).2, add_mul]
  exact add_le_add (pilot_cost hA hC hK j i (hG i 0)) (val_cost hA hC hK j i (hG i 1))

lemma hasSum_attempt_weights (A B : ℝ) :
    HasSum (fun j : ℕ => (A + B * (j : ℝ)) * (1 / 8 : ℝ) ^ j) (A * (8 / 7) + B * (8 / 49)) := by
  have g1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1)).mul_left A
  have g2 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 8 : ℝ))
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)).mul_left B
  have e1 : (fun j : ℕ => (A + B * (j : ℝ)) * (1 / 8 : ℝ) ^ j) =
      fun j : ℕ => A * (1 / 8 : ℝ) ^ j + B * ((j : ℝ) * (1 / 8 : ℝ) ^ j) := by
    funext j; ring
  have e2 : A * (8 / 7) + B * (8 / 49) =
      A * (1 - 1 / 8 : ℝ)⁻¹ + B * ((1 / 8 : ℝ) / (1 - 1 / 8) ^ 2) := by
    norm_num
  rw [e1, e2]
  exact g1.add g2

/-- **`eq:c11-total-cost`**: conditional on every initial history `E0` (of charged cost
`N_init`),
`E τ ≤ N_init + (16/7) S_B + (1024/7) S_D log(2/δ) + (2048 log 2/49) S_D`.
Attempt costs are multiplied by their reach probabilities and summed with
`∑ (1/8)^j = 8/7`, `∑ j (1/8)^j = 8/49`; only conditional cost bounds are used. -/
theorem total_cost (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞) {E0 : Set Ω}
    (hE0 : ∀ j i m ℓ, MeasurableSet[𝒞 j i m ℓ 0] E0) {Ninit : ℝ} (hN : 0 ≤ Ninit) :
    ∫⁻ ω in E0, P.tau Ninit ω ∂μ ≤
      ENNReal.ofReal (Ninit + 16 / 7 * P.SB s + 1024 / 7 * P.SD s * Real.log (2 / P.δ) +
        2048 * Real.log 2 / 49 * P.SD s) * μ E0 := by
  have hSB : 0 ≤ P.SB s := sum_nonneg fun i _ => (Bv_nonneg hA 0 i).1
  have hSD : 0 ≤ P.SD s := sum_nonneg fun i _ =>
    Dr_nonneg (hA.s_mem i).1 (r_pos hA) (r_le hA)
  have hl : 0 ≤ Real.log (2 / P.δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hA.δ_pos]; linarith [hA.δ_le])
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 * P.SB s + 128 * P.SD s * Real.log (2 / P.δ) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 256 * P.SD s * Real.log 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hE0F : ∀ j i m ℓ, MeasurableSet[ℱ j i m ℓ 0] E0 := fun j i m ℓ =>
    (hK.epoch j).cal_le i m ℓ 0 _ (hE0 j i m ℓ)
  have hreach : ∀ j, MeasurableSet (P.reach j) := fun j => reach_m0 hA hC j
  have hcostm : ∀ j, Measurable (P.cost j) := fun j =>
    (planM_m0 hA hC j).cost_meas fun i ℓ t => obs_meas hC j i 1 ℓ t
  have hj : ∀ j : ℕ, ∫⁻ ω in E0, (P.reach j).indicator (P.cost j) ω ∂μ ≤
      ENNReal.ofReal ((A + B * (j : ℝ)) * (1 / 8) ^ j) * μ E0 := by
    intro j
    rw [CloseC12.setLIntegral_indicator_inter (hreach j)]
    have hG : ∀ i m ℓ, MeasurableSet[𝒞 j i m ℓ 0] (E0 ∩ P.reach j) := fun i m ℓ =>
      (hE0 j i m ℓ).inter (histSig_le_C hK j i m ℓ _ (reach_hist hA j))
    have e : 2 * P.SB s + 128 * P.SD s * (Real.log (2 / P.δ) + 2 * (j : ℝ) * Real.log 2) =
        A + B * (j : ℝ) := by
      rw [hAdef, hBdef]; ring
    calc ∫⁻ ω in E0 ∩ P.reach j, P.cost j ω ∂μ
        ≤ ENNReal.ofReal (2 * P.SB s + 128 * P.SD s *
            (Real.log (2 / P.δ) + 2 * (j : ℝ) * Real.log 2)) * μ (E0 ∩ P.reach j) :=
          attempt_cost hA hC hK j hG
      _ ≤ ENNReal.ofReal (A + B * (j : ℝ)) * (ENNReal.ofReal ((1 / 8) ^ j) * μ E0) := by
          rw [e]
          exact mul_le_mul' le_rfl (reach_prob hA hC hE0F j)
      _ = ENNReal.ofReal ((A + B * (j : ℝ)) * (1 / 8) ^ j) * μ E0 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hs1 := hasSum_attempt_weights A B
  unfold tau
  rw [lintegral_add_left measurable_const,
    lintegral_tsum (fun j => ((hcostm j).indicator (hreach j)).aemeasurable)]
  calc ∫⁻ _ω in E0, ENNReal.ofReal Ninit ∂μ +
        ∑' j, ∫⁻ ω in E0, (P.reach j).indicator (P.cost j) ω ∂μ
      ≤ ENNReal.ofReal Ninit * μ E0 +
        ∑' j : ℕ, ENNReal.ofReal ((A + B * (j : ℝ)) * (1 / 8) ^ j) * μ E0 :=
        add_le_add (by rw [setLIntegral_const]) (ENNReal.tsum_le_tsum hj)
    _ = ENNReal.ofReal (Ninit + (A * (8 / 7) + B * (8 / 49))) * μ E0 := by
        rw [ENNReal.tsum_mul_right,
          ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs1.summable, hs1.tsum_eq,
          ← add_mul, ← ENNReal.ofReal_add hN (by positivity)]
    _ = ENNReal.ofReal (Ninit + 16 / 7 * P.SB s + 1024 / 7 * P.SD s * Real.log (2 / P.δ) +
          2048 * Real.log 2 / 49 * P.SD s) * μ E0 := by
        congr 2
        rw [hAdef, hBdef]; ring

/-! ### The order form `eq:c11-order` -/

/-- **`eq:c11-order`, with an explicit absolute constant**:
`(16/7) S_B + (1024/7) S_D log(2/δ) + (2048 log 2/49) S_D
  ≤ C (∑_i s_i/ε² + K/ε)(1 + log(K/δ) + log(1/ε))`, `C = 12000 · 32768`.
(`D_i ≤ 32768 (s_i/ε² + 1/ε)`, `D_i ≤ 128/ε²`, substituted in `eq:c11-B`.)  The additive `1` is
needed: for `K = 1`, `δ = ε = 1` the manuscript's bracket `log(K/δ) + log(1/ε)` vanishes while
the cost does not; see `order_bound_two` for `K ≥ 2`. -/
theorem order_bound (hA : P.Adm θ s) :
    16 / 7 * P.SB s + 1024 / 7 * P.SD s * Real.log (2 / P.δ) +
        2048 * Real.log 2 / 49 * P.SD s ≤
      12000 * 32768 * ((∑ i, s i / P.ε ^ 2 + K / P.ε) *
        (1 + Real.log (K / P.δ) + Real.log (1 / P.ε))) := by
  have hε := hA.ε_pos
  have hε1 := hA.ε_le
  have hδ := hA.δ_pos
  have hδ1 := hA.δ_le
  have hK := K_ge_one (K := K)
  have hl2 : Real.log 2 ≤ 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLK : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK
  have hLd : 0 ≤ Real.log (1 / P.δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hLe : 0 ≤ Real.log (1 / P.ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hKd : Real.log (K / P.δ) = Real.log K + Real.log (1 / P.δ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  have h2d : Real.log (2 / P.δ) = Real.log 2 + Real.log (1 / P.δ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (K / P.δ) + Real.log (1 / P.ε) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL, hKd]; positivity
  have hr : P.r = P.ε / 16 := rfl
  have hrpos := r_pos hA
  have hr16 := r_le hA
  have hD : ∀ i, 128 ≤ CloseC10.Dr (s i) P.r ∧ CloseC10.Dr (s i) P.r ≤ 128 / P.ε ^ 2 ∧
      CloseC10.Dr (s i) P.r ≤ 32768 * (s i / P.ε ^ 2 + 1 / P.ε) := by
    intro i
    refine ⟨CloseC10.Dr_ge (hA.s_mem i).1 hrpos hr16, ?_, ?_⟩
    · calc CloseC10.Dr (s i) P.r ≤ 1 / (2 * P.r ^ 2) := min_le_left _ _
        _ = 128 / P.ε ^ 2 := by rw [hr]; field_simp; ring
    · calc CloseC10.Dr (s i) P.r ≤ 128 * (s i / P.r ^ 2 + 1 / P.r) := min_le_right _ _
        _ = 32768 * (s i / P.ε ^ 2) + 2048 * (1 / P.ε) := by rw [hr]; field_simp; ring
        _ ≤ 32768 * (s i / P.ε ^ 2 + 1 / P.ε) := by
            have : 0 < 1 / P.ε := by positivity
            linarith
  have hBi : ∀ i, CloseC10.Br P.etaP (s i) P.r ≤ 5136 * CloseC10.Dr (s i) P.r * (1 + L) := by
    intro i
    obtain ⟨h1, h2, -⟩ := hD i
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = CloseC10.Dr (s i) P.r := ⟨_, rfl⟩
    have hBr : CloseC10.Br P.etaP (s i) P.r = 128 * D * (Real.log (8 / P.etaP) + 1 +
        2 * Real.log 3 + 3 * Real.log (32 * D) + 6) + 16 * D := by rw [hDdef]; rfl
    rw [← hDdef] at h1 h2 ⊢
    rw [hBr]
    have hq1 : Real.log (8 / P.etaP) = 7 * Real.log 2 + Real.log K := by
      have : 8 / P.etaP = 2 ^ 7 * (K : ℝ) := by
        unfold etaP; field_simp; ring
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hq2 : Real.log 3 ≤ 2 * Real.log 2 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
      rw [Real.log_pow] at this
      push_cast at this
      exact this
    have hq3 : Real.log (32 * D) ≤ 12 * Real.log 2 + 2 * Real.log (1 / P.ε) := by
      have h32 : 32 * D ≤ 2 ^ 12 * (1 / P.ε) ^ 2 := by
        calc 32 * D ≤ 32 * (128 / P.ε ^ 2) := by linarith
          _ = 2 ^ 12 * (1 / P.ε) ^ 2 := by field_simp; norm_num
      have e : Real.log (2 ^ 12 * (1 / P.ε) ^ 2) = 12 * Real.log 2 + 2 * Real.log (1 / P.ε) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        ring
      have := Real.log_le_log (by linarith : (0 : ℝ) < 32 * D) h32
      linarith
    have hLK' : Real.log (K : ℝ) ≤ L := by rw [hL, hKd]; linarith
    have hLe' : Real.log (1 / P.ε) ≤ L := by rw [hL, hKd]; linarith
    have hQ : Real.log (8 / P.etaP) + 1 + 2 * Real.log 3 + 3 * Real.log (32 * D) + 6 ≤
        40 * (1 + L) := by
      rw [hq1]; linarith
    have a1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 128 * D)
    have a2 : 0 ≤ D * L := mul_nonneg (by linarith) hL0
    nlinarith
  have hSB : P.SB s ≤ 5136 * P.SD s * (1 + L) := by
    unfold SB SD
    rw [mul_sum, sum_mul]
    exact sum_le_sum fun i _ => hBi i
  have hSD0 : 0 ≤ P.SD s := sum_nonneg fun i _ => by linarith [(hD i).1]
  have hSD : P.SD s ≤ 32768 * (∑ i, s i / P.ε ^ 2 + K / P.ε) := by
    calc P.SD s ≤ ∑ i, 32768 * (s i / P.ε ^ 2 + 1 / P.ε) := sum_le_sum fun i _ => (hD i).2.2
      _ = 32768 * (∑ i, s i / P.ε ^ 2 + K / P.ε) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h2dle : Real.log (2 / P.δ) ≤ 1 + L := by rw [h2d, hL, hKd]; linarith
  have hX0 : 0 ≤ ∑ i, s i / P.ε ^ 2 + K / P.ε :=
    add_nonneg (sum_nonneg fun i _ => div_nonneg (hA.s_mem i).1 (by positivity)) (by positivity)
  have hSL : 0 ≤ P.SD s * L := mul_nonneg hSD0 hL0
  have a : 1024 / 7 * P.SD s * Real.log (2 / P.δ) ≤ 1024 / 7 * P.SD s * (1 + L) :=
    mul_le_mul_of_nonneg_left h2dle (by positivity)
  have b : 2048 * Real.log 2 / 49 * P.SD s ≤ 30 * (P.SD s * (1 + L)) := by nlinarith
  have c : 16 / 7 * P.SB s ≤ 16 / 7 * (5136 * P.SD s * (1 + L)) := by linarith
  have e : 1 + Real.log (K / P.δ) + Real.log (1 / P.ε) = 1 + L := by rw [hL]; ring
  rw [e]
  calc 16 / 7 * P.SB s + 1024 / 7 * P.SD s * Real.log (2 / P.δ) +
        2048 * Real.log 2 / 49 * P.SD s ≤ 12000 * (P.SD s * (1 + L)) := by nlinarith
    _ ≤ 12000 * (32768 * (∑ i, s i / P.ε ^ 2 + K / P.ε) * (1 + L)) := by
        have : P.SD s * (1 + L) ≤ 32768 * (∑ i, s i / P.ε ^ 2 + K / P.ε) * (1 + L) :=
          mul_le_mul_of_nonneg_right hSD (by linarith)
        linarith
    _ = 12000 * 32768 * ((∑ i, s i / P.ε ^ 2 + K / P.ε) * (1 + L)) := by ring

/-- **`eq:c11-order` as printed**, for `K ≥ 2`:
`… ≤ C (∑_i s_i/ε² + K/ε)(log(K/δ) + log(1/ε))`, `C = 3 · 12000 · 32768`. -/
theorem order_bound_two (hA : P.Adm θ s) (hK2 : 2 ≤ K) :
    16 / 7 * P.SB s + 1024 / 7 * P.SD s * Real.log (2 / P.δ) +
        2048 * Real.log 2 / 49 * P.SD s ≤
      3 * 12000 * 32768 * ((∑ i, s i / P.ε ^ 2 + K / P.ε) *
        (Real.log (K / P.δ) + Real.log (1 / P.ε))) := by
  have hε := hA.ε_pos
  have hδ := hA.δ_pos
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hLd : 0 ≤ Real.log (1 / P.δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith [hA.δ_le])
  have hLe : 0 ≤ Real.log (1 / P.ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith [hA.ε_le])
  have hKd : Real.log (K / P.δ) = Real.log K + Real.log (1 / P.δ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  have hLK : Real.log 2 ≤ Real.log (K : ℝ) := Real.log_le_log (by norm_num) hK
  have hX0 : 0 ≤ ∑ i, s i / P.ε ^ 2 + K / P.ε :=
    add_nonneg (sum_nonneg fun i _ => div_nonneg (hA.s_mem i).1 (by positivity)) (by positivity)
  have h3 : 1 + Real.log (K / P.δ) + Real.log (1 / P.ε) ≤
      3 * (Real.log (K / P.δ) + Real.log (1 / P.ε)) := by
    rw [hKd]; linarith
  have := mul_le_mul_of_nonneg_left h3 hX0
  linarith [order_bound hA]

/-! ### `thm:c11-total`, assembled -/

/-- **`thm:c11-total` (Completion and explicit heterogeneous total cost).**

For the complete policy `P` on a table of potential observations satisfying the observation
contracts `EpochContract` (conditional means) and `EpochCostContract` (conditional variances
`≤ s_i`) — the only probabilistic hypotheses — and any event `E0` of the initial history:
1. the policy is `δ`-safe (`c11_safety_policy`): the probability that some attempt returns an
   incorrect action is at most `δ`;
2. it returns almost surely: `P(E0 ∩ {no attempt accepts}) = 0`;
3. `P(H > j | E0) ≤ (1/8)^j` for all `j ≥ 0` and `E[H | E0] ≤ 8/7` (`eq:c11-attempts`);
4. `E[τ | E0] ≤ N_init + (16/7) S_B + (1024/7) S_D log(2/δ) + (2048 log 2/49) S_D`
   (`eq:c11-total-cost`), where `τ` charges all pilot and validation observations of every
   attempt made.
No `s_i` enters the policy. -/
theorem c11_total (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞) {E0 : Set Ω}
    (hE0 : ∀ j i m ℓ, MeasurableSet[𝒞 j i m ℓ 0] E0) {Ninit : ℝ} (hN : 0 ≤ Ninit) :
    μ (⋃ j, P.reach j ∩ {ω | P.Acc j ω ∧ Incorrect θ P.ε (P.S (P.act j ω))}) ≤
        ENNReal.ofReal P.δ ∧
    μ (E0 ∩ ⋂ j, P.reach j) = 0 ∧
    (∀ j, μ (E0 ∩ P.reach j) ≤ ENNReal.ofReal ((1 / 8) ^ j) * μ E0) ∧
    ∫⁻ ω in E0, P.attempts ω ∂μ ≤ ENNReal.ofReal (8 / 7) * μ E0 ∧
    ∫⁻ ω in E0, P.tau Ninit ω ∂μ ≤
      ENNReal.ofReal (Ninit + 16 / 7 * P.SB s + 1024 / 7 * P.SD s * Real.log (2 / P.δ) +
        2048 * Real.log 2 / 49 * P.SD s) * μ E0 := by
  have hE0F : ∀ j i m ℓ, MeasurableSet[ℱ j i m ℓ 0] E0 := fun j i m ℓ =>
    (hK.epoch j).cal_le i m ℓ 0 _ (hE0 j i m ℓ)
  exact ⟨safety hA hC, return_ae hA hC hE0F, reach_prob hA hC hE0F, attempts_expect hA hC hE0F,
    total_cost hA hC hK hE0 hN⟩

/-- **`thm:c11-total`, order form `eq:c11-order`**:
`E[τ | E0] ≤ N_init + C (∑_i s_i/ε² + K/ε)(1 + log(K/δ) + log(1/ε))`, `C = 12000 · 32768`, and
for `K ≥ 2` the printed form without the additive `1` (`C = 3 · 12000 · 32768`). -/
theorem c11_total_order (hA : P.Adm θ s) (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞) {E0 : Set Ω}
    (hE0 : ∀ j i m ℓ, MeasurableSet[𝒞 j i m ℓ 0] E0) {Ninit : ℝ} (hN : 0 ≤ Ninit) :
    ∫⁻ ω in E0, P.tau Ninit ω ∂μ ≤
        ENNReal.ofReal (Ninit + 12000 * 32768 * ((∑ i, s i / P.ε ^ 2 + K / P.ε) *
          (1 + Real.log (K / P.δ) + Real.log (1 / P.ε)))) * μ E0 ∧
    (2 ≤ K → ∫⁻ ω in E0, P.tau Ninit ω ∂μ ≤
        ENNReal.ofReal (Ninit + 3 * 12000 * 32768 * ((∑ i, s i / P.ε ^ 2 + K / P.ε) *
          (Real.log (K / P.δ) + Real.log (1 / P.ε)))) * μ E0) := by
  have h := total_cost hA hC hK hE0 hN
  refine ⟨h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl), fun hK2 =>
    h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)⟩
  · linarith [order_bound hA]
  · linarith [order_bound_two hA hK2]

end cost

end Pol

/-! ## A concrete probability space: independent Bernoulli observations -/

section bernoulli

variable {K : ℕ} [NeZero K] {α : Type*} [Countable α]

/-- The complete policy on the Bernoulli table of `CloseC12` with the canonical stage budgets
`Tstd`, for an arbitrary family of retained sets with fallback actions.  The planner proposes
nothing (its proposal is never valid), so every attempt uses the fallback portfolio. -/
def bernPol (S : α → Finset (Fin K)) (fb : Fin K → α) (ε δ : ℝ) :
    Pol (CloseC12.Slot K → ℝ) K α where
  S := S
  fb := fb
  Yev := CloseC12.evOf CloseC12.bernObs
  Ycal := CloseC12.calOf CloseC12.bernObs
  Tb := CloseC12.Tstd
  pact := fun _ _ => fb 0
  pU := fun _ _ => ∅
  pp := fun _ _ _ _ => 0
  ε := ε
  δ := δ

/-- The side conditions `Adm` are satisfiable: they hold for `bernPol` (so the hypothesis bundle
of `c11_total` is not vacuous). -/
theorem bernPol_adm (S : α → Finset (Fin K)) (fb : Fin K → α) (hfb : ∀ y, y ∈ S (fb y))
    {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) : (bernPol S fb ε δ).Adm θ (fun i => θ i * (1 - θ i)) where
  ε_pos := hε
  ε_le := hε1
  δ_pos := hδ
  δ_le := hδ1
  θ_mem := hθ
  s_mem := CloseC12.bern_var_range hθ
  fb_mem := hfb
  tok := fun η => CloseC12.tok_std η
  plan_act := fun j a => @MeasurableSet.const _ ((bernPol S fb ε δ).planSig j) (fb 0 = a)
  plan_U := fun j V =>
    @MeasurableSet.const _ ((bernPol S fb ε δ).planSig j) ((∅ : Finset (Fin K)) = V)
  plan_p := fun _ _ _ => measurable_const

/-- **`thm:c11-total` on the explicit Bernoulli product space, with no hypothesis on the
observations**: for independent Bernoulli(`θ_i`) observations (`s_i = θ_i(1-θ_i)`), any retained
sets with fallback actions and `0 < ε ≤ 1`, `0 < δ ≤ 1`, the complete policy is `δ`-safe, returns
almost surely, has `P(H > j) ≤ (1/8)^j`, `E H ≤ 8/7`, and satisfies `eq:c11-total-cost`. -/
theorem c11_total_bernoulli (S : α → Finset (Fin K)) (fb : Fin K → α)
    (hfb : ∀ y, y ∈ S (fb y)) {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Ninit : ℝ} (hN : 0 ≤ Ninit) :
    CloseC12.bernSpace θ (⋃ j, (bernPol S fb ε δ).reach j ∩
        {ω | (bernPol S fb ε δ).Acc j ω ∧
          Incorrect θ ε (S ((bernPol S fb ε δ).act j ω))}) ≤ ENNReal.ofReal δ ∧
    CloseC12.bernSpace θ (⋂ j, (bernPol S fb ε δ).reach j) = 0 ∧
    (∀ j, CloseC12.bernSpace θ ((bernPol S fb ε δ).reach j) ≤ ENNReal.ofReal ((1 / 8) ^ j)) ∧
    ∫⁻ ω, (bernPol S fb ε δ).attempts ω ∂(CloseC12.bernSpace θ) ≤ ENNReal.ofReal (8 / 7) ∧
    ∫⁻ ω, (bernPol S fb ε δ).tau Ninit ω ∂(CloseC12.bernSpace θ) ≤
      ENNReal.ofReal (Ninit + 16 / 7 * (bernPol S fb ε δ).SB (fun i => θ i * (1 - θ i)) +
        1024 / 7 * (bernPol S fb ε δ).SD (fun i => θ i * (1 - θ i)) * Real.log (2 / δ) +
        2048 * Real.log 2 / 49 * (bernPol S fb ε δ).SD (fun i => θ i * (1 - θ i))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Pol.c11_total (μ := CloseC12.bernSpace θ)
    (bernPol_adm S fb hfb hθ hε hε1 hδ hδ1) (CloseC12.bern_epochContract hθ)
    (CloseC12.bern_epochCostContract hθ) (E0 := Set.univ) (fun _ _ _ _ => MeasurableSet.univ) hN
  refine ⟨h1, ?_, fun j => ?_, ?_, ?_⟩
  · simpa using h2
  · simpa using h3 j
  · simpa using h4
  · simp only [Measure.restrict_univ, measure_univ, mul_one] at h5
    exact h5

end bernoulli

end

end JointRootCert.FinalC11
