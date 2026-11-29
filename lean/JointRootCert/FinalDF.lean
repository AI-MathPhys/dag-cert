/-
Audit round 3, final pass for the distribution-free validation results and the smooth
log-sum-exp margin, on top of `CloseDF`, `CloseMA` and `CloseC12`.

* `df_lcv_se_instance`, `df_lcv_se_instance_explicit` (`thm:df-lcv-se-safety`): a compiled
  instance of `CloseDF.df_lcv_se_safety_concrete` on independent Bernoulli observations
  (`CloseC12.bernSpace`), with a round-robin order, a data-dependent candidate, the
  empirical-Bernstein test at epoch `0` (`b_t = 1/2 > 0`) and the Hoeffding test afterwards,
  and survivors by the recursion; every hypothesis of the bundle is derived.
* `planner_instance`, `c9_completion_instance` (`thm:c9-completion`): the fallback-only
  planner on independent Bernoulli block tables is a `CloseDF.PlannerPolicy`, and the
  conclusions of `c9_completion_planner` are stated for it.
* `c9_completion_conditional` (`thm:c9-completion`): the bounds conditionally on the initial
  history `F_init` (integrated over any `F_init`-measurable event), with a random
  `F_init`-measurable initial cost (`contract_cond`: the observation contract is stable under
  conditioning on a history event).
* `logEncl`, `logEncl_spec`, `logEncl_unit` (`lem:df-log-enclosure`): an executable routine
  on rationals returning (lower, upper, executed operations), with the enclosure, the width
  and the bound `61 (1 + |log x|) + 16 ⌊log₂ ⌈1/w⌉⌋` on the executed operation count.
* `lse_tendsto_min`, `smooth_lse_large_kappa`, `smooth_lse_tendsto`,
  `smooth_lse_recovers_lma`, `smooth_coeff_tendsto` (`thm:adaptive-smooth-cd` (a)): the
  hard-min limit `κ ↓ 0` from `NewMA.lse_bracket`, and the remark that `κ → ∞` recovers
  `LMA-CD-Joint`.
-/
import JointRootCert.CloseDF
import JointRootCert.CloseMA
import JointRootCert.CloseC12

namespace JointRootCert.FinalDF

open Finset MeasureTheory ProbabilityTheory Filter JointRootCert.NewDF JointRootCert.CloseDF
open scoped ENNReal Topology

/-! ## Compiled instances on independent Bernoulli tables

The hypothesis bundles of `CloseDF.df_lcv_se_safety_concrete` (`thm:df-lcv-se-safety`) and of
`CloseDF.PlannerPolicy` (`thm:c9-completion`) are instantiated on the product space
`CloseC12.bernSpace θ` of independent Bernoulli observations, with `K` terminals, the `K`
singleton actions `S(a) = {a}`, and the round-robin sampling order.  Every hypothesis is
derived; the conclusions are stated for the instances. -/

section Instances

open JointRootCert.CloseC12 (Slot bernSpace bernObs sig sig_mono sig_le measurable_sig
  condExp_sig measurable_bernObs bernObs_range bernObs_mean iIndepFun_bernObs)

/-! ### Measurability helpers -/

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A property of `ω` indexed by a countably-valued `m`-measurable index is an
`m`-measurable event when each of its sections is. -/
lemma measurableSet_dep2 {κ : Type*} [Countable κ] {J : Ω → κ}
    (hJ : ∀ k, MeasurableSet[m] {ω | J ω = k}) {R : κ → Ω → Prop}
    (hR : ∀ k, MeasurableSet[m] {ω | R k ω}) : MeasurableSet[m] {ω | R (J ω) ω} := by
  have e : {ω | R (J ω) ω} = ⋃ k, ({ω | J ω = k} ∩ {ω | R k ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨J ω, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rw [hk]; exact h
  rw [e]
  exact MeasurableSet.iUnion fun k => (hJ k).inter (hR k)

lemma measurableSet_imp_const {q : Prop} {S : Set Ω} (hS : MeasurableSet[m] S) :
    MeasurableSet[m] {ω | q → ω ∈ S} := by
  by_cases hq : q
  · have e : {ω | q → ω ∈ S} = S := by
      ext ω; exact ⟨fun h => h hq, fun h _ => h⟩
    rw [e]; exact hS
  · have e : {ω | q → ω ∈ S} = Set.univ := by
      ext ω; exact ⟨fun _ => trivial, fun _ h => absurd h hq⟩
    rw [e]; exact MeasurableSet.univ

/-- The finite set cut out by a predicate, with the classical decidability instance. -/
noncomputable def cfilter {κ : Type*} [Fintype κ] (P : κ → Prop) : Finset κ :=
  @Finset.filter κ P (fun _ => Classical.propDecidable _) univ

lemma mem_cfilter {κ : Type*} [Fintype κ] {P : κ → Prop} {k : κ} : k ∈ cfilter P ↔ P k := by
  unfold cfilter
  simp

/-- Any function of the finite set of indices satisfying measurable predicates is
measurable. -/
lemma measurableSet_code {κ β : Type*} [Fintype κ] (P : κ → Ω → Prop)
    (hP : ∀ k, MeasurableSet[m] {ω | P k ω}) (g : Finset κ → β) (b : β) :
    MeasurableSet[m] {ω | g (cfilter fun k => P k ω) = b} := by
  classical
  have hs : ∀ s : Finset κ, MeasurableSet[m] {ω | (cfilter fun k => P k ω) = s} := by
    intro s
    have e : {ω | (cfilter fun k => P k ω) = s} = ⋂ k, {ω | k ∈ s → ω ∈ {ω | P k ω}}
        ∩ {ω | k ∉ s → ω ∈ {ω | P k ω}ᶜ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Finset.ext_iff,
        mem_cfilter, Set.mem_compl_iff]
      constructor
      · intro h k
        exact ⟨fun hk => (h k).mpr hk, fun hk hP => hk ((h k).mp hP)⟩
      · intro h k
        exact ⟨fun hP => by_contra fun hk => (h k).2 hk hP, fun hk => (h k).1 hk⟩
    rw [e]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_imp_const (hP k)).inter (measurableSet_imp_const (hP k).compl)
  exact measurableSet_dep (J := fun ω => cfilter fun k => P k ω) hs (fun s => g s = b)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma meas_ybar (I : ℕ → ι) (N : ℕ) {Y : ℕ → Ω → ℝ} (hY : ∀ t, Measurable[m] (Y t)) (i : ι) :
    Measurable[m] fun ω => ybar I N (fun t => Y t ω) i := by
  unfold ybar
  exact (Finset.measurable_sum _ fun t _ => hY t).div_const _

lemma meas_muhat (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) {Y : ℕ → Ω → ℝ}
    (hY : ∀ t, Measurable[m] (Y t)) : Measurable[m] fun ω => muhat g I N (fun t => Y t ω) := by
  unfold muhat
  exact Finset.measurable_sum _ fun i _ => (meas_ybar I N hY i).const_mul _

omit [Fintype ι] [DecidableEq ι] in
lemma add_inf'_le_iff {κ : Type*} [Fintype κ] [Nonempty κ] (a ε : ℝ) (F : κ → ℝ) :
    a + univ.inf' univ_nonempty F ≤ ε ↔ ∃ k, a + F k ≤ ε := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := (Finset.inf'_le_iff univ_nonempty).mp
      (show univ.inf' univ_nonempty F ≤ ε - a by linarith)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have := Finset.inf'_le F (mem_univ k)
    linarith

/-- The rejection event of each of the three tests of `thm:df-lcv-bounds`, with frozen
parameters, is measurable with respect to any σ-algebra making the block observations
measurable. -/
lemma meas_testRej {κE κK : Type*} [Fintype κE] [Nonempty κE] [Fintype κK] (kind : TestKind)
    (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) {Y : ℕ → Ω → ℝ} (hY : ∀ t, Measurable[m] (Y t))
    (α ε : ℝ) (mh : ℕ → ℝ) (πE ηE : κE → ℝ) (πK ηK ΨK : κK → ℝ) :
    MeasurableSet[m] {ω | testRej kind g I N (fun t => Y t ω) α ε mh πE ηE πK ηK ΨK} := by
  cases kind
  · exact measurableSet_le ((meas_muhat g I N hY).add_const _) measurable_const
  · have e : {ω | testRej TestKind.empBernstein g I N (fun t => Y t ω) α ε mh πE ηE πK ηK ΨK}
        = ⋃ k, {ω | muhat g I N (fun t => Y t ω) + (Real.log (1 / (πE k * α))
            + ebVarSum (wgt g I N) mh (fun t => Y t ω) N (ηE k)) / ηE k ≤ ε} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact add_inf'_le_iff _ _ _
    have hV : ∀ k, Measurable[m] fun ω =>
        ebVarSum (wgt g I N) mh (fun t => Y t ω) N (ηE k) := fun k => by
      unfold ebVarSum
      exact Finset.measurable_sum _ fun t _ =>
        measurable_const.mul (((hY t).sub_const _).pow_const 2)
    rw [e]
    exact MeasurableSet.iUnion fun k => measurableSet_le ((meas_muhat g I N hY).add
      ((measurable_const.add (hV k)).div_const _)) measurable_const
  · exact measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (Real.measurable_exp.comp
        (((meas_muhat g I N hY).const_mul _).sub_const _)))

omit [Fintype ι] in
lemma isMix_single (a : ι) : IsMix ({a} : Finset ι) (fun i => if i = a then (1 : ℝ) else 0) where
  nonneg := fun i => by split_ifs <;> norm_num
  supp := fun i hi => ite_eq_right (by simpa using hi)
  sum := by simp

omit [Fintype ι] in
lemma contrast_single_abs (a z i : ι) :
    |NewDF.contrast (fun i => if i = a then (1 : ℝ) else 0) z i| ≤ 1 := by
  simp only [NewDF.contrast]
  split_ifs <;> norm_num

omit [Fintype ι] in
lemma wgt_abs_le {g : ι → ℝ} (hg : ∀ i, |g i| ≤ 1) (I : ℕ → ι) (N t : ℕ) :
    |wgt g I N t| ≤ 1 := by
  unfold wgt
  rw [abs_div, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos (cnt I N (I t)) with h0 | hpos
  · rw [h0]; simp
  · have h1 : (1 : ℝ) ≤ (cnt I N (I t) : ℝ) := by exact_mod_cast hpos
    rw [div_le_one (by linarith)]
    exact (hg _).trans h1

lemma ebEnv_half (w : ℝ) : ebEnv w (1 / 2) = 1 / 2 := by
  unfold ebEnv
  split_ifs <;> norm_num

end Helpers

/-! ### The observation table: round-robin blocks and their filtrations -/

variable {K : ℕ} [NeZero K]

/-- Round-robin sampling order: observation `t` of a block is of terminal `t mod K`. -/
def rr (t : ℕ) : Fin K := ⟨t % K, Nat.mod_lt _ (NeZero.pos K)⟩

lemma cnt_rr_pos {N : ℕ} (hN : K ≤ N) (i : Fin K) : 0 < cnt (rr (K := K)) N i := by
  unfold cnt
  refine card_pos.mpr ⟨i.val, mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le i.isLt hN), ?_⟩⟩
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- A round-robin block of length `K c` contains exactly `c` observations of each terminal. -/
lemma cnt_rr_mul (c : ℕ) (i : Fin K) : cnt (rr (K := K)) (K * c) i = c := by
  unfold cnt
  have e : (range (K * c)).filter (fun t => rr (K := K) t = i)
      = (range (K * c)).filter (fun t => t ≡ i.val [MOD K]) := by
    refine filter_congr fun t _ => ?_
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt i.isLt]
    exact Fin.ext_iff
  rw [e, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (NeZero.pos K)]
  simp [Nat.mul_div_cancel_left _ (NeZero.pos K)]

/-- Slot of the `t`-th validation observation of epoch `j`. -/
def vSlot (j t : ℕ) : Slot K := (true, j, rr t, 0, 0, t)

/-- Slot of the `t`-th pilot observation of epoch `j`. -/
def pSlot (j t : ℕ) : Slot K := (false, j, rr t, 0, 0, t)

/-- Slots of the epochs before `j`. -/
def histSet (j : ℕ) : Set (Slot K) := {σ | σ.2.1 < j}

/-- Past of the `t`-th pilot observation of epoch `j`: earlier epochs and the first `t`
pilot observations. -/
def pPast (j t : ℕ) : Set (Slot K) := {σ | σ.2.1 < j ∨ ∃ t', t' < t ∧ σ = pSlot j t'}

/-- Past of the `t`-th validation observation of epoch `j`: earlier epochs, the pilot block
of epoch `j`, and the first `t` validation observations. -/
def vPast (j t : ℕ) : Set (Slot K) :=
  {σ | σ.2.1 < j ∨ (σ.2.1 = j ∧ σ.1 = false) ∨ ∃ t', t' < t ∧ σ = vSlot j t'}

/-- Filtration of the pilot block of epoch `j`. -/
def pFil (j : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Slot K → ℝ)) where
  seq t := sig bernObs (pPast j t)
  mono' := fun _ _ hab => sig_mono bernObs fun _ hσ =>
    hσ.imp id fun ⟨t', ht', h⟩ => ⟨t', lt_of_lt_of_le ht' hab, h⟩
  le' := fun _ => sig_le bernObs measurable_bernObs _

/-- Filtration of the validation block of epoch `j`. -/
def vFil (j : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Slot K → ℝ)) where
  seq t := sig bernObs (vPast j t)
  mono' := fun _ _ hab => sig_mono bernObs fun _ hσ =>
    hσ.imp id fun h => h.imp id fun ⟨t', ht', h⟩ => ⟨t', lt_of_lt_of_le ht' hab, h⟩
  le' := fun _ => sig_le bernObs measurable_bernObs _

/-- Validation observations. -/
def Yv (j t : ℕ) : (Slot K → ℝ) → ℝ := bernObs (vSlot j t)

/-- Pilot observations. -/
def Yp (j t : ℕ) : (Slot K → ℝ) → ℝ := bernObs (pSlot j t)

/-- The history before epoch `j`. -/
abbrev hist (K : ℕ) (j : ℕ) : MeasurableSpace (Slot K → ℝ) := sig bernObs (histSet (K := K) j)

omit [NeZero K] in
lemma hist_mono (j : ℕ) : hist K j ≤ hist K (j + 1) :=
  sig_mono bernObs fun _ hσ => Nat.lt_succ_of_lt hσ

lemma hist_le_p (j : ℕ) : hist K j ≤ pFil (K := K) j 0 :=
  sig_mono bernObs fun _ hσ => Or.inl hσ

lemma hist_le_v (j : ℕ) : hist K j ≤ vFil (K := K) j 0 :=
  sig_mono bernObs fun _ hσ => Or.inl hσ

lemma v_le_hist (j t : ℕ) : vFil (K := K) j t ≤ hist K (j + 1) := by
  refine sig_mono bernObs ?_
  rintro σ (h | ⟨h, -⟩ | ⟨t', -, rfl⟩)
  · show σ.2.1 < j + 1
    omega
  · show σ.2.1 < j + 1
    omega
  · exact Nat.lt_succ_self j

lemma Yv_meas_hist (j t : ℕ) : Measurable[hist K (j + 1)] (Yv (K := K) j t) :=
  measurable_sig bernObs (S := histSet (j + 1)) (Nat.lt_succ_self j)

lemma Yp_meas_vfil (j t : ℕ) : Measurable[vFil (K := K) j 0] (Yp (K := K) j t) :=
  measurable_sig bernObs (S := vPast j 0) (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- **The validation block of epoch `j` satisfies the observation contract `eq:c9-model`** on
the Bernoulli table, for the round-robin order and any deterministic block length. -/
theorem vContract {θ : Fin K → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) (j n : ℕ) :
    Contract (bernSpace θ) (vFil j) (Yv j) θ (fun _ t => rr t) (fun _ => n) where
  meas := fun t => measurable_sig bernObs (S := vPast j (t + 1))
    (Or.inr (Or.inr ⟨t, Nat.lt_succ_self t, rfl⟩))
  mem := fun t ω => bernObs_range _ ω
  mean := fun t => by
    have h1 := condExp_sig (iIndepFun_bernObs θ) measurable_bernObs (σ0 := vSlot j t)
      (S := vPast j t) (by
        rintro (h | ⟨-, h⟩ | ⟨t', ht', h⟩)
        · exact lt_irrefl j h
        · exact Bool.noConfusion h
        · simp only [vSlot, Prod.mk.injEq] at h
          omega) measurable_id
    simp only [id] at h1
    have hm : ∫ ω, bernObs (vSlot j t) ω ∂(bernSpace θ) = θ (rr t) :=
      bernObs_mean hθ true j (rr t) 0 0 t
    rw [hm] at h1
    exact h1
  order := fun _ _ => MeasurableSet.const _
  len := fun _ => MeasurableSet.const _

/-- **The pilot block of epoch `j` satisfies the observation contract.** -/
theorem pContract {θ : Fin K → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) (j n : ℕ) :
    Contract (bernSpace θ) (pFil j) (Yp j) θ (fun _ t => rr t) (fun _ => n) where
  meas := fun t => measurable_sig bernObs (S := pPast j (t + 1))
    (Or.inr ⟨t, Nat.lt_succ_self t, rfl⟩)
  mem := fun t ω => bernObs_range _ ω
  mean := fun t => by
    have h1 := condExp_sig (iIndepFun_bernObs θ) measurable_bernObs (σ0 := pSlot j t)
      (S := pPast j t) (by
        rintro (h | ⟨t', ht', h⟩)
        · exact lt_irrefl j h
        · simp only [pSlot, Prod.mk.injEq] at h
          omega) measurable_id
    simp only [id] at h1
    have hm : ∫ ω, bernObs (pSlot j t) ω ∂(bernSpace θ) = θ (rr t) :=
      bernObs_mean hθ false j (rr t) 0 0 t
    rw [hm] at h1
    exact h1
  order := fun _ _ => MeasurableSet.const _
  len := fun _ => MeasurableSet.const _

/-! ### Instance of `thm:df-lcv-se-safety` -/

section SEInstance

variable (a0 : Fin K) (pick : ℕ → Fin K → (ℕ → ℝ) → Fin K)

/-- The candidate of epoch `j`: `a_0` first, then any measurable function `pick j` of the
previous candidate and of the previous validation block. -/
def seAct : ℕ → (Slot K → ℝ) → Fin K
  | 0, _ => a0
  | j + 1, ω => pick j (seAct j ω) (fun t => Yv j t ω)

/-- The mixtures: the point mass on the single retained terminal of the candidate. -/
def seP (j : ℕ) (ω : Slot K → ℝ) : Fin K → Fin K → ℝ :=
  fun _ i => if i = seAct a0 pick j ω then 1 else 0

/-- The selected test: empirical Bernstein at epoch `0`, Hoeffding afterwards. -/
def seKind (j : ℕ) : TestKind := if j = 0 then TestKind.empBernstein else TestKind.hoeffding

lemma seKind_ne_kl (j : ℕ) : seKind j ≠ TestKind.linearKL := by
  unfold seKind
  split_ifs <;> (intro h; cases h)

/-- The spending sequence `α_j = δ/((j+1)(j+2))`. -/
noncomputable def seAlpha (δ : ℝ) (j : ℕ) : ℝ := δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))

variable (Nn : ℕ → ℕ) (δ ε : ℝ)

/-- The rejection event of outsider `z` at epoch `j` in the instance: round-robin block of
length `Nn j`, level `α_j`, test `seKind j`; the empirical-Bernstein test uses the constant
predictable estimator `\hat μ = 1/2` (so `b_t = 1/2 > 0`) and the single tilt `η = 1` with
weight `π = 1`; the linear-KL test is never selected. -/
abbrev seRejI (j : ℕ) (z : Fin K) (ω : Slot K → ℝ) : Prop :=
  seRej (fun j _ _ => seKind j) (seP a0 pick) (fun _ _ t => rr t) (fun j _ => Nn j)
    (Yv (K := K)) (seAlpha δ) ε (fun _ _ _ _ => 1 / 2) (fun _ _ (_ : Unit) _ => 1)
    (fun _ _ (_ : Unit) _ => 1) (fun _ _ (_ : Unit) _ => 0) (fun _ _ (_ : Unit) _ => 0)
    (fun _ _ (_ : Unit) _ => 0) j z ω

open Classical in
/-- The survivors, by the recursion of the theorem: all outsiders at epoch `0`; if the
candidate is retained, the survivors not rejected by the block; if it is switched, all
outsiders of the new candidate. -/
noncomputable def seSurv : ℕ → (Slot K → ℝ) → Finset (Fin K)
  | 0, ω => ({seAct a0 pick 0 ω} : Finset (Fin K))ᶜ
  | j + 1, ω =>
    if seAct a0 pick (j + 1) ω = seAct a0 pick j ω then
      (seSurv j ω).filter (fun z => ¬ seRejI a0 pick Nn δ ε j z ω)
    else ({seAct a0 pick (j + 1) ω} : Finset (Fin K))ᶜ

open Classical in
lemma seSurv_step (j : ℕ) (ω : Slot K → ℝ) :
    seSurv a0 pick Nn δ ε (j + 1) ω =
      @ite _ (seAct a0 pick (j + 1) ω = seAct a0 pick j ω) (Classical.propDecidable _)
        ((seSurv a0 pick Nn δ ε j ω).filter (fun z => ¬ seRejI a0 pick Nn δ ε j z ω))
        (({seAct a0 pick (j + 1) ω} : Finset (Fin K))ᶜ) := by
  by_cases hs : seAct a0 pick (j + 1) ω = seAct a0 pick j ω
  · rw [seSurv, ite_eq_left hs, ite_eq_left hs]
  · rw [seSurv, ite_eq_right hs, ite_eq_right hs]

variable {a0 pick}

lemma seRejI_meas (j : ℕ) (z : Fin K)
    (hact : ∀ a, MeasurableSet[hist K (j + 1)] {ω | seAct a0 pick j ω = a}) :
    MeasurableSet[hist K (j + 1)] {ω | seRejI a0 pick Nn δ ε j z ω} := by
  have h := measurableSet_dep2 (J := seAct a0 pick j) hact
    (R := fun a ω => testRej (seKind j)
      (NewDF.contrast (fun i => if i = a then (1 : ℝ) else 0) z)
      (rr (K := K)) (Nn j) (fun t => Yv j t ω) (seAlpha δ j) ε (fun _ => 1 / 2)
      (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ : Unit => 0) (fun _ : Unit => 0)
      (fun _ : Unit => 0))
    (fun a => meas_testRej (seKind j)
      (NewDF.contrast (fun i => if i = a then (1 : ℝ) else 0) z) (rr (K := K)) (Nn j)
      (fun t => Yv_meas_hist j t) (seAlpha δ j) ε (fun _ => 1 / 2)
      (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ : Unit => 0) (fun _ : Unit => 0)
      (fun _ : Unit => 0))
  exact h

/-- The candidate and the survivors of epoch `j` are functions of the history before the
epoch. -/
lemma se_meas (hpick : ∀ j a, Measurable (pick j a)) (j : ℕ) :
    (∀ a, MeasurableSet[hist K j] {ω | seAct a0 pick j ω = a}) ∧
    (∀ z, MeasurableSet[hist K j] {ω | z ∈ seSurv a0 pick Nn δ ε j ω}) := by
  induction j with
  | zero =>
    refine ⟨fun a => ?_, fun z => ?_⟩
    · show MeasurableSet[hist K 0] {_ω : Slot K → ℝ | a0 = a}
      exact MeasurableSet.const _
    have e : {ω | z ∈ seSurv a0 pick Nn δ ε 0 ω}
        = {_ω : Slot K → ℝ | z ∈ ({a0} : Finset (Fin K))ᶜ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, seSurv, seAct]
    rw [e]
    exact MeasurableSet.const _
  | succ j ih =>
    have hYvec : Measurable[hist K (j + 1)] (fun ω : Slot K → ℝ => fun t => Yv (K := K) j t ω) :=
      (@measurable_pi_iff (Slot K → ℝ) ℕ (fun _ => ℝ) (hist K (j + 1)) _
        (fun ω t => Yv (K := K) j t ω)).mpr fun t => Yv_meas_hist j t
    have hprev : ∀ a, MeasurableSet[hist K (j + 1)] {ω | seAct a0 pick j ω = a} :=
      fun a => hist_mono j _ (ih.1 a)
    have hact : ∀ a', MeasurableSet[hist K (j + 1)] {ω | seAct a0 pick (j + 1) ω = a'} :=
      fun a' => measurableSet_dep2 (J := seAct a0 pick j) hprev
        (R := fun a ω => pick j a (fun t => Yv j t ω) = a')
        (fun a => hYvec (hpick j a (measurableSet_singleton a')))
    refine ⟨hact, fun z => ?_⟩
    have hsame : MeasurableSet[hist K (j + 1)]
        {ω | seAct a0 pick (j + 1) ω = seAct a0 pick j ω} :=
      measurableSet_dep2 (J := seAct a0 pick j) hprev
        (R := fun a ω => seAct a0 pick (j + 1) ω = a) hact
    have e : {ω | z ∈ seSurv a0 pick Nn δ ε (j + 1) ω}
        = ({ω | seAct a0 pick (j + 1) ω = seAct a0 pick j ω} ∩
            ({ω | z ∈ seSurv a0 pick Nn δ ε j ω} ∩ {ω | seRejI a0 pick Nn δ ε j z ω}ᶜ)) ∪
          ({ω | seAct a0 pick (j + 1) ω = seAct a0 pick j ω}ᶜ ∩
            {ω | seAct a0 pick (j + 1) ω = z}ᶜ) := by
      classical
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hs : seAct a0 pick (j + 1) ω = seAct a0 pick j ω
      · have hd : seSurv a0 pick Nn δ ε (j + 1) ω
            = (seSurv a0 pick Nn δ ε j ω).filter (fun z => ¬ seRejI a0 pick Nn δ ε j z ω) := by
          rw [seSurv, ite_eq_left hs]
        rw [hd, mem_filter]
        constructor
        · intro h; exact Or.inl ⟨hs, h⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd hs h
      · have hd : seSurv a0 pick Nn δ ε (j + 1) ω
            = ({seAct a0 pick (j + 1) ω} : Finset (Fin K))ᶜ := by
          rw [seSurv, ite_eq_right hs]
        rw [hd, mem_compl, mem_singleton]
        constructor
        · intro h; exact Or.inr ⟨hs, fun h' => h h'.symm⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact absurd h hs
          · exact fun h' => h h'.symm
    rw [e]
    exact (hsame.inter ((hist_mono j _ (ih.2 z)).inter
      (seRejI_meas Nn δ ε j z hprev).compl)).union (hsame.compl.inter (hact z).compl)

open Classical in
/-- **Instance of `thm:df-lcv-se-safety` (`CloseDF.df_lcv_se_safety_concrete`) with every
hypothesis discharged.**  Independent Bernoulli(`θ_i`) observations (`CloseC12.bernSpace θ`),
`K` terminals and the `K` singleton actions `S(a) = {a}`; epoch `j` runs a round-robin block
of deterministic length `Nn j ≥ K`; the candidate starts at `a0` and is updated by an
arbitrary measurable rule `pick j` of the previous candidate and block (so it genuinely
depends on the data and can switch); mixtures are the point masses on the candidate's
terminal; the empirical-Bernstein test is selected at epoch `0` (estimator `1/2`, hence
`b_t = 1/2 > 0`, tilt `η = 1`) and the Hoeffding test afterwards, at levels
`α_j = δ/((j+1)(j+2))`; the survivors follow the recursion (`seSurv`).  Then the probability
of ever certifying an `ε`-incorrect action is at most `δ`.

Derived here rather than assumed: the observation contract of every block (`vContract`,
from independence), measurability of candidates, survivors, mixtures and test selection with
respect to the history, positive counts, `b_t > 0` and `η |w_t| b_t < 1`, the recursion, and
`∑ α_j ≤ δ`. -/
theorem df_lcv_se_instance {θ : Fin K → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) (a0 : Fin K) (pick : ℕ → Fin K → (ℕ → ℝ) → Fin K)
    (hpick : ∀ j a, Measurable (pick j a)) (Nn : ℕ → ℕ) (hNn : ∀ j, K ≤ Nn j) :
    bernSpace θ (⋃ J, {ω | Incorrect θ ε ({seAct a0 pick J ω} : Finset (Fin K)) ∧
        (seSurv a0 pick Nn δ ε J ω).filter
          (fun z => ¬ seRejI a0 pick Nn δ ε J z ω) = ∅})
      ≤ ENNReal.ofReal δ := by
  have hM := se_meas (a0 := a0) (pick := pick) Nn δ ε hpick
  have hactv : ∀ j a, MeasurableSet[vFil (K := K) j 0] {ω | seAct a0 pick j ω = a} :=
    fun j a => hist_le_v j _ ((hM j).1 a)
  exact df_lcv_se_safety_concrete (μ := bernSpace θ)
    (fun a : Fin K => ({a} : Finset (Fin K))) hθ hε (fun j => vFil j) (Yv (K := K))
    (fun _ _ t => rr t) (fun j _ => Nn j) (fun j => vContract hθ j (Nn j))
    (seAct a0 pick) hactv (seSurv a0 pick Nn δ ε)
    (fun j z => hist_le_v j _ ((hM j).2 z))
    (seP a0 pick)
    (fun j z y => Measurable.ite (measurableSet_dep (hactv j) (fun a => y = a))
      measurable_const measurable_const)
    (fun j ω z _ => isMix_single _)
    (fun j ω z _ i _ => cnt_rr_pos (hNn j) i)
    (fun j _ _ => seKind j) (fun j z k => MeasurableSet.const _)
    (seAlpha δ) (fun j => by unfold seAlpha; positivity)
    (fun _ _ _ _ => 1 / 2) (fun _ _ _ => measurable_const)
    (fun _ _ _ _ => ⟨by norm_num, by norm_num⟩)
    (κE := Unit) (fun _ _ _ _ => 1) (fun _ _ _ _ => 1)
    (fun _ _ _ => measurable_const) (fun _ _ _ => measurable_const)
    (fun _ _ _ _ => one_pos) (fun _ _ _ => by simp) (fun _ _ _ _ => one_pos)
    (fun j ω z _ _ t _ _ => by rw [ebEnv_half]; norm_num)
    (fun j ω z _ _ k t _ _ => by
      rw [ebEnv_half]
      have := wgt_abs_le (g := NewDF.contrast (seP a0 pick j ω z) z)
        (fun i => contrast_single_abs _ z i) (fun t => rr (K := K) t) (Nn j) t
      linarith)
    (κK := Unit) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ _ _ => measurable_const) (fun _ _ _ => measurable_const)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ => by simp)
    (fun j ω z _ hk => absurd hk (seKind_ne_kl j))
    (fun ω => rfl) (fun j ω => seSurv_step a0 pick Nn δ ε j ω) (tsum_spending hδ.le).le

/-- A concrete data-dependent update rule: switch to the next terminal (cyclically) when its
first observation in the block exceeds the candidate's. -/
noncomputable def pickNext (_j : ℕ) (a : Fin K) (y : ℕ → ℝ) : Fin K :=
  if y a.val < y (rr (K := K) (a.val + 1)).val then rr (a.val + 1) else a

omit a0 pick Nn δ ε in
lemma pickNext_meas (j : ℕ) (a : Fin K) : Measurable (pickNext (K := K) j a) :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
    measurable_const measurable_const

open Classical in
/-- **A fully explicit instance of `thm:df-lcv-se-safety`:** blocks of length `K 2^j`, the
update rule `pickNext`, initial candidate `a0`. -/
theorem df_lcv_se_instance_explicit {θ : Fin K → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) (a0 : Fin K) :
    bernSpace θ (⋃ J, {ω | Incorrect θ ε ({seAct a0 pickNext J ω} : Finset (Fin K)) ∧
        (seSurv a0 pickNext (fun j => K * 2 ^ j) δ ε J ω).filter
          (fun z => ¬ seRejI a0 pickNext (fun j => K * 2 ^ j) δ ε J z ω) = ∅})
      ≤ ENNReal.ofReal δ :=
  df_lcv_se_instance hθ hε hδ a0 pickNext pickNext_meas _
    (fun j => Nat.le_mul_of_pos_right K (by positivity))

end SEInstance

/-! ### Instance of `thm:c9-completion`: the fallback-only planner -/

section PlannerInstance

/-- A fixed selection from a finite set of terminals. -/
noncomputable def amaxCode (s : Finset (Fin K)) : Fin K :=
  if h : s.Nonempty then s.min' h else ⟨0, NeZero.pos K⟩

/-- A global maximiser of a vector (smallest index). -/
noncomputable def amax (v : Fin K → ℝ) : Fin K := amaxCode (cfilter fun i => ∀ k, v k ≤ v i)

lemma amax_spec (v : Fin K → ℝ) (k : Fin K) : v k ≤ v (amax v) := by
  have : Nonempty (Fin K) := ⟨⟨0, NeZero.pos K⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ v univ_nonempty
  have hne : (cfilter fun i => ∀ k, v k ≤ v i).Nonempty :=
    ⟨i, mem_cfilter.mpr fun k => hi k (mem_univ k)⟩
  have hm := Finset.min'_mem _ hne
  unfold amax amaxCode
  rw [dite_eq_left hne]
  exact mem_cfilter.mp hm k

variable (K) in
/-- Per-terminal count of epoch `j`: `⌈2^j / K⌉`. -/
noncomputable def cJ (j : ℕ) : ℕ := ⌈(2 : ℝ) ^ j / (Fintype.card (Fin K) : ℝ)⌉₊

/-- Pilot means of epoch `j`. -/
noncomputable def plC (j : ℕ) (ω : Slot K → ℝ) (i : Fin K) : ℝ :=
  ybar (rr (K := K)) (K * cJ K j) (fun t => Yp j t ω) i

/-- The candidate: the action retaining a global maximiser of the pilot means. -/
noncomputable def plAct (j : ℕ) (ω : Slot K → ℝ) : Fin K := amax (plC j ω)

/-- The fallback mixtures `p_z = e_{y_*}`. -/
noncomputable def plP (j : ℕ) (ω : Slot K → ℝ) : Fin K → Fin K → ℝ :=
  fun _ i => if i = plAct j ω then 1 else 0

/-- The uniform allocation. -/
noncomputable def plW (_j : ℕ) (_ω : Slot K → ℝ) : Fin K → ℝ :=
  fun _ => 1 / (Fintype.card (Fin K) : ℝ)

/-- The menu: the fallback only. -/
noncomputable def plMenu (j : ℕ) (ω : Slot K → ℝ) :
    Set (Fin K × (Fin K → Fin K → ℝ) × (Fin K → ℝ)) :=
  {(plAct j ω, plP j ω, plW j ω)}

/-- The threshold `T_j = log ((j+1)(j+2)/δ)`. -/
noncomputable def plT (δ : ℝ) (j : ℕ) : ℝ := Real.log ((((j : ℝ) + 1) * ((j : ℝ) + 2)) / δ)

/-- Epoch `j` is reached iff all earlier validation tests failed. -/
def plReach (ε δ : ℝ) : ℕ → Set (Slot K → ℝ)
  | 0 => Set.univ
  | j + 1 => plReach ε δ j ∩
      {ω | ¬ Accept (fun a : Fin K => ({a} : Finset (Fin K))) ε (plT δ j) (plAct j ω)
        (plP j ω) (rr (K := K)) (K * cJ K j) (fun t => Yv j t ω)}

lemma plC_meas (j : ℕ) (i : Fin K) :
    Measurable[vFil (K := K) j 0] fun ω => plC j ω i :=
  meas_ybar _ _ (fun t => Yp_meas_vfil j t) i

lemma plAct_meas (j : ℕ) (a : Fin K) :
    MeasurableSet[vFil (K := K) j 0] {ω | plAct j ω = a} := by
  refine measurableSet_code (fun i ω => ∀ k, plC j ω k ≤ plC j ω i) (fun i => ?_) amaxCode a
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le (plC_meas j k) (plC_meas j i)

lemma plReach_meas (ε δ : ℝ) (j : ℕ) : MeasurableSet[hist K j] (plReach (K := K) ε δ j) := by
  induction j with
  | zero => exact MeasurableSet.univ
  | succ j ih =>
    have hA : MeasurableSet[hist K (j + 1)]
        {ω | Accept (fun a : Fin K => ({a} : Finset (Fin K))) ε (plT δ j) (plAct j ω)
          (plP j ω) (rr (K := K)) (K * cJ K j) (fun t => Yv j t ω)} := by
      refine measurableSet_dep2 (J := plAct j) (fun a => v_le_hist (K := K) j 0 _ (plAct_meas j a))
        (R := fun a ω => Accept (fun a : Fin K => ({a} : Finset (Fin K))) ε (plT δ j) a
          (fun _ i => if i = a then (1 : ℝ) else 0) (rr (K := K)) (K * cJ K j)
          (fun t => Yv j t ω)) (fun a => ?_)
      unfold Accept
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun z => ?_
      have hS := measurableSet_le ((meas_muhat
        (NewDF.contrast (fun i => if i = a then (1 : ℝ) else 0) z) (rr (K := K)) (K * cJ K j)
        (fun t => Yv_meas_hist (K := K) j t)).add_const (Real.sqrt (vproxy
          (NewDF.contrast (fun i => if i = a then (1 : ℝ) else 0) z) (cnt (rr (K := K)) (K * cJ K j))
            * plT δ j / 2))) (measurable_const (a := ε))
      exact measurableSet_imp_const hS
    have hAc := hA.compl
    exact (hist_mono j _ ih).inter hAc

/-- **The fallback-only planner on the Bernoulli table is the specified policy of
`thm:c9-completion`** (`CloseDF.PlannerPolicy`, every field derived).  Epoch `j`: a
round-robin pilot block with `⌈2^j/K⌉` observations per terminal; the candidate retains a
global maximiser `y_*` of the pilot means, with `p_z = e_{y_*}`; the menu is the fallback
alone, with the uniform allocation; the validation block is round-robin with the ceiling
counts `⌈2^j · (1/K)⌉`; `T_j = log ((j+1)(j+2)/δ)`; epoch `j+1` is reached iff the test of
epoch `j` fails. -/
theorem planner_instance {θ : Fin K → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) (δ : ℝ) :
    PlannerPolicy (bernSpace θ) (fun a : Fin K => ({a} : Finset (Fin K))) θ ε δ
      (fun j => pFil j) (Yp (K := K)) (fun _ _ => rr) (fun j _ => K * cJ K j)
      (fun j => vFil j) (Yv (K := K)) (fun _ _ => rr) (fun j _ => K * cJ K j)
      plAct plP plW plMenu (plReach ε δ) (plT δ) := by
  have : Nonempty (Fin K) := ⟨⟨0, NeZero.pos K⟩⟩
  have hcard : (0 : ℝ) < (Fintype.card (Fin K) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact
  { pilot := fun j => pContract hθ j _
    pilot_counts := fun j ω i => cnt_rr_mul (cJ K j) i
    valid := fun j => vContract hθ j _
    pilot_meas := fun j i => plC_meas j i
    act_meas := plAct_meas
    p_meas := fun j z y => Measurable.ite (measurableSet_dep (plAct_meas j) (fun a => y = a))
      measurable_const measurable_const
    mix := fun j ω z _ => isMix_single _
    gate := fun j ω z _ => by
      have h1 : ∑ i, NewDF.contrast (plP j ω z) z i * plC j ω i
          = plC j ω z - ∑ y ∈ ({plAct j ω} : Finset (Fin K)),
              (if y = plAct j ω then (1 : ℝ) else 0) * plC j ω y :=
        NewDF.contrast_dot (isMix_single (plAct j ω)) z (plC j ω)
      simp only [sum_singleton, ite_true, one_mul] at h1
      have h2 : plC j ω z ≤ plC j ω (plAct j ω) := amax_spec _ z
      show ε / 2 ≤ ε - ∑ i, NewDF.contrast (plP j ω z) z i * plC j ω i
      rw [h1]
      linarith
    w_nonneg := fun j ω i => (one_div_pos.mpr hcard).le
    w_sum := fun j ω => by
      show ∑ _i : Fin K, 1 / (Fintype.card (Fin K) : ℝ) ≤ 1
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hcard.ne']
    w_pos := fun j ω z _ i _ => one_div_pos.mpr hcard
    valid_counts := fun j ω i => by
      show cnt (rr (K := K)) (K * cJ K j) i
        = ⌈(2 : ℝ) ^ j * (1 / (Fintype.card (Fin K) : ℝ))⌉₊
      rw [cnt_rr_mul, mul_one_div]
      rfl
    fallback := fun j ω => ⟨plAct j ω, plAct j ω, mem_singleton_self _,
      fun i => amax_spec _ i, rfl⟩
    minimal := fun j ω q hq => by
      have hq' : q = (plAct j ω, plP j ω, plW j ω) := hq
      subst hq'
      exact le_rfl
    reach_pilot := fun j => hist_le_p j _ (plReach_meas ε δ j)
    reach_valid := fun j => hist_le_v j _ (plReach_meas ε δ j)
    T_lower := fun j => le_rfl
    T_upper := fun j => by unfold plT; linarith
    fail := fun j => subset_rfl }

omit [NeZero K] in
/-- `j_0` of `eq:c9-j0` exists for the instance. -/
lemma planner_instance_j0 (ε δ : ℝ) :
    ∃ j0 : ℕ, 1 ≤ j0 ∧ 32 * (Fintype.card (Fin K) : ℝ) / ε ^ 2 *
        max (Real.log (2 / δ) + 1 + 2 * j0 * Real.log 2)
          (2 * Real.log (3 * (Fintype.card (Fin K) : ℝ))) ≤ 2 ^ j0 :=
  c9_j0_exists _ _ _

/-- **Instance of `thm:c9-completion` (`CloseDF.c9_completion_planner`): the fallback-only
planner on independent Bernoulli block tables.**  With no hypothesis other than
`θ ∈ [0,1]^K`, `ε > 0`, `δ ∈ (0,1]` and the numerical condition `eq:c9-j0` on `j_0` (which
has a solution, `planner_instance_j0`): safety, almost-sure return, `eq:c9-epochs`,
`eq:c9-total-cost` and `eq:c9-cost-tail` hold for this policy, each epoch costing
`2 K ⌈2^j/K⌉` observations.  The policy bundle is `planner_instance`. -/
theorem c9_completion_instance {θ : Fin K → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {Ninit : ℝ} (hNinit : 0 ≤ Ninit)
    {j0 : ℕ} (hj0 : 1 ≤ j0)
    (hj0' : 32 * (Fintype.card (Fin K) : ℝ) / ε ^ 2 *
        max (Real.log (2 / δ) + 1 + 2 * j0 * Real.log 2)
          (2 * Real.log (3 * (Fintype.card (Fin K) : ℝ))) ≤ 2 ^ j0) :
    -- 1. safety
    bernSpace θ (⋃ j, plReach ε δ j ∩
        {ω | Incorrect θ ε ({plAct j ω} : Finset (Fin K)) ∧
          Accept (fun a : Fin K => ({a} : Finset (Fin K))) ε (plT δ j) (plAct j ω) (plP j ω)
            (rr (K := K)) (K * cJ K j) (fun t => Yv j t ω)})
      ≤ ENNReal.ofReal δ ∧
    -- 2. almost-sure return
    bernSpace θ (⋂ j, plReach (K := K) ε δ j) = 0 ∧
    -- 3. expected number of reached epochs
    ∫⁻ ω, ∑' j, (plReach (K := K) ε δ j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(bernSpace θ)
      ≤ ENNReal.ofReal (j0 + 1
          + 2 * Real.exp (-(ε ^ 2 / (64 * (Fintype.card (Fin K) : ℝ)) * 2 ^ j0 / 2))
          / (ε ^ 2 / (64 * (Fintype.card (Fin K) : ℝ)) * 2 ^ j0)) ∧
    -- 4. expected total cost
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' j, (plReach (K := K) ε δ j).indicator
        (fun _ => ENNReal.ofReal (((K * cJ K j : ℕ) : ℝ) + ((K * cJ K j : ℕ) : ℝ))) ω)
        ∂(bernSpace θ)
      ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * (Fintype.card (Fin K) : ℝ) * (j0 + 1)
          + (8 / (ε ^ 2 / (64 * (Fintype.card (Fin K) : ℝ)))
              + 4 * (Fintype.card (Fin K) : ℝ)
                / (ε ^ 2 / (64 * (Fintype.card (Fin K) : ℝ)) * 2 ^ j0))
            * Real.exp (-(ε ^ 2 / (64 * (Fintype.card (Fin K) : ℝ)) * 2 ^ j0 / 2))) ∧
    -- 5. cost tail
    ∀ j, j0 ≤ j →
      bernSpace θ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j
            + 2 * (Fintype.card (Fin K) : ℝ) * (j + 1))
          < ENNReal.ofReal Ninit + ∑' i, (plReach (K := K) ε δ i).indicator
              (fun _ => ENNReal.ofReal (((K * cJ K i : ℕ) : ℝ) + ((K * cJ K i : ℕ) : ℝ))) ω}
        ≤ ENNReal.ofReal
            (Real.exp (-(ε ^ 2 / (64 * (Fintype.card (Fin K) : ℝ)) * 2 ^ j))) := by
  have : Nonempty (Fin K) := ⟨⟨0, NeZero.pos K⟩⟩
  exact c9_completion_planner (planner_instance hθ hε δ) hθ hε hδ0 hδ1 hNinit hj0 hj0'

end PlannerInstance

end Instances

/-! ## `thm:c9-completion`: the bounds conditionally on the initial history -/

section CondInit

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The observation contract is stable under conditioning on an event of the planning
history `ℱ 0`: the conditional means are unchanged under `μ[· | E]`. -/
lemma contract_cond [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {θ : ι → ℝ}
    {I : Ω → ℕ → ι} {N : Ω → ℕ} (hC : Contract μ ℱ Y θ I N) {E : Set Ω}
    (hE : MeasurableSet[ℱ 0] E) (hE0 : μ E ≠ 0) : Contract (μ[|E]) ℱ Y θ I N where
  meas := hC.meas
  mem := hC.mem
  order := hC.order
  len := hC.len
  mean := fun t => by
    have : IsProbabilityMeasure (μ[|E]) := cond_isProbabilityMeasure hE0
    have hEm : MeasurableSet[m0] E := ℱ.le 0 _ hE
    have hYm : Measurable[m0] (Y t) := (hC.meas t).mono (ℱ.le _) le_rfl
    have hgm0 : Measurable[ℱ t] fun ω => θ (I ω t) :=
      (hC.meas_theta t).mono (ℱ.mono (Nat.zero_le t)) le_rfl
    have hgm : Measurable[m0] fun ω => θ (I ω t) := hgm0.mono (ℱ.le _) le_rfl
    have hYb : ∀ ω, ‖Y t ω‖ ≤ 1 := fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hC.mem t ω).1]
      exact (hC.mem t ω).2
    have hYint : ∀ ν : Measure Ω, IsFiniteMeasure ν → Integrable (Y t) ν := fun ν _ =>
      Integrable.of_bound hYm.aestronglyMeasurable 1 (ae_of_all _ hYb)
    have hgint : Integrable (fun ω => θ (I ω t)) μ := by
      have hint := integrable_condExp (μ := μ) (m := ℱ t) (f := Y t)
      exact hint.congr (hC.mean t)
    have hgint' : Integrable (fun ω => θ (I ω t)) (μ[|E]) := by
      unfold ProbabilityTheory.cond
      exact (hgint.restrict).smul_measure
        (ENNReal.inv_ne_top.mpr hE0)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) (hYint _ inferInstance)
      (fun s _ _ => hgint'.integrableOn) (fun s hs _ => ?_)
      hgm0.stronglyMeasurable.aestronglyMeasurable).symm
    have hsm : MeasurableSet[m0] s := ℱ.le t _ hs
    have hsE : MeasurableSet[ℱ t] (s ∩ E) := hs.inter (ℱ.mono (Nat.zero_le t) _ hE)
    have key : ∫ x in s ∩ E, θ (I x t) ∂μ = ∫ x in s ∩ E, Y t x ∂μ := by
      rw [← setIntegral_condExp (ℱ.le t) (hYint μ inferInstance) hsE]
      exact setIntegral_congr_ae (ℱ.le t _ hsE)
        ((hC.mean t).mono fun ω h _ => h.symm)
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
      Measure.restrict_restrict hsm, key]

lemma inter_eq_cond_mul [IsFiniteMeasure μ] {E : Set Ω} (hEm : MeasurableSet E) (S : Set Ω) :
    μ (E ∩ S) = μ[S|E] * μ E := (cond_mul_eq_inter hEm S μ).symm

lemma setLIntegral_eq_cond_mul [IsFiniteMeasure μ] {E : Set Ω} (hE0 : μ E ≠ 0)
    (f : Ω → ℝ≥0∞) : ∫⁻ ω in E, f ω ∂μ = (∫⁻ ω, f ω ∂(μ[|E])) * μ E := by
  unfold ProbabilityTheory.cond
  rw [lintegral_smul_measure, smul_eq_mul, mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel hE0 (measure_ne_top _ _), one_mul]

variable {A : Type*} {supp : A → Finset ι} {θ : ι → ℝ} {ε δ : ℝ}
  {Pf : ℕ → Filtration ℕ m0} {Yp : ℕ → ℕ → Ω → ℝ} {Ip : ℕ → Ω → ℕ → ι} {Np : ℕ → Ω → ℕ}
  {ℱ : ℕ → Filtration ℕ m0} {Y : ℕ → ℕ → Ω → ℝ} {I : ℕ → Ω → ℕ → ι} {N : ℕ → Ω → ℕ}
  {act : ℕ → Ω → A} {p : ℕ → Ω → ι → ι → ℝ} {w : ℕ → Ω → ι → ℝ}
  {menu : ℕ → Ω → Set (A × (ι → ι → ℝ) × (ι → ℝ))} {reach : ℕ → Set Ω} {T : ℕ → ℝ}

/-- The specified policy of `thm:c9-completion` is still the specified policy under the law
conditioned on an event of the initial history. -/
lemma PlannerPolicy_cond [IsFiniteMeasure μ]
    (h : PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T)
    {E : Set Ω} (hEP : ∀ j, MeasurableSet[Pf j 0] E) (hEV : ∀ j, MeasurableSet[ℱ j 0] E)
    (hE0 : μ E ≠ 0) :
    PlannerPolicy (μ[|E]) supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T where
  pilot := fun j => contract_cond (h.pilot j) (hEP j) hE0
  pilot_counts := h.pilot_counts
  valid := fun j => contract_cond (h.valid j) (hEV j) hE0
  pilot_meas := h.pilot_meas
  act_meas := h.act_meas
  p_meas := h.p_meas
  mix := h.mix
  gate := h.gate
  w_nonneg := h.w_nonneg
  w_sum := h.w_sum
  w_pos := h.w_pos
  valid_counts := h.valid_counts
  fallback := h.fallback
  minimal := h.minimal
  reach_pilot := h.reach_pilot
  reach_valid := h.reach_valid
  T_lower := h.T_lower
  T_upper := h.T_upper
  fail := h.fail

/-- **Theorem `thm:c9-completion`, conditionally on the initial history.**  Let `F_init` be
the initial history: a σ-algebra contained in every planning history (`F_init ≤ Pf j 0` and
`F_init ≤ ℱ j 0`), and let the initial cost `N_init` be any `F_init`-measurable extended
nonnegative function (random, not deterministic).  For the specified policy
(`CloseDF.PlannerPolicy`) the bounds of the theorem hold conditionally on `F_init`, in the
integrated form: for *every* `F_init`-measurable event `E`,

1. `P(E ∩ {an incorrect action is returned}) ≤ δ P(E)`;
2. `P(E ∩ {no return}) = 0`;
3. `E[1_E · #epochs] ≤ (j_0 + 1 + 2 e_0/(γ t_0)) P(E)` (`eq:c9-epochs`);
4. `E[1_E · N_total] ≤ E[1_E · N_init] + (4 t_0 + 2K(j_0+1) + (8/γ + 4K/(γ t_0)) e_0) P(E)`
   (`eq:c9-total-cost`, i.e. `E[N_total | F_init] ≤ N_init + …` almost surely);
5. for `j ≥ j_0`,
   `P(E ∩ {N_total > N_init + 4·2^j + 2K(j+1)}) ≤ e^{-γ 2^j} P(E)` (`eq:c9-cost-tail`).

Proof: `CloseDF.c9_completion_planner` applied to the conditioned law `μ[· | E]`, under which
the observation contract still holds (`contract_cond`).  This replaces the unconditional
form with a deterministic `N_init`; `E = Ω` gives back `c9_completion_random_init`. -/
theorem c9_completion_conditional [IsProbabilityMeasure μ] [Nonempty ι] [Countable A]
    (h : PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {j0 : ℕ} (hj0 : 1 ≤ j0)
    (hj0' : 32 * (Fintype.card ι : ℝ) / ε ^ 2 *
        max (Real.log (2 / δ) + 1 + 2 * j0 * Real.log 2)
          (2 * Real.log (3 * (Fintype.card ι : ℝ))) ≤ 2 ^ j0)
    (Finit : MeasurableSpace Ω) (hinitP : ∀ j, Finit ≤ Pf j 0) (hinitV : ∀ j, Finit ≤ ℱ j 0)
    (Ninit : Ω → ℝ≥0∞) (hN : Measurable[Finit] Ninit) {E : Set Ω}
    (hE : MeasurableSet[Finit] E) :
    -- 1. safety
    μ (E ∩ ⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        Accept supp ε (T j) (act j ω) (p j ω) (I j ω) (N j ω) (fun t => Y j t ω)})
      ≤ ENNReal.ofReal δ * μ E ∧
    -- 2. almost-sure return
    μ (E ∩ ⋂ j, reach j) = 0 ∧
    -- 3. expected number of reached epochs
    ∫⁻ ω in E, ∑' j, (reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0 / 2))
          / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0)) * μ E ∧
    -- 4. expected total cost
    ∫⁻ ω in E, (Ninit ω + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω) ∂μ
      ≤ ∫⁻ ω in E, Ninit ω ∂μ
        + ENNReal.ofReal (4 * 2 ^ j0 + 2 * (Fintype.card ι : ℝ) * (j0 + 1)
          + (8 / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)))
              + 4 * (Fintype.card ι : ℝ) / (ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0))
            * Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j0 / 2))) * μ E ∧
    -- 5. cost tail
    ∀ j, j0 ≤ j →
      μ (E ∩ {ω | Ninit ω + ENNReal.ofReal (4 * 2 ^ j + 2 * (Fintype.card ι : ℝ) * (j + 1))
          < Ninit ω + ∑' i, (reach i).indicator
              (fun ω => ENNReal.ofReal ((Np i ω : ℝ) + (N i ω : ℝ))) ω})
        ≤ ENNReal.ofReal (Real.exp (-(ε ^ 2 / (64 * (Fintype.card ι : ℝ)) * 2 ^ j))) * μ E := by
  have hEm : MeasurableSet[m0] E := (Pf 0).le 0 _ (hinitP 0 _ hE)
  have hNm : Measurable[m0] Ninit := hN.mono ((hinitP 0).trans ((Pf 0).le 0)) le_rfl
  by_cases hE0 : μ E = 0
  · have hr : μ.restrict E = 0 := Measure.restrict_eq_zero.mpr hE0
    have hz : ∀ S : Set Ω, μ (E ∩ S) = 0 := fun S =>
      measure_mono_null Set.inter_subset_left hE0
    refine ⟨by rw [hz]; exact zero_le, hz _, by rw [hr]; simp, by rw [hr]; simp,
      fun j _ => by rw [hz]; exact zero_le⟩
  · have : IsProbabilityMeasure (μ[|E]) := cond_isProbabilityMeasure hE0
    have hpol := PlannerPolicy_cond h (fun j => hinitP j _ hE) (fun j => hinitV j _ hE) hE0
    obtain ⟨c1, c2, c3, c4, c5⟩ :=
      c9_completion_planner hpol hθ hε hδ0 hδ1 (le_refl (0 : ℝ)) hj0 hj0'
    simp only [ENNReal.ofReal_zero, zero_add] at c4 c5
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [inter_eq_cond_mul hEm]
      exact mul_le_mul' c1 le_rfl
    · rw [inter_eq_cond_mul hEm, c2, zero_mul]
    · rw [setLIntegral_eq_cond_mul hE0]
      exact mul_le_mul' c3 le_rfl
    · rw [lintegral_add_left hNm, setLIntegral_eq_cond_mul hE0 (fun ω => ∑' j,
        (reach j).indicator (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω)]
      exact add_le_add le_rfl (mul_le_mul' c4 le_rfl)
    · intro j hj
      refine (measure_mono (Set.inter_subset_inter_right E ?_)).trans
        ((inter_eq_cond_mul hEm _).le.trans (mul_le_mul' (c5 j hj) le_rfl))
      intro ω hω
      have hω' : Ninit ω + ENNReal.ofReal (4 * 2 ^ j + 2 * (Fintype.card ι : ℝ) * (j + 1))
          < Ninit ω + ∑' i, (reach i).indicator
              (fun ω => ENNReal.ofReal ((Np i ω : ℝ) + (N i ω : ℝ))) ω := hω
      exact lt_of_add_lt_add_left hω'

end CondInit

/-! ## `lem:df-log-enclosure`: an executable, step-counted routine -/

section LogRoutine

/-- Binary range reduction, with an operation counter.  State: fuel, current `u`, exponent
`k`, executed operations.  A scaling step executes three operations (two comparisons and one
halving or doubling); the final step executes the two comparisons. -/
def redLoop : ℕ → ℚ → ℤ → ℕ → ℚ × ℤ × ℕ
  | 0, u, k, c => (u, k, c + 2)
  | n + 1, u, k, c =>
    if 2 ≤ u then redLoop n (u / 2) (k + 1) (c + 3)
    else if u < 1 then redLoop n (2 * u) (k - 1) (c + 3)
    else (u, k, c + 2)

lemma redLoop_spec (n : ℕ) : ∀ (u : ℚ) (k : ℤ) (c : ℕ),
    (1 / 2 : ℚ) ^ n ≤ u → u < 2 ^ (n + 1) → (0 < k → 1 ≤ u) → (k < 0 → u < 2) →
    1 ≤ (redLoop n u k c).1 ∧ (redLoop n u k c).1 < 2 ∧
    (2 : ℚ) ^ (redLoop n u k c).2.1 * (redLoop n u k c).1 = 2 ^ k * u ∧
    (redLoop n u k c).2.2 + 3 * k.natAbs = c + 3 * (redLoop n u k c).2.1.natAbs + 2 := by
  induction n with
  | zero =>
    intro u k c h1 h2 _ _
    refine ⟨?_, ?_, rfl, ?_⟩
    · show 1 ≤ u
      simpa using h1
    · show u < 2
      simpa using h2
    · show c + 2 + 3 * k.natAbs = c + 3 * k.natAbs + 2
      omega
  | succ n ih =>
    intro u k c h1 h2 h3 h4
    by_cases hu2 : 2 ≤ u
    · have hk : 0 ≤ k := by
        by_contra hk
        exact absurd (h4 (not_le.mp hk)) (not_lt.mpr hu2)
      have e : redLoop (n + 1) u k c = redLoop n (u / 2) (k + 1) (c + 3) := by
        simp only [redLoop, ite_eq_left hu2]
      rw [e]
      have hpow : (1 / 2 : ℚ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      obtain ⟨a1, a2, a3, a4⟩ := ih (u / 2) (k + 1) (c + 3) (by linarith)
        (by rw [pow_succ] at h2; linarith) (fun _ => by linarith) (fun h => by omega)
      refine ⟨a1, a2, ?_, ?_⟩
      · rw [a3, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        ring
      · omega
    · by_cases hu1 : u < 1
      · have hk : k ≤ 0 := by
          by_contra hk
          exact absurd (h3 (not_le.mp hk)) (not_le.mpr hu1)
        have e : redLoop (n + 1) u k c = redLoop n (2 * u) (k - 1) (c + 3) := by
          simp only [redLoop, ite_eq_right hu2, ite_eq_left hu1]
        rw [e]
        have hpow : (2 : ℚ) ≤ 2 ^ (n + 1) := by
          have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
        obtain ⟨a1, a2, a3, a4⟩ := ih (2 * u) (k - 1) (c + 3)
          (by rw [pow_succ] at h1; linarith) (by linarith) (fun h => by omega)
          (fun _ => by linarith)
        refine ⟨a1, a2, ?_, ?_⟩
        · rw [a3, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
          ring
        · omega
      · have e : redLoop (n + 1) u k c = (u, k, c + 2) := by
          simp only [redLoop, ite_eq_right hu2, ite_eq_right hu1]
        rw [e]
        refine ⟨not_lt.mp hu1, not_le.mp hu2, rfl, ?_⟩
        show c + 2 + 3 * k.natAbs = c + 3 * k.natAbs + 2
        omega

/-- The fuel `|num x| + den x` suffices for the range reduction of a positive rational. -/
lemma fuel_ok {x : ℚ} (hx : 0 < x) :
    (1 / 2 : ℚ) ^ (x.num.natAbs + x.den) ≤ x ∧ x < 2 ^ (x.num.natAbs + x.den + 1) := by
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have hden : (1 : ℚ) ≤ (x.den : ℚ) := by exact_mod_cast x.pos
  have hxe : x = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
    have h1 : ((x.num.natAbs : ℕ) : ℚ) = (x.num : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_pos hnum]
    rw [h1]
    exact (Rat.num_div_den x).symm
  have ha1 : (1 : ℚ) ≤ (x.num.natAbs : ℚ) := by
    have : 1 ≤ x.num.natAbs := by omega
    exact_mod_cast this
  have ha2 : ((x.num.natAbs : ℕ) : ℚ) < 2 ^ x.num.natAbs := by
    exact_mod_cast Nat.lt_two_pow_self
  have hd2 : ((x.den : ℕ) : ℚ) < 2 ^ x.den := by
    exact_mod_cast Nat.lt_two_pow_self
  constructor
  · have h1 : (1 / 2 : ℚ) ^ (x.num.natAbs + x.den) ≤ (1 / 2) ^ x.den :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _)
    have h2 : (1 / 2 : ℚ) ^ x.den ≤ 1 / (x.den : ℚ) := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by linarith) hd2.le
    have h3 : 1 / (x.den : ℚ) ≤ x := by
      conv_rhs => rw [hxe]
      exact div_le_div_of_nonneg_right ha1 (by linarith)
    linarith
  · have h1 : x ≤ (x.num.natAbs : ℚ) := by
      conv_lhs => rw [hxe]
      exact div_le_self (by linarith) hden
    have h2 : (2 : ℚ) ^ x.num.natAbs ≤ 2 ^ (x.num.natAbs + x.den + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

/-- The adaptive series loop for `2 ∑_j t^{2j+1}/(2j+1)`, with an operation counter.
State: fuel, current power `pw = 2 t^{2j+1}`, odd denominator `d = 2j+1`, partial sum, executed
operations; `t2 = t²`, `q = 1 - t²`.  Each visit computes the geometric tail `pw/(d q)` and
tests `m · tail ≤ thr` (four operations: product, quotient, scaling, comparison); if the test
fails, one term is added (four more: quotient, accumulation, power update, next odd
denominator).  Returns (partial sum, tail, executed operations). -/
def serLoop (t2 q m thr : ℚ) : ℕ → ℚ → ℚ → ℚ → ℕ → ℚ × ℚ × ℕ
  | 0, pw, d, acc, c => (acc, pw / (d * q), c + 4)
  | n + 1, pw, d, acc, c =>
    if m * (pw / (d * q)) ≤ thr then (acc, pw / (d * q), c + 4)
    else serLoop t2 q m thr n (pw * t2) (d + 2) (acc + pw / d) (c + 8)

lemma serLoop_spec (t m thr : ℚ) (n : ℕ) : ∀ (j c : ℕ),
    (∃ J, j ≤ J ∧ J ≤ j + n ∧ m * atanhTail t J ≤ thr) →
    ∃ J, j ≤ J ∧ (∀ J', j ≤ J' → m * atanhTail t J' ≤ thr → J ≤ J') ∧
      m * atanhTail t J ≤ thr ∧
      serLoop (t ^ 2) (1 - t ^ 2) m thr n (2 * t ^ (2 * j + 1)) (2 * (j : ℚ) + 1)
          (atanhPartial t j) c
        = (atanhPartial t J, atanhTail t J, c + 8 * (J - j) + 4) := by
  induction n with
  | zero =>
    rintro j c ⟨J, h1, h2, h3⟩
    have hJ : J = j := by omega
    subst hJ
    exact ⟨J, le_rfl, fun J' h _ => h, h3, by simp [serLoop, atanhTail]⟩
  | succ n ih =>
    rintro j c ⟨J, h1, h2, h3⟩
    by_cases htest : m * atanhTail t j ≤ thr
    · refine ⟨j, le_rfl, fun J' h _ => h, htest, ?_⟩
      have htest' : m * (2 * t ^ (2 * j + 1) / ((2 * (j : ℚ) + 1) * (1 - t ^ 2))) ≤ thr := htest
      simp only [serLoop, ite_eq_left htest']
      simp [atanhTail]
    · have hJj : J ≠ j := fun h => htest (h ▸ h3)
      obtain ⟨J0, b1, b2, b3, b4⟩ := ih (j + 1) (c + 8) ⟨J, by omega, by omega, h3⟩
      refine ⟨J0, by omega, fun J' h hJ' => ?_, b3, ?_⟩
      · have : J' ≠ j := fun h => htest (h ▸ hJ')
        exact b2 J' (by omega) hJ'
      · have htest' : ¬ m * (2 * t ^ (2 * j + 1) / ((2 * (j : ℚ) + 1) * (1 - t ^ 2))) ≤ thr :=
          htest
        have e1 : 2 * t ^ (2 * j + 1) * t ^ 2 = 2 * t ^ (2 * (j + 1) + 1) := by ring
        have e2 : 2 * (j : ℚ) + 1 + 2 = 2 * ((j + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
        have e3 : atanhPartial t j + 2 * t ^ (2 * j + 1) / (2 * (j : ℚ) + 1)
            = atanhPartial t (j + 1) := by
          unfold atanhPartial
          rw [sum_range_succ]
          ring
        simp only [serLoop, ite_eq_right htest']
        rw [e1, e2, e3, b4]
        have : c + 8 + 8 * (J0 - (j + 1)) + 4 = c + 8 * (J0 - j) + 4 := by omega
        rw [this]

/-- **The enclosure routine of `lem:df-log-enclosure`, executable on rationals.**
`logEncl x w` returns `(lo, hi, ops)`:

1. binary range reduction `x = 2^k u`, `1 ≤ u < 2` (`redLoop`);
2. `t = (u-1)/(u+1)` and the series `log u = 2 ∑ t^{2j+1}/(2j+1)`, summed until the geometric
   tail is at most `w/2` (`serLoop`);
3. the series of `log 2` (`t = 1/3`), summed until `|k|` times its tail is at most `w/2`;
4. interval combination `k · [P₂, P₂ + T₂] + [P_u, P_u + T_u]`.

`ops` is the number of executed rational operations: the counters of the three loops plus
sixteen for the glue (three for `t`; `t²`, `1 - t²`, `2t`; `w/2`; `|k|`; `P₂ + T₂`; two
products; `min`, `max`; three additions).  The fuel arguments only make the recursion
structural; `logEncl_spec` shows that the loops stop before the fuel is exhausted. -/
def logEncl (x w : ℚ) : ℚ × ℚ × ℕ :=
  let r := redLoop (x.num.natAbs + x.den) x 0 0
  let t := (r.1 - 1) / (r.1 + 1)
  let s1 := serLoop (t ^ 2) (1 - t ^ 2) 1 (w / 2) (⌈1 / w⌉₊ + 1) (2 * t) 1 0 0
  let s2 := serLoop ((1 / 3) ^ 2) (1 - (1 / 3) ^ 2) |(r.2.1 : ℚ)| (w / 2)
    (⌈1 / w⌉₊ * r.2.1.natAbs + 1) (2 * (1 / 3)) 1 0 0
  (min ((r.2.1 : ℚ) * s2.1) ((r.2.1 : ℚ) * (s2.1 + s2.2.1)) + s1.1,
   max ((r.2.1 : ℚ) * s2.1) ((r.2.1 : ℚ) * (s2.1 + s2.2.1)) + (s1.1 + s1.2.1),
   r.2.2 + s1.2.2 + s2.2.2 + 16)

lemma serLoop_init (t2 q m thr t : ℚ) (n c : ℕ) :
    serLoop t2 q m thr n (2 * t) 1 0 c
      = serLoop t2 q m thr n (2 * t ^ (2 * 0 + 1)) (2 * ((0 : ℕ) : ℚ) + 1)
          (atanhPartial t 0) c := by
  simp [atanhPartial]

/-- **Lemma `lem:df-log-enclosure` for the executable routine `logEncl`.**  For every positive
rational `x` and width `w > 0`, `logEncl x w = (lo, hi, ops)` satisfies
`lo ≤ log x ≤ hi`, `hi - lo ≤ w`, and the number of *executed* rational operations (counted
by the loops themselves, not declared) is at most
`61 (1 + |log x|) + 16 ⌊log₂ ⌈1/w⌉⌋`.
The enclosure is `NewDF.log_scaled_enclosure` (so `atanh_enclosure`, `log_two_enclosure`)
applied to the `k`, `u` and term counts the loops produce; the stopping indices are bounded by
`CloseDF.logTerms` through `atanhTail_le`.  This replaces the declared cost formula
`CloseDF.logOps` of `log_enclosure_ops`. -/
theorem logEncl_spec {x w : ℚ} (hx : 0 < x) (hw : 0 < w) :
    ((logEncl x w).1 : ℝ) ≤ Real.log x ∧ Real.log x ≤ ((logEncl x w).2.1 : ℝ) ∧
      (logEncl x w).2.1 - (logEncl x w).1 ≤ w ∧
      ((logEncl x w).2.2 : ℝ)
        ≤ 61 * (1 + |Real.log x|) + 16 * (Nat.log 2 ⌈1 / w⌉₊ : ℝ) := by
  obtain ⟨hf1, hf2⟩ := fuel_ok hx
  obtain ⟨u, k, c, hr⟩ : ∃ u k c, redLoop (x.num.natAbs + x.den) x 0 0 = (u, k, c) :=
    ⟨_, _, _, rfl⟩
  have hred := redLoop_spec (x.num.natAbs + x.den) x 0 0 hf1 hf2
    (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
  rw [hr] at hred
  obtain ⟨hu1, hu2, hxu, hc⟩ := hred
  simp only [zpow_zero, one_mul, Int.natAbs_zero, mul_zero, add_zero, zero_add] at hxu hc
  obtain ⟨ht0, ht1, -, -⟩ := atanh_enclosure hu1 hu2.le 0
  have hWpos : 0 < ⌈1 / w⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hW : 1 ≤ w * (⌈1 / w⌉₊ : ℚ) := by
    have := Nat.le_ceil (1 / w)
    rw [div_le_iff₀ hw] at this
    linarith
  have hkabs : ((k.natAbs : ℕ) : ℚ) = |(k : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  -- the series of `log u`
  have hT1 := atanhTail_le ht0 ht1 (logTerms w 1)
  have a1 := ninth_pow_aux (⌈1 / w⌉₊ * 1) hw.le (zero_le_one (α := ℚ))
    (by push_cast; linarith)
  have htest1 : 1 * atanhTail ((u - 1) / (u + 1)) (logTerms w 1) ≤ w / 2 := by
    unfold logTerms at hT1 ⊢
    linarith [hT1.2]
  obtain ⟨J1, -, hJ1min, hJ1test, hs1⟩ := serLoop_spec ((u - 1) / (u + 1)) 1 (w / 2)
    (⌈1 / w⌉₊ + 1) 0 0 ⟨logTerms w 1, Nat.zero_le _, by
      have := Nat.log_le_self 2 (⌈1 / w⌉₊ * 1)
      unfold logTerms
      omega, htest1⟩
  have hJ1 : J1 ≤ logTerms w 1 := hJ1min _ (Nat.zero_le _) htest1
  -- the series of `log 2`
  have hT2 := atanhTail_le (t := 1 / 3) (by norm_num) le_rfl (logTerms w k.natAbs)
  have a2 := ninth_pow_aux (⌈1 / w⌉₊ * k.natAbs) hw.le (abs_nonneg (k : ℚ))
    (by push_cast; rw [hkabs]; nlinarith [abs_nonneg (k : ℚ)])
  have htest2 : |(k : ℚ)| * atanhTail (1 / 3) (logTerms w k.natAbs) ≤ w / 2 := by
    have := mul_le_mul_of_nonneg_left hT2.2 (abs_nonneg (k : ℚ))
    unfold logTerms at this ⊢
    linarith
  obtain ⟨J2, -, hJ2min, hJ2test, hs2⟩ := serLoop_spec (1 / 3) |(k : ℚ)| (w / 2)
    (⌈1 / w⌉₊ * k.natAbs + 1) 0 0 ⟨logTerms w k.natAbs, Nat.zero_le _, by
      have := Nat.log_le_self 2 (⌈1 / w⌉₊ * k.natAbs)
      unfold logTerms
      omega, htest2⟩
  have hJ2 : J2 ≤ logTerms w k.natAbs := hJ2min _ (Nat.zero_le _) htest2
  have hJ2' : Nat.log 2 (⌈1 / w⌉₊ * k.natAbs) ≤ Nat.log 2 ⌈1 / w⌉₊ + k.natAbs + 1 := by
    by_cases hm0 : k.natAbs = 0
    · simp [hm0]
    · have b1 : ⌈1 / w⌉₊ < 2 ^ (Nat.log 2 ⌈1 / w⌉₊ + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have b2 : k.natAbs < 2 ^ k.natAbs := Nat.lt_two_pow_self
      have b3 : ⌈1 / w⌉₊ * k.natAbs < 2 ^ (Nat.log 2 ⌈1 / w⌉₊ + k.natAbs + 1) := by
        calc ⌈1 / w⌉₊ * k.natAbs
            < 2 ^ (Nat.log 2 ⌈1 / w⌉₊ + 1) * 2 ^ k.natAbs := Nat.mul_lt_mul'' b1 b2
          _ = 2 ^ (Nat.log 2 ⌈1 / w⌉₊ + k.natAbs + 1) := by ring
      have b4 := Nat.log_lt_of_lt_pow (mul_ne_zero hWpos.ne' hm0) b3
      omega
  -- the value returned by the routine
  have hE : logEncl x w = (logLo k u J1 J2, logHi k u J1 J2,
      c + (0 + 8 * (J1 - 0) + 4) + (0 + 8 * (J2 - 0) + 4) + 16) := by
    simp only [logEncl, hr]
    rw [serLoop_init _ _ _ _ ((u - 1) / (u + 1)), hs1, serLoop_init _ _ _ _ (1 / 3), hs2]
    rfl
  rw [hE]
  have henc := log_scaled_enclosure hu1 hu2.le k J1 J2 (lo := logLo k u J1 J2)
    (hi := logHi k u J1 J2) rfl rfl
  have hxR : (x : ℝ) = (2 : ℝ) ^ k * (u : ℝ) := by rw [← hxu]; push_cast; rfl
  rw [← hxR] at henc
  refine ⟨henc.1, henc.2.1, ?_, ?_⟩
  · have hT2nn := (atanhTail_le (t := 1 / 3) (by norm_num) le_rfl J2).1
    have e : logHi k u J1 J2 - logLo k u J1 J2
        = |(k : ℚ)| * atanhTail (1 / 3) J2 + atanhTail ((u - 1) / (u + 1)) J1 := by
      have e1 : (k : ℚ) * (atanhPartial (1 / 3) J2 + atanhTail (1 / 3) J2)
          - (k : ℚ) * atanhPartial (1 / 3) J2 = (k : ℚ) * atanhTail (1 / 3) J2 := by ring
      have e2 := max_sub_min_eq_abs ((k : ℚ) * atanhPartial (1 / 3) J2)
        ((k : ℚ) * (atanhPartial (1 / 3) J2 + atanhTail (1 / 3) J2))
      rw [e1, abs_mul, abs_of_nonneg hT2nn] at e2
      unfold logHi logLo
      linarith
    rw [e]
    linarith
  · have hu0 : (0 : ℝ) < u := by
      have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
      linarith
    have hlogx : Real.log x = k * Real.log 2 + Real.log u := by
      rw [hxR, Real.log_mul (zpow_ne_zero _ two_ne_zero) hu0.ne', Real.log_zpow]
    have hlu0 : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu1)
    have hlu2 : Real.log u ≤ Real.log 2 :=
      Real.log_le_log hu0 (by exact_mod_cast hu2.le)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hm : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hkl : |(k : ℝ)| * Real.log 2 ≤ |Real.log x| + Real.log 2 := by
      have e : (k : ℝ) * Real.log 2 = Real.log x - Real.log u := by linarith
      have h1 : |(k : ℝ) * Real.log 2| ≤ |Real.log x| + |Real.log u| := by
        rw [e]; exact abs_sub _ _
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log 2),
        abs_of_nonneg hlu0] at h1
      linarith
    have hmL : ((k.natAbs : ℕ) : ℝ) ≤ 2 * |Real.log x| + 1 := by
      rw [hm]
      rcases le_or_gt |(k : ℝ)| 1 with h | h
      · linarith [abs_nonneg (Real.log x)]
      · nlinarith [mul_le_mul_of_nonneg_left hlog2 (sub_nonneg.2 h.le)]
    have hnat : c + (0 + 8 * (J1 - 0) + 4) + (0 + 8 * (J2 - 0) + 4) + 16
        ≤ 11 * k.natAbs + 16 * Nat.log 2 ⌈1 / w⌉₊ + 50 := by
      unfold logTerms at hJ1 hJ2
      rw [mul_one] at hJ1
      omega
    have hcast : ((c + (0 + 8 * (J1 - 0) + 4) + (0 + 8 * (J2 - 0) + 4) + 16 : ℕ) : ℝ)
        ≤ 11 * ((k.natAbs : ℕ) : ℝ) + 16 * (Nat.log 2 ⌈1 / w⌉₊ : ℝ) + 50 := by
      exact_mod_cast hnat
    linarith [abs_nonneg (Real.log x)]

/-- **`lem:df-log-enclosure`, unit absolute width, for the executable routine:** `logEncl x 1`
encloses `log x` in an interval of width at most one and executes at most `61 (1 + |log x|)`
rational operations, the stated `O(1 + |log x|)` with an explicit constant. -/
theorem logEncl_unit {x : ℚ} (hx : 0 < x) :
    ((logEncl x 1).1 : ℝ) ≤ Real.log x ∧ Real.log x ≤ ((logEncl x 1).2.1 : ℝ) ∧
      (logEncl x 1).2.1 - (logEncl x 1).1 ≤ 1 ∧
      ((logEncl x 1).2.2 : ℝ) ≤ 61 * (1 + |Real.log x|) := by
  obtain ⟨h1, h2, h3, h4⟩ := logEncl_spec hx (w := 1) one_pos
  have e3 : (Nat.log 2 ⌈(1 : ℚ) / 1⌉₊ : ℝ) = 0 := by simp
  rw [e3] at h4
  exact ⟨h1, h2, h3, by linarith⟩

end LogRoutine

/-! ## `thm:adaptive-smooth-cd` (a): the limits in the temperature `κ` -/

section SmoothLimits

open JointRootCert.NewMA JointRootCert.CloseMA

/-- **`thm:adaptive-smooth-cd` (a), the hard-min end of the bracket.**  As `κ ↓ 0` the smooth
margin `H^{(κ)}` converges to the hard minimum `min_z h_z` of the challenger margins: the
bracket `NewMA.lse_bracket` has width `κ log |B_a| → 0`. -/
theorem lse_tendsto_min {B : Type*} [Fintype B] [Nonempty B] (h : B → ℝ) :
    Tendsto (fun κ : ℝ => lseMargin κ h) (𝓝[>] 0) (𝓝 (univ.inf' univ_nonempty h)) := by
  have hu : Tendsto (fun κ : ℝ => univ.inf' univ_nonempty h + κ * Real.log (Fintype.card B))
      (𝓝[>] 0) (𝓝 (univ.inf' univ_nonempty h)) := by
    have h0 : Tendsto (fun κ : ℝ => univ.inf' univ_nonempty h + κ * Real.log (Fintype.card B))
        (𝓝 0) (𝓝 (univ.inf' univ_nonempty h + 0 * Real.log (Fintype.card B))) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ hκ using (lse_bracket hκ h).1
  · filter_upwards [self_mem_nhdsWithin] with κ hκ using (lse_bracket hκ h).2

/-- **`thm:adaptive-smooth-cd` (a), the expected change for a large temperature, with an
explicit rate.**  On the tied-challenger configuration (`d_i / s_i = h`, correlation
`r = |q₁|/s₁ ∈ (0,1)` with `z₁`, orthogonal to `z₂`), for every `κ > 0` the expected change
of the smooth margin differs from `(h/2)(1/√(1-r²) - 1)` by at most
`(A² + b²)/(8κ) + (A⁴ + (18/5) b⁴)/(8κ³)`, `A = h (1/√(1-r²) - 1)`, `b² = r²/(1-r²)`
(from `CloseMA.lse_quad_integral`; no restriction `r ≤ 1/2`). -/
theorem smooth_lse_large_kappa {κ h r d₁ s₁ q₁ d₂ s₂ : ℝ} (hκ : 0 < κ)
    (hr0 : 0 < r) (hr1 : r < 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h) (hq₁ : |q₁| = r * s₁) :
    |∫ ξ, (lseMargin κ ![postMargin d₁ s₁ q₁ ξ, postMargin d₂ s₂ 0 ξ] -
          lseMargin κ ![d₁ / s₁, d₂ / s₂]) ∂stdN -
        h / 2 * (1 / Real.sqrt (1 - r ^ 2) - 1)| ≤
      ((h * (1 / Real.sqrt (1 - r ^ 2) - 1)) ^ 2 + r ^ 2 / (1 - r ^ 2)) / (8 * κ) +
        ((h * (1 / Real.sqrt (1 - r ^ 2) - 1)) ^ 4 + 18 / 5 * (r ^ 2 / (1 - r ^ 2)) ^ 2)
          / (8 * κ ^ 3) := by
  have hr2 : r ^ 2 < 1 := sq_lt_one_of hr0 hr1
  have hw := sqrt_one_sub_sq_pos hr2
  have hwsq := sqrt_one_sub_sq_sq hr2
  obtain ⟨ρ, hq, hρ⟩ : ∃ ρ : ℝ, q₁ = ρ * s₁ ∧ ρ ^ 2 = r ^ 2 := by
    rcases signed_corr hr0 hs₁ hq₁ with h1 | h1
    · exact ⟨r, h1, rfl⟩
    · exact ⟨-r, h1, by ring⟩
  have hd₁' : d₁ = h * s₁ := by rw [← hd₁]; field_simp
  have e0 : lseMargin κ ![h, h] = h := by
    rw [lse_pair hκ]
    simp
  have hpt : ∀ ξ : ℝ, lseMargin κ ![postMargin d₁ s₁ q₁ ξ, postMargin d₂ s₂ 0 ξ] -
      lseMargin κ ![d₁ / s₁, d₂ / s₂] =
      (h * (1 / Real.sqrt (1 - r ^ 2) - 1) - ρ / Real.sqrt (1 - r ^ 2) * ξ) / 2 -
        κ * Real.log (Real.cosh ((h * (1 / Real.sqrt (1 - r ^ 2) - 1) -
          ρ / Real.sqrt (1 - r ^ 2) * ξ) / (2 * κ))) := by
    intro ξ
    have e : (h - ρ * ξ) / Real.sqrt (1 - r ^ 2) - h =
        h * (1 / Real.sqrt (1 - r ^ 2) - 1) - ρ / Real.sqrt (1 - r ^ 2) * ξ := by
      field_simp
      ring
    rw [postMargin_zero hs₂, hd₂, hd₁, e0, hd₁', hq,
      postMargin_eq hs₁ (by rw [hρ]; exact hr2), hρ, lse_pair hκ, e]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  obtain ⟨hlo, hup⟩ := lse_quad_integral hκ (h * (1 / Real.sqrt (1 - r ^ 2) - 1))
    (ρ / Real.sqrt (1 - r ^ 2))
  have hb2 : (ρ / Real.sqrt (1 - r ^ 2)) ^ 2 = r ^ 2 / (1 - r ^ 2) := by
    rw [div_pow, hρ, hwsq]
  have hb4 : (ρ / Real.sqrt (1 - r ^ 2)) ^ 4 = (r ^ 2 / (1 - r ^ 2)) ^ 2 := by
    rw [← hb2]; ring
  rw [hb2] at hlo hup
  rw [hb4] at hup
  have hb2nn : 0 ≤ r ^ 2 / (1 - r ^ 2) := div_nonneg (sq_nonneg r) (by linarith)
  have hX : 0 ≤ ((h * (1 / Real.sqrt (1 - r ^ 2) - 1)) ^ 2 + r ^ 2 / (1 - r ^ 2)) / (8 * κ) :=
    div_nonneg (add_nonneg (sq_nonneg _) hb2nn) (by positivity)
  have hY : 0 ≤ ((h * (1 / Real.sqrt (1 - r ^ 2) - 1)) ^ 4
      + 18 / 5 * (r ^ 2 / (1 - r ^ 2)) ^ 2) / (8 * κ ^ 3) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **`thm:adaptive-smooth-cd` (a), the remark "recovering `LMA-CD-Joint`'s `+(1/4) h r²` as
`κ → ∞`", exact form.**  For every correlation `r ∈ (0,1)`, as `κ → ∞` the expected change
of the smooth margin on the tied configuration converges to `(h/2)(1/√(1-r²) - 1)`, which is
`h r²/4 + O(r⁴)` (`NewMA.lma_tied`, last two clauses). -/
theorem smooth_lse_tendsto {h r d₁ s₁ q₁ d₂ s₂ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h) (hq₁ : |q₁| = r * s₁) :
    Tendsto (fun κ : ℝ => ∫ ξ, (lseMargin κ ![postMargin d₁ s₁ q₁ ξ, postMargin d₂ s₂ 0 ξ] -
        lseMargin κ ![d₁ / s₁, d₂ / s₂]) ∂stdN) atTop
      (𝓝 (h / 2 * (1 / Real.sqrt (1 - r ^ 2) - 1))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hbound : Tendsto (fun κ : ℝ =>
      ((h * (1 / Real.sqrt (1 - r ^ 2) - 1)) ^ 2 + r ^ 2 / (1 - r ^ 2)) / (8 * κ) +
        ((h * (1 / Real.sqrt (1 - r ^ 2) - 1)) ^ 4 + 18 / 5 * (r ^ 2 / (1 - r ^ 2)) ^ 2)
          / (8 * κ ^ 3)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun κ : ℝ => 8 * κ) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have t3 : Tendsto (fun κ : ℝ => 8 * κ ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop (by norm_num)
    have := (tendsto_const_nhds (x :=
        (h * (1 / Real.sqrt (1 - r ^ 2) - 1)) ^ 2 + r ^ 2 / (1 - r ^ 2))).div_atTop t1
      |>.add ((tendsto_const_nhds (x := (h * (1 / Real.sqrt (1 - r ^ 2) - 1)) ^ 4
        + 18 / 5 * (r ^ 2 / (1 - r ^ 2)) ^ 2)).div_atTop t3)
    simpa using this
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  rw [Real.norm_eq_abs]
  exact smooth_lse_large_kappa hκ hr0 hr1 hs₁ hs₂ hd₁ hd₂ hq₁

/-- **`thm:adaptive-smooth-cd` (a), `κ → ∞` recovers `LMA-CD-Joint`.**  On the tied-challenger
configuration of `prop:ma-jensen-drag` (a) (`H_t(z₁,w) = H_t(z₂,w) = h ∈ (0, β)`, correlation
`r ∈ (0,1)` with `z₁`, `q₂ = 0`), the cost-normalised expected change of the smooth
log-sum-exp margin converges, as `κ → ∞`, to the `LMA-CD-Joint` acquisition value
`α^LMA(x) = (h/(2c))(1/√(1-r²) - 1)` of `eq:lma-exact-pos` (`NewMA.lma_tied`).  The other end
of the temperature range is `lse_tendsto_min` (hard minimum as `κ ↓ 0`). -/
theorem smooth_lse_recovers_lma {c β h r : ℝ} (hc : 0 < c) (hh0 : 0 < h) (hhβ : h < β)
    (hr0 : 0 < r) (hr1 : r < 1) (d s q : Fin 2 → Unit → ℝ) (hs : ∀ z w, 0 < s z w)
    (hd : ∀ z, d z () / s z () = h) (hq0 : |q 0 ()| = r * s 0 ()) (hq1 : q 1 () = 0) :
    Tendsto (fun κ : ℝ => 1 / c * ∫ ξ,
        (lseMargin κ ![postMargin (d 0 ()) (s 0 ()) (q 0 ()) ξ,
            postMargin (d 1 ()) (s 1 ()) (q 1 ()) ξ] -
          lseMargin κ ![d 0 () / s 0 (), d 1 () / s 1 ()]) ∂stdN) atTop
      (𝓝 (lmaAcq c β d s q)) := by
  rw [(lma_tied hc hh0 hhβ hr0 hr1 d s q hs hd hq0 hq1).1, hq1]
  have h1 := (smooth_lse_tendsto hr0 hr1 (hs 0 ()) (hs 1 ()) (hd 0) (hd 1) hq0).const_mul (1 / c)
  have e : 1 / c * (h / 2 * (1 / Real.sqrt (1 - r ^ 2) - 1))
      = h / (2 * c) * (1 / Real.sqrt (1 - r ^ 2) - 1) := by
    field_simp
  rw [e] at h1
  exact h1

/-- **`thm:adaptive-smooth-cd` (a), the remark on the Taylor coefficient.**  The second-order
coefficient `(1/4)(h - 1/(2κ))` of `eq:smooth-lse-taylor` (`CloseMA.smooth_lse_taylor`)
converges to `LMA-CD-Joint`'s `h/4` as `κ → ∞`, and the constant of the `r⁴` remainder
converges to `h`. -/
theorem smooth_coeff_tendsto (h r : ℝ) :
    Tendsto (fun κ : ℝ => 1 / 4 * (h - 1 / (2 * κ)) * r ^ 2) atTop (𝓝 (h * r ^ 2 / 4)) ∧
    Tendsto (fun κ : ℝ => h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3)) atTop
      (𝓝 h) := by
  have t2 : Tendsto (fun κ : ℝ => 2 * κ) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have t1 : Tendsto (fun κ : ℝ => 8 * κ) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have t3 : Tendsto (fun κ : ℝ => 8 * κ ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop (by norm_num)
  constructor
  · have h1 := (((tendsto_const_nhds (x := h)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop t2)).const_mul (1 / 4)).mul_const (r ^ 2)
    have e : 1 / 4 * (h - 0) * r ^ 2 = h * r ^ 2 / 4 := by ring
    rw [e] at h1
    exact h1
  · have h1 := ((tendsto_const_nhds (x := h)).add
      ((tendsto_const_nhds (x := h ^ 2 + 2)).div_atTop t1)).add
      ((tendsto_const_nhds (x := h ^ 4 + 7)).div_atTop t3)
    simpa using h1

end SmoothLimits

end JointRootCert.FinalDF
