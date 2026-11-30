/-
`thm:joint-lower-bound`(a) for GENERAL observation laws (audit round 3, hard item 2 of
section 5: "a KL chain rule for adaptive censored transcripts").

Built on `GenKL.lean` (adaptive procedures `Proc`, chain rule `klDiv_law_le`, lower
semicontinuity `bklE_le_of_tendsto`, binary data processing `bklE_le_klDiv`) and on the already
proved pieces of the theorem in `NewGrow.lean` (`Ldelta`, `Ldelta_antitone`, `censored_pinsker`,
`occupancy_lp_bound`).  Everything is in `namespace JointRootCert.FinalJLB`.

## Model

* `Policy Vx X E Sd A` — a randomised hybrid policy: seed `s : Sd`, history `h : List E` of the
  replies received so far (most recent first); `query s h : Vx ⊕ X` is the next query
  (`inl v`: expand node `v`, a structural query; `inr x`: measure terminal `x`), `stop s h`,
  `dec s h : A` the answer returned on stopping.
* `Env Vx X E` — an instance `ω`: `reply v : E` the deterministic structural reply to the
  expansion of `v` (the instance's graph), `obs x : Measure E` an ARBITRARY probability law, the
  observation law of terminal `x`.  `Env.arm ω : Vx ⊕ X → Measure E` is the reply law of every
  query (`Measure.dirac (reply v)` for a structural query).
* `Policy.toProc π : GenKL.Proc (Vx ⊕ X) E Sd` — the actual interaction (no censoring flag; the
  queries are the arms and the instance is the environment `ω.arm`).
* `Policy.censProc π B` — the CENSORED interaction of the manuscript's proof: the same policy,
  HALTED at the first history at which it selects a query of the structural boundary `B`
  (before the differing reply is drawn).  The censoring is realised by halting at the boundary,
  not by the `cens`/`free` fields of `Proc` (`free` is only the padding after halting).
* `Earlier Pr Pr'` and `law_restrict_eq`, `law_stopEv_eq`, `expObs_le_of_earlier` — an
  earlier-stopped procedure has the same law as the original one on every event determined
  before it halts; this identifies the probabilities of the censored run with those of the
  actual run under the SAME instance.

## Results

* `censored_kl_proc` — `Proc`-level censored inequality for arbitrary laws (the general-law
  analogue of `NewGrow.censored_hybrid_kl`).
* `censored_hybrid_kl_general` — `eq:censored-hybrid-kl` for general laws and an arbitrary
  randomised `δ`-correct policy, with `h` and `N^pre` DERIVED from the policy.
* `expProb_cut`, `hitProb_le_sum`, `occupancy_feasible`, `joint_lower_bound_a`,
  `joint_lower_bound_a_ennreal`, `joint_lower_bound_a_newGrow` — the occupancy program
  `eq:joint-lower-bound` bounds the expected cost of every `δ`-correct policy.
* `klDiv_gaussianReal`, `censored_hybrid_kl_gaussian`, `censored_hybrid_kl_bernoulli`,
  `censored_hybrid_kl_real` — special cases.
* `certified_pays_full` — part (b), first sentence.
-/
import JointRootCert.GenKL
import JointRootCert.FinalGrow

namespace JointRootCert.FinalJLB

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Topology
open JointRootCert.GenKL JointRootCert.NewGrow
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ## 1. Earlier-stopped procedures: transfer of laws -/

section Transfer

variable {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E] {Sd : Type*} [MeasurableSpace Sd]

/-- `Pr'` is `Pr` stopped earlier: same pulls, censoring flags and environment-free kernels, and
`Pr'` stops wherever `Pr` stops. -/
structure Earlier (Pr Pr' : Proc ι E Sd) : Prop where
  next : ∀ s h, Pr'.next s h = Pr.next s h
  cens : ∀ s h, Pr'.cens s h = Pr.cens s h
  free : ∀ n, Pr'.free n = Pr.free n
  stop : ∀ s h, Pr.stop s h = true → Pr'.stop s h = true

lemma halted_of_stop (Pr : Proc ι E Sd) (s : Sd) :
    ∀ h : List E, Pr.stop s h = true → halted Pr s h = true
  | [] => fun hh => hh
  | y :: h => fun hh => by rw [halted, Bool.or_eq_true]; exact Or.inr hh

lemma Earlier.halted {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') (s : Sd) :
    ∀ h : List E, halted Pr s h = true → halted Pr' s h = true
  | [] => he.stop s []
  | y :: h => by
    rw [GenKL.halted, GenKL.halted, Bool.or_eq_true, Bool.or_eq_true]
    rintro (h1 | h1)
    · exact Or.inl (Earlier.halted he s h h1)
    · exact Or.inr (he.stop _ _ h1)

lemma hset_succ (Pr : Proc ι E Sd) (n : ℕ) :
    hset Pr (n + 1) = jtail n ⁻¹' (hset Pr n) ∪
      {p : Sd × (Fin (n + 1) → E) | Pr.stop p.1 (List.ofFn p.2) = true} := by
  ext p
  simp only [hset, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, jtail]
  rw [ofFn_tail n p.2, GenKL.halted, Bool.or_eq_true, ← ofFn_tail n p.2]

lemma Earlier.act_eq {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') (n : ℕ)
    (p : Sd × (Fin n → E)) (hp : p ∉ hset Pr' n) : act Pr' n p = act Pr n p := by
  have h1 : ¬ GenKL.halted Pr' p.1 (List.ofFn p.2) = true := hp
  have h2 : ¬ GenKL.halted Pr p.1 (List.ofFn p.2) = true := fun h => h1 (he.halted _ _ h)
  unfold act
  rw [he.next, he.cens]
  simp [h1, h2]

lemma Earlier.kern_eq {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') (P : ι → Measure E) (n : ℕ)
    (p : Sd × (Fin n → E)) (hp : p ∉ hset Pr' n) : kern Pr' P n p = kern Pr P n p := by
  show (act Pr' n p).elim (Pr'.free n p) P = (act Pr n p).elim (Pr.free n p) P
  rw [he.act_eq n p hp, he.free]

variable (ν : Measure Sd) [IsProbabilityMeasure ν]
  (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)]

lemma law_succ_inter {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') (n : ℕ)
    (hr : (law Pr ν P n).restrict (hset Pr' n)ᶜ = (law Pr' ν P n).restrict (hset Pr' n)ᶜ)
    {G : Set (Sd × (Fin (n + 1) → E))} (hG : MeasurableSet G) :
    law Pr ν P (n + 1) (jtail n ⁻¹' (hset Pr' n)ᶜ ∩ G) =
      law Pr' ν P (n + 1) (jtail n ⁻¹' (hset Pr' n)ᶜ ∩ G) := by
  have hC : MeasurableSet (hset Pr' n)ᶜ := (measurableSet_hset Pr' n).compl
  have hA : MeasurableSet (jtail n ⁻¹' (hset Pr' n)ᶜ ∩ G) := (measurable_jtail n hC).inter hG
  have key : ∀ R : Proc ι E Sd, law R ν P (n + 1) (jtail n ⁻¹' (hset Pr' n)ᶜ ∩ G) =
      ∫⁻ x in (hset Pr' n)ᶜ, ∫⁻ t, (jtail n ⁻¹' (hset Pr' n)ᶜ ∩ G).indicator 1 (jcons n (x, t))
        ∂(kern R P n x) ∂(law R ν P n) := by
    intro R
    rw [← lintegral_indicator_one hA,
      lintegral_law_succ R ν P n (measurable_one.indicator hA), ← lintegral_indicator hC]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ (hset Pr' n)ᶜ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have : ∀ t, (jtail n ⁻¹' (hset Pr' n)ᶜ ∩ G).indicator
          (1 : Sd × (Fin (n + 1) → E) → ℝ≥0∞) (jcons n (x, t)) = 0 :=
        fun t => Set.indicator_of_notMem (fun hmem => hx (by
          have := hmem.1
          rwa [Set.mem_preimage, jtail_jcons] at this)) _
      rw [lintegral_congr this]
      simp
  rw [key Pr, key Pr']
  have e : ∫⁻ x in (hset Pr' n)ᶜ, ∫⁻ t,
        (jtail n ⁻¹' (hset Pr' n)ᶜ ∩ G).indicator 1 (jcons n (x, t)) ∂(kern Pr P n x)
        ∂(law Pr ν P n) =
      ∫⁻ x in (hset Pr' n)ᶜ, ∫⁻ t,
        (jtail n ⁻¹' (hset Pr' n)ᶜ ∩ G).indicator 1 (jcons n (x, t)) ∂(kern Pr' P n x)
        ∂(law Pr ν P n) :=
    setLIntegral_congr_fun hC fun x hx => by
      show ∫⁻ t, _ ∂(kern Pr P n x) = ∫⁻ t, _ ∂(kern Pr' P n x)
      rw [he.kern_eq P n x hx]
  rw [e, hr]

/-- **Transfer, restricted form.**  Before the earlier-stopped procedure halts, the two
transcript laws coincide. -/
theorem law_restrict_eq {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') :
    ∀ n, (law Pr ν P n).restrict (hset Pr' n)ᶜ = (law Pr' ν P n).restrict (hset Pr' n)ᶜ
  | 0 => by
    have : law Pr' ν P 0 = law Pr ν P 0 := rfl
    rw [this]
  | n + 1 => by
    have ih := law_restrict_eq he n
    refine Measure.ext fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hsub : s ∩ (hset Pr' (n + 1))ᶜ =
        jtail n ⁻¹' (hset Pr' n)ᶜ ∩ (s ∩ (hset Pr' (n + 1))ᶜ) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun h3 => h2 ?_, h1, h2⟩
        rw [hset_succ]
        exact Or.inl h3
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, h2⟩
    rw [hsub]
    exact law_succ_inter ν P he n ih (hs.inter (measurableSet_hset Pr' (n + 1)).compl)

/-- Events contained in the not-yet-halted region of the earlier-stopped procedure have the same
probability under both procedures. -/
lemma law_eq_of_subset {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') (n : ℕ)
    {S : Set (Sd × (Fin n → E))} (hS : MeasurableSet S) (hsub : S ⊆ (hset Pr' n)ᶜ) :
    law Pr ν P n S = law Pr' ν P n S := by
  have h := congrArg (fun m : Measure (Sd × (Fin n → E)) => m S) (law_restrict_eq ν P he n)
  simp only [Measure.restrict_apply hS, Set.inter_eq_left.2 hsub] at h
  exact h

/-- **Transfer, stopped events.**  An event of the stopped run of the earlier-stopped procedure
has the same probability whether the transcript is generated by it or by the original
procedure. -/
theorem law_stopEv_eq {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') {D : Sd → List E → Prop}
    (hD : MeasPred D) :
    ∀ n, law Pr ν P n (stopEv Pr' D n) = law Pr' ν P n (stopEv Pr' D n) := by
  intro n
  induction n with
  | zero =>
    have : law Pr' ν P 0 = law Pr ν P 0 := rfl
    rw [this]
  | succ n ih =>
    have hm1 : MeasurableSet (jtail n ⁻¹' (stopEv Pr' D n)) :=
      measurable_jtail n (measurableSet_stopEv Pr' hD n)
    have hm2 : MeasurableSet ({p : Sd × (Fin (n + 1) → E) | Pr'.stop p.1 (List.ofFn p.2) = true} ∩
        {p : Sd × (Fin (n + 1) → E) | D p.1 (List.ofFn p.2)}) :=
      (Pr'.meas_stop (n + 1)).inter (hD (n + 1))
    have hdisj : Disjoint (jtail n ⁻¹' (stopEv Pr' D n))
        (jtail n ⁻¹' (hset Pr' n)ᶜ ∩
          ({p : Sd × (Fin (n + 1) → E) | Pr'.stop p.1 (List.ofFn p.2) = true} ∩
            {p : Sd × (Fin (n + 1) → E) | D p.1 (List.ofFn p.2)})) := by
      rw [Set.disjoint_left]
      rintro p h1 ⟨h2, _⟩
      exact h2 (stoppedWith_halted Pr' D _ _ h1)
    have hm3 := (measurable_jtail n (measurableSet_hset Pr' n).compl).inter hm2
    have e : stopEv Pr' D (n + 1) = jtail n ⁻¹' (stopEv Pr' D n) ∪
        (jtail n ⁻¹' (hset Pr' n)ᶜ ∩
          ({p : Sd × (Fin (n + 1) → E) | Pr'.stop p.1 (List.ofFn p.2) = true} ∩
            {p : Sd × (Fin (n + 1) → E) | D p.1 (List.ofFn p.2)})) := by
      rw [stopEv_succ, Set.inter_assoc]
      rfl
    have h1 : ∀ R : Proc ι E Sd, law R ν P (n + 1) (jtail n ⁻¹' stopEv Pr' D n) =
        law R ν P n (stopEv Pr' D n) := fun R => by
      rw [← Measure.map_apply (measurable_jtail n) (measurableSet_stopEv Pr' hD n), law_map_jtail]
    rw [e, measure_union hdisj hm3, measure_union hdisj hm3,
      law_succ_inter ν P he n (law_restrict_eq ν P he n) hm2, h1 Pr, h1 Pr', ih]

lemma Earlier.obsSet_subset {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') (n : ℕ) (i : ι) :
    obsSet Pr' n i ⊆ obsSet Pr n i := by
  intro p hp
  have h := (mem_obsSet_iff Pr' n i p).1 hp
  have hnh : p ∉ hset Pr' n := by
    intro hh
    have : GenKL.halted Pr' p.1 (List.ofFn p.2) = true := hh
    rw [h.1] at this
    exact absurd this (by simp)
  show act Pr n p = some i
  rw [← he.act_eq n p hnh]
  exact hp

/-- The earlier-stopped procedure observes each arm no more often (in expectation). -/
theorem expObs_le_of_earlier {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') (n : ℕ) (i : ι) :
    expObs Pr' ν P n i ≤ expObs Pr ν P n i := by
  refine Finset.sum_le_sum fun m _ => ?_
  have hsub : obsSet Pr' m i ⊆ (hset Pr' m)ᶜ := by
    intro p hp hh
    have h := (mem_obsSet_iff Pr' m i p).1 hp
    have : GenKL.halted Pr' p.1 (List.ofFn p.2) = true := hh
    rw [h.1] at this
    exact absurd this (by simp)
  rw [← law_eq_of_subset ν P he m (measurableSet_obsSet Pr' m i) hsub]
  exact measure_mono (he.obsSet_subset m i)

theorem expObsInf_le_of_earlier {Pr Pr' : Proc ι E Sd} (he : Earlier Pr Pr') (i : ι) :
    expObsInf Pr' ν P i ≤ expObsInf Pr ν P i :=
  iSup_mono fun n => expObs_le_of_earlier ν P he n i

end Transfer

/-! ## 2. The censored inequality at the level of a procedure -/

section ProcLevel

variable {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E] {Sd : Type*} [MeasurableSpace Sd]

/-- `L_δ(h) ≤ kl(p, q)` whenever `p ≥ 1 - δ - h` and `q ≤ δ` (`δ < 1/2`, `h ≥ 0`), in `[0, ∞]`. -/
theorem ofReal_Ldelta_le_bklE {δ h p q : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hp : 1 - δ - h ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ δ) :
    ENNReal.ofReal (Ldelta δ h) ≤ bklE p q := by
  by_cases c : h < 1 - 2 * δ
  · have e : Ldelta δ h = bkl (1 - δ - h) δ := by simp only [Ldelta, c, ↓reduceIte]
    rw [e]
    calc ENNReal.ofReal (bkl (1 - δ - h) δ) = bklE (1 - δ - h) δ :=
          (bklE_eq_ofReal hδ0 (by linarith)).symm
      _ ≤ bklE (1 - δ - h) q := bklE_anti_left hq0 hq (by linarith) (by linarith)
      _ ≤ bklE p q := bklE_mono_left hq0 (by linarith) hp hp1
  · have e : Ldelta δ h = 0 := by simp only [Ldelta, c, ↓reduceIte]
    rw [e]; simp

variable (Pr : Proc ι E Sd) (ν : Measure Sd) [IsProbabilityMeasure ν]
  (P Q : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

/-- **Censored KL inequality for a procedure, arbitrary observation laws** (the general-law
form of `NewGrow.censored_hybrid_kl`, which is stated for Bernoulli tapes and an `RSampler`).
`Pr` is the censored procedure and `D` an event of its stopped run with probability at least
`1 - δ - h` under `P` and at most `δ` under `Q`.  Then

`L_δ(h) ≤ sup_T KL(law_P T ‖ law_Q T) ≤ ∑ᵢ E_P[N_i^obs(τ)] · KL(Pᵢ ‖ Qᵢ)`

in `[0, ∞]` (Mathlib's `klDiv`; no absolute continuity, integrability or finiteness of the
expected sample size is assumed). -/
theorem censored_kl_proc {D : Sd → List E → Prop} (hD : MeasPred D) {δ h : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2) (hp : 1 - δ - h ≤ (probStop Pr ν P D).toReal)
    (hq : (probStop Pr ν Q D).toReal ≤ δ) :
    ENNReal.ofReal (Ldelta δ h) ≤ ⨆ n, klDiv (law Pr ν P n) (law Pr ν Q n) ∧
    (⨆ n, klDiv (law Pr ν P n) (law Pr ν Q n)) ≤ ∑ i, expObsInf Pr ν P i * klDiv (P i) (Q i) := by
  constructor
  · have hp1 : (probStop Pr ν P D).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (probStop_le_one Pr ν P D)
      simpa using this
    refine (ofReal_Ldelta_le_bklE hδ0 hδ hp hp1 ENNReal.toReal_nonneg hq).trans ?_
    refine bklE_le_of_tendsto (tendsto_probStop_real Pr ν P hD) (tendsto_probStop_real Pr ν Q hD)
      (fun n => ⟨measureReal_nonneg, measureReal_le_one⟩)
      (fun n => ⟨measureReal_nonneg, measureReal_le_one⟩) fun n => ?_
    exact (bklE_le_klDiv _ _ (measurableSet_stopEv Pr hD n)).trans
      (le_iSup (fun n => klDiv (law Pr ν P n) (law Pr ν Q n)) n)
  · refine iSup_le fun n => (klDiv_law_le Pr ν P Q n).trans (Finset.sum_le_sum fun i _ => ?_)
    gcongr
    exact expObs_le_expObsInf Pr ν P n i

end ProcLevel

/-! ## 3. The hybrid structural / statistical protocol -/

section Counts

variable {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E] {Sd : Type*} [MeasurableSpace Sd]

lemma cntPull_le_cons (Pr : Proc ι E Sd) (i : ι) (s : Sd) (y : E) (h : List E) :
    cntPull Pr i s h ≤ cntPull Pr i s (y :: h) := by
  rw [cntPull]; exact Nat.le_add_right _ _

lemma cntPull_pos_cons (Pr : Proc ι E Sd) (i : ι) (s : Sd) (y : E) (h : List E)
    (hh : halted Pr s h = false) (hn : Pr.next s h = i) : 0 < cntPull Pr i s (y :: h) := by
  rw [cntPull, ite_eq_left ⟨hh, hn⟩]; exact Nat.succ_pos _

lemma measurable_cntPull (Pr : Proc ι E Sd) (ν : Measure Sd) [IsProbabilityMeasure ν]
    (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] (i : ι) (n : ℕ) :
    Measurable fun p : Sd × (Fin n → E) => (cntPull Pr i p.1 (List.ofFn p.2) : ℝ≥0∞) :=
  (lintegral_count Pr ν P (fun n => pullSet Pr n i) (fun n => measurableSet_pullSet Pr n i)
    (fun n p => (cntPull Pr i p.1 (List.ofFn p.2) : ℝ≥0∞)) (fun p => by simp [cntPull])
    (fun n p => cntPull_step Pr i n p) n).1

end Counts

section Hybrid

open scoped Classical

variable {Vx X : Type*} [Fintype Vx] [Fintype X] {E : Type*} [MeasurableSpace E]
  {Sd : Type*} [MeasurableSpace Sd] {A : Type*}

/-- A **randomised hybrid policy**.  `Sd` is the space of the private randomness, a history is
the list of the replies received so far (most recent first).  After the history `h` the policy
with seed `s` either stops (`stop s h`) and returns `dec s h`, or issues `query s h`:
`Sum.inl v` expands the node `v` (structural query), `Sum.inr x` measures the materialised
terminal `x`.  `pad` is the symbol written on the transcript after stopping.  The three maps are
jointly measurable in the seed and the history of each length. -/
structure Policy (Vx X E Sd A : Type*) [MeasurableSpace E] [MeasurableSpace Sd] where
  /-- the next query -/
  query : Sd → List E → Vx ⊕ X
  /-- whether to stop -/
  stop : Sd → List E → Bool
  /-- the answer returned on stopping -/
  dec : Sd → List E → A
  /-- padding symbol after stopping -/
  pad : E
  meas_query : ∀ (k : ℕ) (q : Vx ⊕ X),
    MeasurableSet {p : Sd × (Fin k → E) | query p.1 (List.ofFn p.2) = q}
  meas_stop : ∀ k : ℕ, MeasurableSet {p : Sd × (Fin k → E) | stop p.1 (List.ofFn p.2) = true}
  meas_dec : ∀ (k : ℕ) (a : A),
    MeasurableSet {p : Sd × (Fin k → E) | dec p.1 (List.ofFn p.2) = a}

/-- An **instance** `ω = (G, θ)` as the policy sees it: the deterministic reply `reply v` to the
expansion of `v` (the children / envelopes revealed, a function of the instance's graph) and the
observation law `obs x` of each terminal, an ARBITRARY probability measure on the reply space. -/
structure Env (Vx X E : Type*) [MeasurableSpace E] where
  /-- deterministic structural reply -/
  reply : Vx → E
  /-- observation law of a terminal -/
  obs : X → Measure E
  prob : ∀ x, IsProbabilityMeasure (obs x)

attribute [instance] Env.prob

/-- The reply law of every query: a Dirac mass for a structural query, the observation law for a
measurement. -/
def Env.arm (ω : Env Vx X E) : Vx ⊕ X → Measure E :=
  Sum.elim (fun v => Measure.dirac (ω.reply v)) ω.obs

instance Env.arm_prob (ω : Env Vx X E) (i : Vx ⊕ X) : IsProbabilityMeasure (ω.arm i) := by
  cases i with
  | inl v => show IsProbabilityMeasure (Measure.dirac (ω.reply v)); infer_instance
  | inr x => show IsProbabilityMeasure (ω.obs x); infer_instance

/-- The actual interaction of the policy with an instance, as a `GenKL.Proc`: the queries are the
arms, nothing is censored, and the instance enters as the environment `ω.arm`. -/
def Policy.toProc (π : Policy Vx X E Sd A) : Proc (Vx ⊕ X) E Sd where
  next := π.query
  stop := π.stop
  cens := fun _ _ => false
  free := fun _ => Kernel.const _ (Measure.dirac π.pad)
  free_markov := fun _ => inferInstance
  meas_next := π.meas_query
  meas_stop := π.meas_stop
  meas_cens := fun _ => by simp

/-- Is the query an expansion of a node of the structural boundary `B`? -/
def isB (B : Finset Vx) (q : Vx ⊕ X) : Bool :=
  Sum.elim (fun v => decide (v ∈ B)) (fun _ => false) q

/-- The **censored interaction**: the same policy, halted at the first history at which it
selects a query of the structural boundary `B` (before the reply to that query is drawn). -/
def Policy.censProc (π : Policy Vx X E Sd A) (B : Finset Vx) : Proc (Vx ⊕ X) E Sd where
  next := π.query
  stop := fun s h => π.stop s h || isB B (π.query s h)
  cens := fun _ _ => false
  free := fun _ => Kernel.const _ (Measure.dirac π.pad)
  free_markov := fun _ => inferInstance
  meas_next := π.meas_query
  meas_stop := fun k => by
    have h1 : MeasurableSet
        {p : Sd × (Fin k → E) | isB B (π.query p.1 (List.ofFn p.2)) = true} :=
      (Rand.measurable_comp_of_fibers (π.meas_query k) (isB B)) (measurableSet_singleton true)
    have : {p : Sd × (Fin k → E) |
        (π.stop p.1 (List.ofFn p.2) || isB B (π.query p.1 (List.ofFn p.2))) = true} =
        {p : Sd × (Fin k → E) | π.stop p.1 (List.ofFn p.2) = true} ∪
          {p : Sd × (Fin k → E) | isB B (π.query p.1 (List.ofFn p.2)) = true} := by
      ext p; simp
    rw [this]
    exact (π.meas_stop k).union h1
  meas_cens := fun _ => by simp

variable (π : Policy Vx X E Sd A) (B : Finset Vx)

lemma earlier_cens : Earlier π.toProc (π.censProc B) where
  next := fun _ _ => rfl
  cens := fun _ _ => rfl
  free := fun _ => rfl
  stop := fun s h hh => by
    show (π.stop s h || isB B (π.query s h)) = true
    rw [show π.stop s h = true from hh]; rfl

lemma cens_stop_cases (s : Sd) (h : List E) (hh : (π.censProc B).stop s h = true) :
    π.stop s h = true ∨ ∃ v ∈ B, π.query s h = Sum.inl v := by
  have hh' : (π.stop s h || isB B (π.query s h)) = true := hh
  rw [Bool.or_eq_true] at hh'
  rcases hh' with h1 | h1
  · exact Or.inl h1
  · right
    cases hq : π.query s h with
    | inl v =>
      rw [hq] at h1
      exact ⟨v, of_decide_eq_true h1, rfl⟩
    | inr x =>
      rw [hq] at h1
      exact absurd h1 (by simp [isB])

lemma cens_stop_hit (s : Sd) (h : List E) (hh : (π.censProc B).stop s h = true) :
    halted π.toProc s h = true ∨
      ∃ v ∈ B, ∀ y, 0 < cntPull π.toProc (Sum.inl v) s (y :: h) := by
  rcases cens_stop_cases π B s h hh with h1 | ⟨v, hv, hq⟩
  · exact Or.inl (halted_of_stop π.toProc s h h1)
  · by_cases hp : halted π.toProc s h = true
    · exact Or.inl hp
    · exact Or.inr ⟨v, hv, fun y => cntPull_pos_cons _ _ _ _ _ (by simpa using hp) hq⟩

/-- If the censored interaction has halted, then the policy has stopped or has selected a
boundary query before stopping. -/
lemma halted_cens_cases (s : Sd) : ∀ h : List E, halted (π.censProc B) s h = true →
    halted π.toProc s h = true ∨ ∃ v ∈ B, ∀ y, 0 < cntPull π.toProc (Sum.inl v) s (y :: h)
  | [] => fun hh => cens_stop_hit π B s [] hh
  | z :: h => fun hh => by
    rw [halted, Bool.or_eq_true] at hh
    rcases hh with h1 | h1
    · rcases halted_cens_cases s h h1 with h2 | ⟨v, hv, hc⟩
      · left
        rw [halted, Bool.or_eq_true]
        exact Or.inl h2
      · exact Or.inr ⟨v, hv, fun y => lt_of_lt_of_le (hc z) (cntPull_le_cons _ _ _ _ _)⟩
    · exact cens_stop_hit π B s (z :: h) h1

/-- "stopped (not censored) and returned `a`": the transcript event `E` of the manuscript's
proof, as a predicate at the halting history of the censored interaction. -/
def okPred (a : A) : Sd → List E → Prop := fun s h => π.stop s h = true ∧ π.dec s h = a

/-- "returned `a`" as a predicate at the stopping history. -/
def outPred (a : A) : Sd → List E → Prop := fun s h => π.dec s h = a

lemma measPred_out (a : A) : MeasPred (outPred π a) := fun k => π.meas_dec k a

lemma measPred_ok (a : A) : MeasPred (okPred π a) := fun k =>
  (π.meas_stop k).inter (π.meas_dec k a)

lemma stoppedWith_of_cens (a : A) (s : Sd) : ∀ h : List E,
    stoppedWith (π.censProc B) (okPred π a) s h → stoppedWith π.toProc (outPred π a) s h
  | [] => fun hh => ⟨hh.2.1, hh.2.2⟩
  | y :: h => fun hh => by
    rcases hh with hh | hh
    · exact Or.inl (stoppedWith_of_cens a s h hh)
    · refine Or.inr ⟨?_, hh.2.2.1, hh.2.2.2⟩
      by_contra hc
      have := (earlier_cens π B).halted s h (by simpa using hc)
      rw [hh.1] at this
      exact absurd this (by simp)

lemma stoppedWith_cens_or_hit (a : A) (s : Sd) : ∀ h : List E,
    stoppedWith π.toProc (outPred π a) s h →
      stoppedWith (π.censProc B) (okPred π a) s h ∨
        ∃ v ∈ B, 0 < cntPull π.toProc (Sum.inl v) s h
  | [] => fun hh => Or.inl ⟨(earlier_cens π B).stop s [] hh.1, hh.1, hh.2⟩
  | y :: h => fun hh => by
    rcases hh with hh | hh
    · rcases stoppedWith_cens_or_hit a s h hh with h1 | ⟨v, hv, hc⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨v, hv, lt_of_lt_of_le hc (cntPull_le_cons _ _ _ _ _)⟩
    · by_cases hc : halted (π.censProc B) s h = true
      · rcases halted_cens_cases π B s h hc with h1 | ⟨v, hv, h2⟩
        · rw [hh.1] at h1
          exact absurd h1 (by simp)
        · exact Or.inr ⟨v, hv, h2 y⟩
      · exact Or.inl (Or.inr ⟨by simpa using hc, (earlier_cens π B).stop s _ hh.2.1,
          hh.2.1, hh.2.2⟩)

/-! ### Occupancies of the actual run -/

/-- Horizon-`n` event "the node `v` has been expanded before stopping, within `n` rounds". -/
def expSet (v : Vx) (n : ℕ) : Set (Sd × (Fin n → E)) :=
  {p | 0 < cntPull π.toProc (Sum.inl v) p.1 (List.ofFn p.2)}

/-- Horizon-`n` event "a query of the boundary `B` has been selected before stopping". -/
def hitSet (n : ℕ) : Set (Sd × (Fin n → E)) := ⋃ v ∈ B, expSet π v n

lemma measurableSet_expSet (ν : Measure Sd) [IsProbabilityMeasure ν] (ω : Env Vx X E) (v : Vx)
    (n : ℕ) : MeasurableSet (expSet π v n) := by
  have hm := measurable_cntPull π.toProc ν ω.arm (Sum.inl v) n
  have e : expSet π v n =
      {p | (0 : ℝ≥0∞) < (cntPull π.toProc (Sum.inl v) p.1 (List.ofFn p.2) : ℝ≥0∞)} := by
    ext p; simp [expSet]
  rw [e]
  exact measurableSet_lt measurable_const hm

end Hybrid

/-- `e_v = P_ω(v expanded before τ)`: the nondecreasing limit over the horizons. -/
def expProb {Vx X E Sd A : Type*} [Fintype Vx] [Fintype X] [MeasurableSpace E]
    [MeasurableSpace Sd] (π : Policy Vx X E Sd A) (ν : Measure Sd) (ω : Env Vx X E) (v : Vx) :
    ℝ≥0∞ := ⨆ n, law π.toProc ν ω.arm n (expSet π v n)

/-- `h_B = P_ω(H_B)`: probability that the policy selects a query of `B` before stopping. -/
def hitProb {Vx X E Sd A : Type*} [Fintype Vx] [Fintype X] [MeasurableSpace E]
    [MeasurableSpace Sd] (π : Policy Vx X E Sd A) (ν : Measure Sd) (ω : Env Vx X E)
    (B : Finset Vx) : ℝ≥0∞ := ⨆ n, law π.toProc ν ω.arm n (hitSet π B n)

/-- `n_x = E_ω[N_x] ∈ [0, ∞]`: expected number of measurements of `x` before stopping. -/
def measCount {Vx X E Sd A : Type*} [Fintype Vx] [Fintype X] [MeasurableSpace E]
    [MeasurableSpace Sd] (π : Policy Vx X E Sd A) (ν : Measure Sd) (ω : Env Vx X E) (x : X) :
    ℝ≥0∞ := expPullInf π.toProc ν ω.arm (Sum.inr x)

/-- `E_ω[N_x^pre] ∈ [0, ∞]`: expected number of measurements of `x` before stopping and before
the first selection of a boundary query. -/
def preCount {Vx X E Sd A : Type*} [Fintype Vx] [Fintype X] [MeasurableSpace E]
    [MeasurableSpace Sd] (π : Policy Vx X E Sd A) (ν : Measure Sd) (ω : Env Vx X E)
    (B : Finset Vx) (x : X) : ℝ≥0∞ := expObsInf (π.censProc B) ν ω.arm (Sum.inr x)

/-- `K_{ω'} = ∑ₓ E_ω[N_x^pre] · KL(P_{ω,x} ‖ P_{ω',x}) ∈ [0, ∞]`. -/
def Kpre {Vx X E Sd A : Type*} [Fintype Vx] [Fintype X] [MeasurableSpace E]
    [MeasurableSpace Sd] (π : Policy Vx X E Sd A) (ν : Measure Sd) (ω ω' : Env Vx X E)
    (B : Finset Vx) : ℝ≥0∞ := ∑ x, preCount π ν ω B x * klDiv (ω.obs x) (ω'.obs x)

/-- `P_ω(τ < ∞, the policy returns a)`. -/
def probOut {Vx X E Sd A : Type*} [Fintype Vx] [Fintype X] [MeasurableSpace E]
    [MeasurableSpace Sd] (π : Policy Vx X E Sd A) (ν : Measure Sd) (ω : Env Vx X E) (a : A) :
    ℝ≥0∞ := probStop π.toProc ν ω.arm (outPred π a)

section Main

open scoped Classical

variable {Vx X : Type*} [Fintype Vx] [Fintype X] {E : Type*} [MeasurableSpace E]
  {Sd : Type*} [MeasurableSpace Sd] {A : Type*}
  (π : Policy Vx X E Sd A) (ν : Measure Sd) [IsProbabilityMeasure ν] (ω ω' : Env Vx X E)
  (B : Finset Vx)

lemma expProb_le_one (v : Vx) : expProb π ν ω v ≤ 1 := iSup_le fun _ => prob_le_one

lemma expProb_ne_top (v : Vx) : expProb π ν ω v ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (expProb_le_one π ν ω v)

lemma hitProb_le_one : hitProb π ν ω B ≤ 1 := iSup_le fun _ => prob_le_one

lemma hitProb_ne_top : hitProb π ν ω B ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hitProb_le_one π ν ω B)

/-- Union bound `h_B ≤ ∑_{v ∈ B} e_v`. -/
theorem hitProb_le_sum : hitProb π ν ω B ≤ ∑ v ∈ B, expProb π ν ω v :=
  iSup_le fun n => (measure_biUnion_finset_le B _).trans
    (Finset.sum_le_sum fun v _ => le_iSup (fun n => law π.toProc ν ω.arm n (expSet π v n)) n)

lemma probStop_cens_le (a : A) :
    probStop (π.censProc B) ν ω.arm (okPred π a) ≤ probOut π ν ω a :=
  iSup_mono fun n => by
    rw [← law_stopEv_eq ν ω.arm (earlier_cens π B) (measPred_ok π a) n]
    exact measure_mono fun p hp => stoppedWith_of_cens π B a p.1 _ hp

lemma probOut_le_cens_add (a : A) :
    probOut π ν ω a ≤ probStop (π.censProc B) ν ω.arm (okPred π a) + hitProb π ν ω B := by
  refine iSup_le fun n => ?_
  have hsub : stopEv π.toProc (outPred π a) n ⊆
      stopEv (π.censProc B) (okPred π a) n ∪ hitSet π B n := by
    intro p hp
    rcases stoppedWith_cens_or_hit π B a p.1 _ hp with h1 | ⟨v, hv, hc⟩
    · exact Or.inl h1
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨v, hv, hc⟩)
  calc law π.toProc ν ω.arm n (stopEv π.toProc (outPred π a) n)
      ≤ law π.toProc ν ω.arm n (stopEv (π.censProc B) (okPred π a) n ∪ hitSet π B n) :=
        measure_mono hsub
    _ ≤ law π.toProc ν ω.arm n (stopEv (π.censProc B) (okPred π a) n) +
          law π.toProc ν ω.arm n (hitSet π B n) := measure_union_le _ _
    _ = law (π.censProc B) ν ω.arm n (stopEv (π.censProc B) (okPred π a) n) +
          law π.toProc ν ω.arm n (hitSet π B n) := by
        rw [law_stopEv_eq ν ω.arm (earlier_cens π B) (measPred_ok π a) n]
    _ ≤ _ := add_le_add (le_probStop _ _ _ _ n)
        (le_iSup (fun n => law π.toProc ν ω.arm n (hitSet π B n)) n)

/-- The censored interaction never observes the reply to a boundary query. -/
lemma expObsInf_cens_boundary (v : Vx) (hv : v ∈ B) :
    expObsInf (π.censProc B) ν ω.arm (Sum.inl v) = 0 := by
  have hempty : ∀ m, obsSet (π.censProc B) m (Sum.inl v) = ∅ := by
    intro m
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    have h := (mem_obsSet_iff (π.censProc B) m (Sum.inl v) p).1 hp
    have hq : π.query p.1 (List.ofFn p.2) = Sum.inl v := h.2.2
    have hs : (π.censProc B).stop p.1 (List.ofFn p.2) = true := by
      show (π.stop p.1 (List.ofFn p.2) || isB B (π.query p.1 (List.ofFn p.2))) = true
      rw [hq]
      simp [isB, hv]
    have := halted_of_stop (π.censProc B) p.1 _ hs
    rw [h.1] at this
    exact absurd this (by simp)
  simp [expObsInf, expObs, hempty]

/-- Only the measurements contribute to the information of the censored interaction: structural
replies outside the boundary are identical, and boundary replies are never observed. -/
lemma sum_arm_eq (hB : ∀ v, v ∉ B → ω.reply v = ω'.reply v) :
    ∑ i, expObsInf (π.censProc B) ν ω.arm i * klDiv (ω.arm i) (ω'.arm i) = Kpre π ν ω ω' B := by
  rw [Fintype.sum_sum_type]
  have h0 : ∀ v, expObsInf (π.censProc B) ν ω.arm (Sum.inl v) *
      klDiv (ω.arm (Sum.inl v)) (ω'.arm (Sum.inl v)) = 0 := by
    intro v
    by_cases hv : v ∈ B
    · rw [expObsInf_cens_boundary π ν ω B v hv, zero_mul]
    · have : ω'.arm (Sum.inl v) = ω.arm (Sum.inl v) := by
        show Measure.dirac (ω'.reply v) = Measure.dirac (ω.reply v)
        rw [hB v hv]
      rw [this, klDiv_self, mul_zero]
  simp only [h0, Finset.sum_const_zero, zero_add]
  rfl

/-- **Theorem `thm:joint-lower-bound`(a), `eq:censored-hybrid-kl`, general observation laws.**

`π` is an arbitrary randomised hybrid policy, `ω` the true instance and `ω'` an alternative;
`B` is a structural boundary: the deterministic structural replies of `ω` and `ω'` agree outside
`B` (`hB`).  The observation laws `ω.obs x`, `ω'.obs x` are arbitrary probability measures.
`δ`-correctness enters through `hcorr` (`P_ω(τ < ∞, output a*) ≥ 1 - δ`) and `hcorr'`
(`P_{ω'}(τ < ∞, output a*) ≤ δ`, as `a*` is not `ε`-optimal in `ω'`).  With
`h = P_ω(π selects a query of B before stopping)` (`hitProb`),
`K = ∑ₓ E_ω[N_x^pre] KL(P_{ω,x} ‖ P_{ω',x})` (`Kpre`, in `[0, ∞]`, Mathlib's `klDiv`) and
`Q_T`, `Q_T'` the laws of the censored transcript truncated at `T`:

1. `L_δ(h) ≤ sup_T KL(Q_T ‖ Q_T')`  (binary data processing and `T → ∞`);
2. `sup_T KL(Q_T ‖ Q_T') ≤ K`  (chain rule; the manuscript writes an equality, of which only
   this direction is used);
3. `K ≤ ∑ₓ E_ω[N_x] KL(P_{ω,x} ‖ P_{ω',x})`  (`N^pre ≤ N`);
4. `h + √(K/2) ≥ 1 - 2δ`  (for every finite real bound `K` of `Kpre`; trivial if `Kpre = ∞`).

In particular `K ≥ L_δ(h)`.  No absolute continuity, integrability, or finiteness of the
expected sample size is assumed; the events `E` (probability `≥ 1 - δ - h` under `ω`, `≤ δ`
under `ω'`) of `NewGrow.censored_hybrid_kl` are derived here from the policy via the transfer
theorem `law_stopEv_eq`. -/
theorem censored_hybrid_kl_general (hB : ∀ v, v ∉ B → ω.reply v = ω'.reply v) (astar : A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hcorr : 1 - δ ≤ (probOut π ν ω astar).toReal)
    (hcorr' : (probOut π ν ω' astar).toReal ≤ δ) :
    ENNReal.ofReal (Ldelta δ (hitProb π ν ω B).toReal) ≤
        ⨆ n, klDiv (law (π.censProc B) ν ω.arm n) (law (π.censProc B) ν ω'.arm n) ∧
    (⨆ n, klDiv (law (π.censProc B) ν ω.arm n) (law (π.censProc B) ν ω'.arm n)) ≤
        Kpre π ν ω ω' B ∧
    Kpre π ν ω ω' B ≤ ∑ x, measCount π ν ω x * klDiv (ω.obs x) (ω'.obs x) ∧
    ∀ K : ℝ, 0 ≤ K → Kpre π ν ω ω' B ≤ ENNReal.ofReal K →
      1 - 2 * δ ≤ (hitProb π ν ω B).toReal + Real.sqrt (K / 2) := by
  have hpne := probStop_ne_top (π.censProc B) ν ω.arm (okPred π astar)
  have hp : 1 - δ - (hitProb π ν ω B).toReal ≤
      (probStop (π.censProc B) ν ω.arm (okPred π astar)).toReal := by
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hpne, hitProb_ne_top π ν ω B⟩) (probOut_le_cens_add π ν ω B astar)
    rw [ENNReal.toReal_add hpne (hitProb_ne_top π ν ω B)] at h2
    linarith
  have hq : (probStop (π.censProc B) ν ω'.arm (okPred π astar)).toReal ≤ δ :=
    (ENNReal.toReal_mono (probStop_ne_top _ _ _ _) (probStop_cens_le π ν ω' B astar)).trans hcorr'
  obtain ⟨c1, c2⟩ := censored_kl_proc (π.censProc B) ν ω.arm ω'.arm (measPred_ok π astar)
    hδ0 hδ hp hq
  rw [sum_arm_eq π ν ω ω' B hB] at c2
  refine ⟨c1, c2, Finset.sum_le_sum fun x _ => ?_, fun K hK hle => ?_⟩
  · gcongr
    exact (expObsInf_le_of_earlier ν ω.arm (earlier_cens π B) _).trans
      (expObsInf_le_expPullInf _ _ _ _)
  · have : Ldelta δ (hitProb π ν ω B).toReal ≤ K :=
      (ENNReal.ofReal_le_ofReal_iff hK).1 (c1.trans (c2.trans hle))
    exact censored_pinsker hδ0 hδ ENNReal.toReal_nonneg this

/-! ### `δ`-correctness on a class -/

/-- `δ`-correctness at the instance `ω`, whose set of `ε`-optimal answers is `Opt`:
`P_ω(τ < ∞ and the answer is in Opt) ≥ 1 - δ`. -/
def CorrectAt (δ : ℝ) (Opt : Set A) : Prop :=
  1 - δ ≤ (probStop π.toProc ν ω.arm (fun s h => π.dec s h ∈ Opt)).toReal

lemma probOut_ge_of_correctAt {δ : ℝ} {astar : A} (h : CorrectAt π ν ω δ {astar}) :
    1 - δ ≤ (probOut π ν ω astar).toReal := h

lemma probOut_le_of_correctAt [Countable A] {δ : ℝ} {Opt : Set A} {astar : A}
    (h : CorrectAt π ν ω δ Opt) (hns : astar ∉ Opt) : (probOut π ν ω astar).toReal ≤ δ := by
  have hadd := probStop_add_le_one π.toProc ν ω.arm (measPred_out π astar)
    (measPred_dec π.meas_dec (fun a => a ∈ Opt))
    (fun s h h1 h2 => hns (by
      have h1' : π.dec s h = astar := h1
      rw [← h1']; exact h2))
  have h3 := ENNReal.toReal_mono ENNReal.one_ne_top hadd
  rw [ENNReal.toReal_add (probStop_ne_top _ _ _ _) (probStop_ne_top _ _ _ _),
    ENNReal.toReal_one] at h3
  unfold CorrectAt at h
  unfold probOut
  linarith

/-! ### Cut constraints -/

/-- **Ancestor-cut accessibility.**  `(v, C) ∈ cuts` means that `C` is a cut for `v`: under the
instance `ω`, almost surely the policy cannot have expanded `v` without having expanded some
node of `C` (this is what a cut is; `respectsCuts_of_pathwise` gives the pathwise form). -/
def RespectsCuts (cuts : Set (Vx × Finset Vx)) : Prop :=
  ∀ c ∈ cuts, ∀ n, ∀ᵐ p ∂(law π.toProc ν ω.arm n),
    p ∈ expSet π c.1 n → p ∈ ⋃ u ∈ c.2, expSet π u n

/-- Pathwise sufficient condition: the policy only issues legal expansions, i.e. it expands `v`
only after some node of each cut of `v` has been expanded. -/
theorem respectsCuts_of_pathwise (cuts : Set (Vx × Finset Vx))
    (hpath : ∀ c ∈ cuts, ∀ s h, halted π.toProc s h = false → π.query s h = Sum.inl c.1 →
      ∃ u ∈ c.2, 0 < cntPull π.toProc (Sum.inl u) s h) : RespectsCuts π ν ω cuts := by
  intro c hc n
  have aux : ∀ (s : Sd) (h : List E), 0 < cntPull π.toProc (Sum.inl c.1) s h →
      ∃ u ∈ c.2, 0 < cntPull π.toProc (Sum.inl u) s h := by
    intro s h
    induction h with
    | nil => intro h0; exact absurd h0 (by simp [cntPull])
    | cons y h ih =>
      intro h0
      by_cases hq : halted π.toProc s h = false ∧ π.toProc.next s h = Sum.inl c.1
      · obtain ⟨u, hu, hpos⟩ := hpath c hc s h hq.1 hq.2
        exact ⟨u, hu, lt_of_lt_of_le hpos (cntPull_le_cons _ _ _ _ _)⟩
      · rw [cntPull, ite_eq_right_of_eq_false _ _ (eq_false hq), add_zero] at h0
        obtain ⟨u, hu, hpos⟩ := ih h0
        exact ⟨u, hu, lt_of_lt_of_le hpos (cntPull_le_cons _ _ _ _ _)⟩
  refine Eventually.of_forall fun p hp => Set.mem_iUnion₂.2 ?_
  obtain ⟨u, hu, hpos⟩ := aux p.1 _ hp
  exact ⟨u, hu, hpos⟩

/-- The cut constraints hold for the actual expansion probabilities:
`e_v ≤ ∑_{u ∈ C} e_u`. -/
theorem expProb_cut {cuts : Set (Vx × Finset Vx)} (hcuts : RespectsCuts π ν ω cuts)
    (c : Vx × Finset Vx) (hc : c ∈ cuts) : expProb π ν ω c.1 ≤ ∑ u ∈ c.2, expProb π ν ω u :=
  iSup_le fun n => (measure_mono_ae (hcuts c hc n)).trans
    ((measure_biUnion_finset_le c.2 _).trans
      (Finset.sum_le_sum fun u _ => le_iSup (fun n => law π.toProc ν ω.arm n (expSet π u n)) n))

/-! ### The occupancy program `eq:joint-lower-bound` -/

variable {Alt : Type*}

/-- Feasible set of the occupancy program `eq:joint-lower-bound`: `e_v ∈ [0,1]`, `n_x ≥ 0`, the
cut constraints, and for every alternative `a` (instance `alt a`, boundary `Bd a`) the
information constraint `∑ₓ n_x KL(P_{ω,x} ‖ P_{a,x}) ≥ L_δ(∑_{v ∈ B_a} e_v)`.  The divergences
are Mathlib's `klDiv ∈ [0, ∞]`, so the constraint is written in `[0, ∞]` (`0 · ∞ = 0`); for
finite divergences it is the real constraint of `NewGrow.occupancy_lp_bound`
(`joint_lower_bound_a_newGrow`). -/
def occFeasible (δ : ℝ) (ω : Env Vx X E) (alt : Alt → Env Vx X E) (Bd : Alt → Finset Vx)
    (cuts : Set (Vx × Finset Vx)) : Set ((Vx → ℝ) × (X → ℝ)) :=
  {en | (∀ v, 0 ≤ en.1 v ∧ en.1 v ≤ 1) ∧ (∀ x, 0 ≤ en.2 x) ∧
    (∀ c ∈ cuts, en.1 c.1 ≤ ∑ u ∈ c.2, en.1 u) ∧
    ∀ a, ENNReal.ofReal (Ldelta δ (∑ v ∈ Bd a, en.1 v)) ≤
      ∑ x, ENNReal.ofReal (en.2 x) * klDiv (ω.obs x) ((alt a).obs x)}

/-- The value `𝓛_δ(ω)` of the occupancy program. -/
def occValue (cexp : Vx → ℝ) (cmeas : X → ℝ) (δ : ℝ) (ω : Env Vx X E) (alt : Alt → Env Vx X E)
    (Bd : Alt → Finset Vx) (cuts : Set (Vx × Finset Vx)) : ℝ :=
  sInf ((fun en : (Vx → ℝ) × (X → ℝ) => ∑ v, cexp v * en.1 v + ∑ x, cmeas x * en.2 x) ''
    occFeasible δ ω alt Bd cuts)

lemma toReal_hitProb_le_sum :
    (hitProb π ν ω B).toReal ≤ ∑ v ∈ B, (expProb π ν ω v).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.2 fun v _ => expProb_ne_top π ν ω v) (hitProb_le_sum π ν ω B)
  rwa [ENNReal.toReal_sum fun v _ => expProb_ne_top π ν ω v] at h

/-- **Feasibility of the actual occupancies** (`thm:joint-lower-bound`(a), "establish
feasibility of `(e, n)` in `eq:joint-lower-bound`").  For every randomised policy that is
`δ`-correct at `ω` (`hcorr`) and at every alternative of the family (`hcorr'`), the pair
`e_v = P_ω(v expanded before τ)`, `n_x = E_ω[N_x]` satisfies all the constraints of the
occupancy program.  The information constraints are DERIVED from `censored_hybrid_kl_general`
(with the union bound `hitProb_le_sum`, `N^pre ≤ N` and `Ldelta_antitone`), the cut constraints
from `expProb_cut`; they are not hypotheses.  `hfin` (finite expected measurement counts) is
needed only to read `n_x` as a real number. -/
theorem occupancy_feasible (alt : Alt → Env Vx X E) (Bd : Alt → Finset Vx)
    (cuts : Set (Vx × Finset Vx)) (astar : A) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hB : ∀ a v, v ∉ Bd a → ω.reply v = (alt a).reply v)
    (hcuts : RespectsCuts π ν ω cuts)
    (hcorr : 1 - δ ≤ (probOut π ν ω astar).toReal)
    (hcorr' : ∀ a, (probOut π ν (alt a) astar).toReal ≤ δ)
    (hfin : ∀ x, measCount π ν ω x ≠ ⊤) :
    ((fun v => (expProb π ν ω v).toReal, fun x => (measCount π ν ω x).toReal) :
      (Vx → ℝ) × (X → ℝ)) ∈ occFeasible δ ω alt Bd cuts := by
  refine ⟨fun v => ⟨ENNReal.toReal_nonneg, ?_⟩, fun x => ENNReal.toReal_nonneg,
    fun c hc => ?_, fun a => ?_⟩
  · have := ENNReal.toReal_mono ENNReal.one_ne_top (expProb_le_one π ν ω v)
    simpa using this
  · have h := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.2 fun u _ => expProb_ne_top π ν ω u) (expProb_cut π ν ω hcuts c hc)
    rwa [ENNReal.toReal_sum fun u _ => expProb_ne_top π ν ω u] at h
  · obtain ⟨c1, c2, c3, -⟩ := censored_hybrid_kl_general π ν ω (alt a) (Bd a) (hB a) astar
      hδ0 hδ hcorr (hcorr' a)
    have hanti := Ldelta_antitone hδ0 hδ ENNReal.toReal_nonneg
      (toReal_hitProb_le_sum π ν ω (Bd a))
    calc ENNReal.ofReal (Ldelta δ (∑ v ∈ Bd a, (expProb π ν ω v).toReal))
        ≤ ENNReal.ofReal (Ldelta δ (hitProb π ν ω (Bd a)).toReal) :=
          ENNReal.ofReal_le_ofReal hanti
      _ ≤ ∑ x, measCount π ν ω x * klDiv (ω.obs x) ((alt a).obs x) := c1.trans (c2.trans c3)
      _ = ∑ x, ENNReal.ofReal ((measCount π ν ω x).toReal) *
            klDiv (ω.obs x) ((alt a).obs x) := by
          simp only [ENNReal.ofReal_toReal (hfin _)]

lemma occ_bddBelow (cexp : Vx → ℝ) (cmeas : X → ℝ) (hce : ∀ v, 0 ≤ cexp v)
    (hcm : ∀ x, 0 ≤ cmeas x) (δ : ℝ) (alt : Alt → Env Vx X E) (Bd : Alt → Finset Vx)
    (cuts : Set (Vx × Finset Vx)) :
    BddBelow ((fun en : (Vx → ℝ) × (X → ℝ) => ∑ v, cexp v * en.1 v + ∑ x, cmeas x * en.2 x) ''
      occFeasible δ ω alt Bd cuts) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨en, hen, rfl⟩
  exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hce v) (hen.1 v).1)
    (Finset.sum_nonneg fun x _ => mul_nonneg (hcm x) (hen.2.1 x))

/-- **Theorem `thm:joint-lower-bound`(a), occupancy lower bound, general observation laws.**

`Ω` is given as the true instance `ω` (unique `ε`-optimal answer `a*`) together with a family
`alt a` of alternatives in which `a*` is not `ε`-optimal (`hnopt`), each with a structural
boundary `Bd a` (`hB`: the structural replies of `ω` and `alt a` agree outside `Bd a`); the
observation laws are arbitrary.  `π` is ANY randomised policy that is `δ`-correct on the class
(`hω`, `halt`).  Then its expected total cost on `ω`,
`∑_v c_exp(v) e_v + ∑_x c_meas(x) n_x` with `e_v = P_ω(v expanded before τ)` and
`n_x = E_ω[N_x]`, is at least the value `𝓛_δ(ω)` of the convex occupancy program
`eq:joint-lower-bound`.  No constraint on the occupancies is assumed.  `hcuts` says that the
pairs in `cuts` are cuts for `π` under `ω` (the definition of a cut); `hfin` that the expected
measurement counts are finite (otherwise the expected cost is infinite as soon as the
measurement costs are positive: `joint_lower_bound_a_ennreal` removes `hfin`). -/
theorem joint_lower_bound_a [Countable A] (cexp : Vx → ℝ) (cmeas : X → ℝ)
    (hce : ∀ v, 0 ≤ cexp v) (hcm : ∀ x, 0 ≤ cmeas x)
    (alt : Alt → Env Vx X E) (Bd : Alt → Finset Vx) (cuts : Set (Vx × Finset Vx))
    (astar : A) (Opt : Alt → Set A) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hB : ∀ a v, v ∉ Bd a → ω.reply v = (alt a).reply v)
    (hcuts : RespectsCuts π ν ω cuts)
    (hω : CorrectAt π ν ω δ {astar}) (halt : ∀ a, CorrectAt π ν (alt a) δ (Opt a))
    (hnopt : ∀ a, astar ∉ Opt a) (hfin : ∀ x, measCount π ν ω x ≠ ⊤) :
    occValue cexp cmeas δ ω alt Bd cuts ≤
      ∑ v, cexp v * (expProb π ν ω v).toReal + ∑ x, cmeas x * (measCount π ν ω x).toReal :=
  csInf_le (occ_bddBelow ω cexp cmeas hce hcm δ alt Bd cuts)
    ⟨_, occupancy_feasible π ν ω alt Bd cuts astar hδ0 hδ hB hcuts
      (probOut_ge_of_correctAt π ν ω hω)
      (fun a => probOut_le_of_correctAt π ν (alt a) (halt a) (hnopt a)) hfin, rfl⟩

/-- `joint_lower_bound_a` without the finiteness hypothesis, for positive measurement costs: the
expected total cost in `[0, ∞]` is at least `𝓛_δ(ω)`. -/
theorem joint_lower_bound_a_ennreal [Countable A] (cexp : Vx → ℝ) (cmeas : X → ℝ)
    (hce : ∀ v, 0 ≤ cexp v) (hcm : ∀ x, 0 < cmeas x)
    (alt : Alt → Env Vx X E) (Bd : Alt → Finset Vx) (cuts : Set (Vx × Finset Vx))
    (astar : A) (Opt : Alt → Set A) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hB : ∀ a v, v ∉ Bd a → ω.reply v = (alt a).reply v)
    (hcuts : RespectsCuts π ν ω cuts)
    (hω : CorrectAt π ν ω δ {astar}) (halt : ∀ a, CorrectAt π ν (alt a) δ (Opt a))
    (hnopt : ∀ a, astar ∉ Opt a) :
    ENNReal.ofReal (occValue cexp cmeas δ ω alt Bd cuts) ≤
      ∑ v, ENNReal.ofReal (cexp v) * expProb π ν ω v +
        ∑ x, ENNReal.ofReal (cmeas x) * measCount π ν ω x := by
  by_cases hfin : ∀ x, measCount π ν ω x ≠ ⊤
  · have h := joint_lower_bound_a π ν ω cexp cmeas hce (fun x => (hcm x).le) alt Bd cuts astar
      Opt hδ0 hδ hB hcuts hω halt hnopt hfin
    refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add
        (Finset.sum_nonneg fun v _ => mul_nonneg (hce v) ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun x _ => mul_nonneg (hcm x).le ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (hce v) ENNReal.toReal_nonneg,
      ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hcm x).le ENNReal.toReal_nonneg]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [ENNReal.ofReal_mul (hce v), ENNReal.ofReal_toReal (expProb_ne_top π ν ω v)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_mul (hcm x).le, ENNReal.ofReal_toReal (hfin x)]
  · push Not at hfin
    obtain ⟨x, hx⟩ := hfin
    have htop : ENNReal.ofReal (cmeas x) * measCount π ν ω x = ⊤ := by
      rw [hx]
      exact ENNReal.mul_top (by simpa using hcm x)
    calc ENNReal.ofReal (occValue cexp cmeas δ ω alt Bd cuts) ≤ ⊤ := le_top
      _ = ENNReal.ofReal (cmeas x) * measCount π ν ω x := htop.symm
      _ ≤ ∑ x, ENNReal.ofReal (cmeas x) * measCount π ν ω x :=
          Finset.single_le_sum (f := fun x => ENNReal.ofReal (cmeas x) * measCount π ν ω x)
            (fun _ _ => bot_le) (Finset.mem_univ x)
      _ ≤ _ := le_add_self

/-- **The program of `NewGrow.occupancy_lp_bound` with its hypotheses discharged.**  When the
divergences `KL(P_{ω,x} ‖ P_{a,x})` are finite, the real-valued occupancy program of
`NewGrow.occupancy_lp_bound` (with `kl a x := (klDiv ..).toReal`) bounds the expected cost of
every `δ`-correct policy: the hypotheses `hcut`, `hKL`, `hunion`, `hpre` of that theorem are
proved here for the actual occupancies (`h_a = hitProb`, `K_a = Kpre`). -/
theorem joint_lower_bound_a_newGrow [Countable A] (cexp : Vx → ℝ) (cmeas : X → ℝ)
    (hce : ∀ v, 0 ≤ cexp v) (hcm : ∀ x, 0 ≤ cmeas x)
    (alt : Alt → Env Vx X E) (Bd : Alt → Finset Vx) (cuts : Set (Vx × Finset Vx))
    (astar : A) (Opt : Alt → Set A) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hB : ∀ a v, v ∉ Bd a → ω.reply v = (alt a).reply v)
    (hcuts : RespectsCuts π ν ω cuts)
    (hω : CorrectAt π ν ω δ {astar}) (halt : ∀ a, CorrectAt π ν (alt a) δ (Opt a))
    (hnopt : ∀ a, astar ∉ Opt a) (hfin : ∀ x, measCount π ν ω x ≠ ⊤)
    (hKLfin : ∀ a x, klDiv (ω.obs x) ((alt a).obs x) ≠ ⊤) :
    sInf ((fun en : (Vx → ℝ) × (X → ℝ) =>
        ∑ v, cexp v * en.1 v + ∑ x, cmeas x * en.2 x) ''
      {en | (∀ v, 0 ≤ en.1 v ∧ en.1 v ≤ 1) ∧ (∀ x, 0 ≤ en.2 x) ∧
        (∀ c ∈ cuts, en.1 c.1 ≤ ∑ u ∈ c.2, en.1 u) ∧
        ∀ a, Ldelta δ (∑ v ∈ Bd a, en.1 v) ≤
          ∑ x, en.2 x * (klDiv (ω.obs x) ((alt a).obs x)).toReal}) ≤
      ∑ v, cexp v * (expProb π ν ω v).toReal + ∑ x, cmeas x * (measCount π ν ω x).toReal := by
  have hc := probOut_ge_of_correctAt π ν ω hω
  have hc' := fun a => probOut_le_of_correctAt π ν (alt a) (halt a) (hnopt a)
  have key := fun a => censored_hybrid_kl_general π ν ω (alt a) (Bd a) (hB a) astar
    hδ0 hδ hc (hc' a)
  have hsumfin : ∀ a, ∑ x, measCount π ν ω x * klDiv (ω.obs x) ((alt a).obs x) ≠ ⊤ := fun a =>
    ENNReal.sum_ne_top.2 fun x _ => ENNReal.mul_ne_top (hfin x) (hKLfin a x)
  have hKfin : ∀ a, Kpre π ν ω (alt a) (Bd a) ≠ ⊤ := fun a =>
    ne_top_of_le_ne_top (hsumfin a) (key a).2.2.1
  refine occupancy_lp_bound hδ0 hδ cexp cmeas hce hcm
    (fun a x => (klDiv (ω.obs x) ((alt a).obs x)).toReal) Bd cuts
    (fun v => (expProb π ν ω v).toReal) (fun x => (measCount π ν ω x).toReal)
    (fun v => ⟨ENNReal.toReal_nonneg, ?_⟩) (fun x => ENNReal.toReal_nonneg) (fun c hcm' => ?_)
    (fun a => (hitProb π ν ω (Bd a)).toReal) (fun a => (Kpre π ν ω (alt a) (Bd a)).toReal)
    (fun a => ENNReal.toReal_nonneg) (fun a => ?_)
    (fun a => toReal_hitProb_le_sum π ν ω (Bd a)) (fun a => ?_)
  · have := ENNReal.toReal_mono ENNReal.one_ne_top (expProb_le_one π ν ω v)
    simpa using this
  · have h := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.2 fun u _ => expProb_ne_top π ν ω u) (expProb_cut π ν ω hcuts c hcm')
    rwa [ENNReal.toReal_sum fun u _ => expProb_ne_top π ν ω u] at h
  · exact (ENNReal.ofReal_le_iff_le_toReal (hKfin a)).1 ((key a).1.trans (key a).2.1)
  · have h := ENNReal.toReal_mono (hsumfin a) (key a).2.2.1
    rw [ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (hfin x) (hKLfin a x)] at h
    simpa only [ENNReal.toReal_mul] using h

/-! ### Special cases: real divergences, Bernoulli, Gaussian -/

/-- **Real-valued form of `eq:censored-hybrid-kl`** when the divergences are finite reals
`kl x` and the expected pre-boundary counts are finite: `K ≥ L_δ(h)` and
`h + √(K/2) ≥ 1 - 2δ` with `K = ∑ₓ E_ω[N_x^pre] · kl x`.  This is the shape of
`NewGrow.censored_hybrid_kl`. -/
theorem censored_hybrid_kl_real (hB : ∀ v, v ∉ B → ω.reply v = ω'.reply v) (astar : A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hcorr : 1 - δ ≤ (probOut π ν ω astar).toReal)
    (hcorr' : (probOut π ν ω' astar).toReal ≤ δ)
    (kl : X → ℝ) (hkl0 : ∀ x, 0 ≤ kl x)
    (hkl : ∀ x, klDiv (ω.obs x) (ω'.obs x) = ENNReal.ofReal (kl x))
    (hN : ∀ x, preCount π ν ω B x ≠ ⊤) :
    Ldelta δ (hitProb π ν ω B).toReal ≤ ∑ x, (preCount π ν ω B x).toReal * kl x ∧
    1 - 2 * δ ≤ (hitProb π ν ω B).toReal +
      Real.sqrt ((∑ x, (preCount π ν ω B x).toReal * kl x) / 2) := by
  have hS0 : 0 ≤ ∑ x, (preCount π ν ω B x).toReal * kl x :=
    Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hkl0 x)
  have e : Kpre π ν ω ω' B = ENNReal.ofReal (∑ x, (preCount π ν ω B x).toReal * kl x) := by
    unfold Kpre
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hkl0 x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hkl, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hN x)]
  obtain ⟨c1, c2, -, c4⟩ := censored_hybrid_kl_general π ν ω ω' B hB astar hδ0 hδ hcorr hcorr'
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hS0).1 (c1.trans (c2.trans e.le)), c4 _ hS0 e.le⟩

end Main

section Special

open scoped Classical

variable {Vx X : Type*} [Fintype Vx] [Fintype X] {Sd : Type*} [MeasurableSpace Sd] {A : Type*}

/-- **Bernoulli special case** (the setting of `NewGrow.censored_hybrid_kl`): replies in
`Bool`, terminal laws `Bernoulli(μ_x)` under `ω` and `Bernoulli(λ_x)` under `ω'`
(`GenKL.bernB`), `μ_x ∈ [0,1]`, `λ_x ∈ (0,1)`.  Then `K = ∑ₓ E_ω[N_x^pre] kl(μ_x, λ_x)`
satisfies `K ≥ L_δ(h)` and `h + √(K/2) ≥ 1 - 2δ`.  Compared with
`NewGrow.censored_hybrid_kl`: the policy is an arbitrary hybrid policy (not a measurement
sampler given already censored), the two probability hypotheses `hp`, `hq` on the transcript
event are derived from `δ`-correctness, `μ_x` may be `0` or `1`, and the bound `B` on the
expected stopping time is replaced by the finiteness of the pre-boundary counts. -/
theorem censored_hybrid_kl_bernoulli (π : Policy Vx X Bool Sd A) (ν : Measure Sd)
    [IsProbabilityMeasure ν] (ω ω' : Env Vx X Bool) (B : Finset Vx)
    (hB : ∀ v, v ∉ B → ω.reply v = ω'.reply v) (astar : A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hcorr : 1 - δ ≤ (probOut π ν ω astar).toReal)
    (hcorr' : (probOut π ν ω' astar).toReal ≤ δ)
    {μ lam : X → ℝ} (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1) (hlam : ∀ x, 0 < lam x ∧ lam x < 1)
    (hobs : ∀ x, ω.obs x = bernB (μ x)) (hobs' : ∀ x, ω'.obs x = bernB (lam x))
    (hN : ∀ x, preCount π ν ω B x ≠ ⊤) :
    Ldelta δ (hitProb π ν ω B).toReal ≤
        ∑ x, (preCount π ν ω B x).toReal * bkl (μ x) (lam x) ∧
    1 - 2 * δ ≤ (hitProb π ν ω B).toReal +
      Real.sqrt ((∑ x, (preCount π ν ω B x).toReal * bkl (μ x) (lam x)) / 2) :=
  censored_hybrid_kl_real π ν ω ω' B hB astar hδ0 hδ hcorr hcorr'
    (fun x => bkl (μ x) (lam x))
    (fun x => bkl_nonneg (hμ x).1 (hμ x).2 (hlam x).1 (hlam x).2)
    (fun x => by
      rw [hobs, hobs', klDiv_bernB (hμ x).1 (hμ x).2 (hlam x).1.le (hlam x).2.le,
        bklE_eq_ofReal (hlam x).1 (hlam x).2])
    hN

/-- **KL divergence between two real Gaussian laws** (Mathlib's `klDiv`) is the closed form
`gaussKL` of the repository. -/
theorem klDiv_gaussianReal {m v m' v' : ℝ} (hv : 0 < v) (hv' : 0 < v') :
    klDiv (gaussianReal m v.toNNReal) (gaussianReal m' v'.toNNReal) =
      ENNReal.ofReal (gaussKL m v m' v') := by
  have hf : Measurable fun t => ENNReal.ofReal (Real.exp (GaussStopped.qf m v m' v' t)) :=
    (Real.measurable_exp.comp (GaussStopped.measurable_qf m v m' v')).ennreal_ofReal
  have hwd := GaussStopped.gaussianReal_eq_withDensity (m := m) (m' := m') hv hv'
  have hac : gaussianReal m v.toNNReal ≪ gaussianReal m' v'.toNNReal := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (gaussianReal m v.toNNReal).rnDeriv (gaussianReal m' v'.toNNReal)
      =ᵐ[gaussianReal m' v'.toNNReal]
      fun t => ENNReal.ofReal (Real.exp (GaussStopped.qf m v m' v' t)) := by
    have := Measure.rnDeriv_withDensity (gaussianReal m' v'.toNNReal) hf
    rwa [← hwd] at this
  have hllr : llr (gaussianReal m v.toNNReal) (gaussianReal m' v'.toNNReal)
      =ᵐ[gaussianReal m v.toNNReal] GaussStopped.qf m v m' v' := by
    filter_upwards [hac.ae_le hrn] with t ht
    simp only [llr, ht]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hint : Integrable (llr (gaussianReal m v.toNNReal) (gaussianReal m' v'.toNNReal))
      (gaussianReal m v.toNNReal) :=
    (GaussStopped.integrable_qf m v m' v' m v.toNNReal).congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr, GaussStopped.integral_qf hv hv']
  simp

lemma gaussKL_same_var (m m' : ℝ) {v : ℝ} (hv : 0 < v) :
    gaussKL m v m' v = (m - m') ^ 2 / (2 * v) := by
  unfold gaussKL
  rw [div_self hv.ne', Real.log_one]
  field_simp
  ring

/-- **Gaussian special case**: real-valued replies, terminal laws `N(m_x, v_x)` under `ω` and
`N(m'_x, v_x)` under `ω'` (`v_x > 0`).  Then
`K = ∑ₓ E_ω[N_x^pre] (m_x - m'_x)² / (2 v_x)` satisfies `K ≥ L_δ(h)` and
`h + √(K/2) ≥ 1 - 2δ`. -/
theorem censored_hybrid_kl_gaussian (π : Policy Vx X ℝ Sd A) (ν : Measure Sd)
    [IsProbabilityMeasure ν] (ω ω' : Env Vx X ℝ) (B : Finset Vx)
    (hB : ∀ v, v ∉ B → ω.reply v = ω'.reply v) (astar : A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hcorr : 1 - δ ≤ (probOut π ν ω astar).toReal)
    (hcorr' : (probOut π ν ω' astar).toReal ≤ δ)
    {m m' v : X → ℝ} (hv : ∀ x, 0 < v x)
    (hobs : ∀ x, ω.obs x = gaussianReal (m x) (v x).toNNReal)
    (hobs' : ∀ x, ω'.obs x = gaussianReal (m' x) (v x).toNNReal)
    (hN : ∀ x, preCount π ν ω B x ≠ ⊤) :
    Ldelta δ (hitProb π ν ω B).toReal ≤
        ∑ x, (preCount π ν ω B x).toReal * ((m x - m' x) ^ 2 / (2 * v x)) ∧
    1 - 2 * δ ≤ (hitProb π ν ω B).toReal +
      Real.sqrt ((∑ x, (preCount π ν ω B x).toReal * ((m x - m' x) ^ 2 / (2 * v x))) / 2) :=
  censored_hybrid_kl_real π ν ω ω' B hB astar hδ0 hδ hcorr hcorr'
    (fun x => (m x - m' x) ^ 2 / (2 * v x))
    (fun x => div_nonneg (sq_nonneg _) (by linarith [hv x]))
    (fun x => by rw [hobs, hobs', klDiv_gaussianReal (hv x) (hv x), gaussKL_same_var _ _ (hv x)])
    hN

/-! ### Part (b), first sentence -/

variable {E : Type*} [MeasurableSpace E]

/-- **`thm:joint-lower-bound`(b), "every stopping trajectory incurs full structural cost
`C_exp(G_τ)`"** (definitional).  Along any history, the expansion cost paid,
`∑_v c_exp(v) · #(expansions of v)`, is at least `C_exp(G) = ∑_{v ∈ G} c_exp(v)` for the set
`G` of the nodes expanded so far (the materialised prefix); hence if `G` belongs to a family
`cert` of certifying prefixes each of cost at least `c`, the path pays at least `c`.  Contrast
with `CloseGrow.sharp_policy`, where an uncertified `δ`-correct policy pays `(1 - 2δ) c` in
expectation. -/
theorem certified_pays_full (π : Policy Vx X E Sd A) (cexp : Vx → ℝ) (hce : ∀ v, 0 ≤ cexp v)
    (s : Sd) (h : List E) :
    ∑ v ∈ Finset.univ.filter (fun v => 0 < cntPull π.toProc (Sum.inl v) s h), cexp v ≤
      ∑ v, cexp v * (cntPull π.toProc (Sum.inl v) s h : ℝ) := by
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with hpos
  · exact le_mul_of_one_le_right (hce v) (by exact_mod_cast hpos)
  · exact mul_nonneg (hce v) (Nat.cast_nonneg _)

theorem certified_pays_min (π : Policy Vx X E Sd A) (cexp : Vx → ℝ) (hce : ∀ v, 0 ≤ cexp v)
    (cert : Set (Finset Vx)) {c : ℝ} (hmin : ∀ G ∈ cert, c ≤ ∑ v ∈ G, cexp v) (s : Sd)
    (h : List E)
    (hcert : Finset.univ.filter (fun v => 0 < cntPull π.toProc (Sum.inl v) s h) ∈ cert) :
    c ≤ ∑ v, cexp v * (cntPull π.toProc (Sum.inl v) s h : ℝ) :=
  (hmin _ hcert).trans (certified_pays_full π cexp hce s h)

end Special

end

end JointRootCert.FinalJLB
