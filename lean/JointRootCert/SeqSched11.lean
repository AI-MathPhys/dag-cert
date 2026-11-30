/-
Complements to `SeqSched`/`SeqSchedb` (the sequentially executed gap-exact policy).

A. The returned action as an explicit output of the sequential state machine (`output`,
   `polOut`), and the safety clauses of `thm:main-gap-exact` / `thm:c12-safe` for *that*
   action: `main_gap_exact_returned`, `main_gap_exact_returned_sequential`, `c12_returned`.
B. The whole of `thm:c12-safe` (coverage event, clauses (1)–(3)) and both lines of
   `eq:c12-cost` for the sequentially executed single-epoch policy: `c12_sequential_full`.
C. The bridge for the attempt-loop policy `FinalC11.Pol` (`thm:c11-total`): request rule
   `need11`, `need11_req`, the count identity `need11_count`, and `c11_total_driven`,
   `c11_total_sequential`, `c11_total_sequential_bernoulli`.
-/
import JointRootCert.SeqSchedb
import JointRootCert.FinalC11

universe u

namespace JointRootCert.SeqSched11

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewC12 JointRootCert.NewC10 JointRootCert.CloseC12 JointRootCert.FinalGap
open JointRootCert.SeqSched

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

/-! ## A. The action returned by the sequential run -/

section output

variable {K : ℕ} [NeZero K] {α : Type*}

/-- **The output of the sequential state machine**: when the program counter halts, the return
rule `ret` is applied to the table of the responses received (`none` while running, or if the
run never halts). -/
def output (N : (Slot K → ℝ) → Slot K → Prop) (ret : (Slot K → ℝ) → Option α)
    (p : Slot K → ℝ) (y : ℕ → ℝ) : Option α := by
  classical
  exact if h : ∃ n, pc N p y n = none then ret (tab N p y (Nat.find h)) else none

variable {N : (Slot K → ℝ) → Slot K → Prop} {p : Slot K → ℝ} {y : ℕ → ℝ}

/-- At the halting step the table of the machine is the final table. -/
lemma tab_halt {n : ℕ} (h : pc N p y n = none) : tab N p y n = fin N p y :=
  funext fun σ => tab_eq_fin fun j hj hpc => by
    rw [pc_none_of_le h hj] at hpc
    exact absurd hpc (by simp)

lemma output_eq (ret : (Slot K → ℝ) → Option α) (h : ∃ n, pc N p y n = none) :
    output N ret p y = ret (fin N p y) := by
  classical
  unfold output
  rw [dif_pos h, tab_halt (Nat.find_spec h)]

lemma output_some {ret : (Slot K → ℝ) → Option α} {a : α} (h : output N ret p y = some a) :
    (∃ n, pc N p y n = none) ∧ ret (fin N p y) = some a := by
  classical
  by_cases hh : ∃ n, pc N p y n = none
  · exact ⟨hh, (output_eq ret hh).symm.trans h⟩
  · unfold output at h
    rw [dif_neg hh] at h
    exact absurd h (by simp)

/-- The scan of a decision round (`eq:c12-action-test`): the first passing action of the pool,
otherwise the fallback `f(w)` if it passes. -/
def scanAct (F : Family K α) (ε : ℝ) (s : St K) : Option α := by
  classical
  exact if h : ∃ a, a ∈ F.pool ∧ Passes F ε s a then some (Classical.choose h)
    else if Passes F ε s (F.f (wit s)) then some (F.f (wit s)) else none

lemma scanAct_passes {F : Family K α} {ε : ℝ} {s : St K} {a : α}
    (h : scanAct F ε s = some a) : Passes F ε s a := by
  classical
  unfold scanAct at h
  split_ifs at h with h1 h2
  · rw [Option.some.injEq] at h
    rw [← h]; exact (Classical.choose_spec h1).2
  · rw [Option.some.injEq] at h
    rw [← h]; exact h2

lemma scanAct_of_returns {F : Family K α} {ε : ℝ} {s : St K} (h : Returns F ε s) :
    ∃ a, scanAct F ε s = some a := by
  classical
  unfold scanAct
  by_cases h1 : ∃ a, a ∈ F.pool ∧ Passes F ε s a
  · exact ⟨_, dif_pos h1⟩
  · rcases h with ⟨a, ha, hp⟩ | h2
    · exact absurd ⟨a, ha, hp⟩ h1
    · exact ⟨_, by rw [dif_neg h1, if_pos h2]⟩

variable (F : Family K α) (ε : ℝ)

/-- On the table `x` the restart policy returns at round `m` of epoch `h`. -/
def RetAt (T : ℕ → ℕ → ℝ) (x : Slot K → ℝ) (h m : ℕ) : Prop :=
  Entered F ε (loE (evOf coordTab) (calOf coordTab) T x)
      (hiE (evOf coordTab) (calOf coordTab) T x) h ∧ m ≤ h ∧
    NoRet F ε (loE (evOf coordTab) (calOf coordTab) T x h)
      (hiE (evOf coordTab) (calOf coordTab) T x h) m ∧
    Returns F ε (dec ε (loE (evOf coordTab) (calOf coordTab) T x h)
      (hiE (evOf coordTab) (calOf coordTab) T x h) m)

/-- **The action returned by the restart policy on the table `x`**: the action selected by the
scan at the round at which the policy returns. -/
def retAct13 (T : ℕ → ℕ → ℝ) (x : Slot K → ℝ) : Option α := by
  classical
  exact if hx : ∃ q : ℕ × ℕ, RetAt F ε T x q.1 q.2 then
    scanAct F ε (dec ε (loE (evOf coordTab) (calOf coordTab) T x (Classical.choose hx).1)
      (hiE (evOf coordTab) (calOf coordTab) T x (Classical.choose hx).1) (Classical.choose hx).2)
    else none

variable {F ε}

lemma retAct13_spec {T : ℕ → ℕ → ℝ} {x : Slot K → ℝ} {a : α}
    (h : retAct13 F ε T x = some a) :
    ∃ h', Entered F ε (loE (evOf coordTab) (calOf coordTab) T x)
        (hiE (evOf coordTab) (calOf coordTab) T x) h' ∧ ∃ m, m ≤ h' ∧
      NoRet F ε (loE (evOf coordTab) (calOf coordTab) T x h')
        (hiE (evOf coordTab) (calOf coordTab) T x h') m ∧
      ∃ a', Passes F ε (dec ε (loE (evOf coordTab) (calOf coordTab) T x h')
        (hiE (evOf coordTab) (calOf coordTab) T x h') m) a' ∧ a' = a := by
  classical
  unfold retAct13 at h
  by_cases hx : ∃ q : ℕ × ℕ, RetAt F ε T x q.1 q.2
  · rw [dif_pos hx] at h
    obtain ⟨h1, h2, h3, -⟩ := Classical.choose_spec hx
    exact ⟨_, h1, _, h2, h3, a, scanAct_passes h, rfl⟩
  · rw [dif_neg hx] at h
    exact absurd h (by simp)

lemma retAct13_of_retAt {T : ℕ → ℕ → ℝ} {x : Slot K → ℝ} {h m : ℕ}
    (hr : RetAt F ε T x h m) : ∃ a, retAct13 F ε T x = some a := by
  classical
  have hx : ∃ q : ℕ × ℕ, RetAt F ε T x q.1 q.2 := ⟨(h, m), hr⟩
  unfold retAct13
  rw [dif_pos hx]
  exact scanAct_of_returns (Classical.choose_spec hx).2.2.2

/-- If no epoch returns on the table `x`, every epoch is entered. -/
lemma entered_all {T : ℕ → ℕ → ℝ} {x : Slot K → ℝ} (hno : ∀ h m, ¬ RetAt F ε T x h m) (h : ℕ) :
    Entered F ε (loE (evOf coordTab) (calOf coordTab) T x)
      (hiE (evOf coordTab) (calOf coordTab) T x) h := by
  classical
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro h' hh' hret
    have hex : ∃ m, m ≤ h' ∧ Returns F ε (dec ε (loE (evOf coordTab) (calOf coordTab) T x h')
        (hiE (evOf coordTab) (calOf coordTab) T x h') m) := hret
    refine hno h' (Nat.find hex) ⟨ih h' hh', (Nat.find_spec hex).1, fun m' hm' hR => ?_,
      (Nat.find_spec hex).2⟩
    exact Nat.find_min hex hm' ⟨hm'.le.trans (Nat.find_spec hex).1, hR⟩

/-- **If the sequential run of the restart policy halts, the policy has returned** (some epoch
returns on the final table), so the run outputs an action. -/
lemma halted_retAt {T : ℕ → ℕ → ℝ} (hstop : Stops (K := K) T) {n : ℕ}
    (hn : pc (need13 F ε T) p y n = none) :
    ∃ h m, RetAt F ε T (fin (need13 F ε T) p y) h m := by
  by_contra hcon
  have hno : ∀ h m, ¬ RetAt F ε T (fin (need13 F ε T) p y) h m := fun h m hr => hcon ⟨h, m, hr⟩
  have hN := need13_req F ε hstop
  have hneed : ∀ h : ℕ, need13 F ε T (fin (need13 F ε T) p y) ((false, h, 0, 0, 0, 0) : Slot K) :=
    fun h => by
      refine ⟨⟨entered_all hno h, Nat.zero_le _, fun m' hm' => absurd hm' (Nat.not_lt_zero _),
        ?_⟩, Nat.zero_le _, by norm_num⟩
      show (0 : Fin K) ∈ (init : St K).A
      simp [init]
  have hfin : {σ : Slot K | ∃ j, pc (need13 F ε T) p y j = some σ}.Finite := by
    refine ((range n).image fun j => (pc (need13 F ε T) p y j).getD slot0).finite_toSet.subset ?_
    rintro σ ⟨j, hj⟩
    have hjn : j < n := by
      by_contra hle
      rw [pc_none_of_le hn (not_lt.1 hle)] at hj
      exact absurd hj (by simp)
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨j, hjn, by rw [hj]; rfl⟩
  have hinj : Function.Injective fun h : ℕ => ((false, h, 0, 0, 0, 0) : Slot K) := fun a b hab =>
    (Prod.ext_iff.1 (Prod.ext_iff.1 hab).2).1
  refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨h, rfl⟩
  exact need_exec hN (hneed h)

end output

section returned13

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}
  {μ : Measure Ω} {θ s : Fin K → ℝ} {𝒢 : Filtration ℕ m0}

/-- **The action returned by the sequentially executed restart policy on the path `ω`**
(`none` if the run does not halt). -/
def polOut13 (F : Family K α) (ε : ℝ) (T : ℕ → ℕ → ℝ) (θ : Fin K → ℝ) (Y : ℕ → Ω → ℝ)
    (ω : Ω) : Option α :=
  output (need13 F ε T) (retAct13 F ε T) (pad θ) (fun k => Y k ω)

/-- **`thm:main-gap-exact`, safety for the action actually returned by the sequential run.**
In any sequential experiment driven by the restart policy:
1. `P(the run returns an ε-incorrect action) ≤ δ/15 < δ`;
2. at `ε = 0`, `P(the run returns an action retaining no global maximiser) ≤ δ/15`;
3. on every path, the run outputs an action iff it halts (iff `polSteps < ∞`);
4. the returned action passes the action test at a reached round of an entered epoch, computed
   from the responses received (the table `seqTab`, cf. `RunFacts.resp`, `dec13_congr`).
Composition: `output_eq` (at the halting step the machine's table is `seqTab`),
`retAct13_spec`, `halted_retAt`, and `SeqSched.main_gap_exact_driven`. -/
theorem main_gap_exact_returned [IsProbabilityMeasure μ] (F : Family K α) (hK2 : 2 ≤ K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K} {Y : ℕ → Ω → ℝ}
    (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h))
    (hdrv : ∀ n ω, I n ω = arm (need13 F ε T) (pad θ) (fun k => Y k ω) n) :
    (μ {ω | ∃ a, polOut13 F ε T θ Y ω = some a ∧ ¬ Correct F ε θ a}
        ≤ ENNReal.ofReal (δ / 15) ∧ δ / 15 < δ) ∧
    (ε = 0 → μ {ω | ∃ a, polOut13 F ε T θ Y ω = some a ∧ ¬ ∃ y ∈ F.S a, θ y = thetaStar θ}
        ≤ ENNReal.ofReal (δ / 15)) ∧
    (∀ ω, (∃ a, polOut13 F ε T θ Y ω = some a) ↔ polSteps (need13 F ε T) θ Y ω ≠ ⊤) ∧
    (∀ ω a, polOut13 F ε T θ Y ω = some a →
      ∃ h, Entered F ε (loE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
          (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω)
        (hiE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
          (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
            (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω h)
          (hiE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
            (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω h) m ∧
        Passes F ε (dec ε (loE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
            (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω h)
          (hiE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
            (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω h) m) a) := by
  have hstop : Stops (K := K) T := stops_of_tok hδ hT
  obtain ⟨rf, -, main, -, -, -⟩ :=
    main_gap_exact_driven F hK2 hε hε4 hδ hδ2 hθ hs hE hV hT (le_refl (0 : ℝ)) hdrv
  obtain ⟨c1, c2, -, -⟩ := id main
  have hfin : ∀ ω, fin (need13 F ε T) (pad θ) (fun k => Y k ω) =
      fun σ => seqTab θ Y (polTau (need13 F ε T) θ Y) σ ω := fun ω =>
    (funext fun σ => seqTab_polTau σ ω).symm
  have hspec : ∀ ω a, polOut13 F ε T θ Y ω = some a →
      ∃ h, Entered F ε (loE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
          (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω)
        (hiE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
          (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
            (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω h)
          (hiE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
            (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω h) m ∧
        Passes F ε (dec ε (loE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
            (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω h)
          (hiE (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
            (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T ω h) m) a := by
    intro ω a ha
    have h2 := (output_some ha).2
    rw [hfin ω] at h2
    obtain ⟨h, h1, m, hm, hnr, a', hp, rfl⟩ := retAct13_spec h2
    exact ⟨h, h1, m, hm, hnr, hp⟩
  refine ⟨⟨(measure_mono ?_).trans c1.1, c1.2⟩, fun h0 => (measure_mono ?_).trans (c2 h0),
    fun ω => ?_, hspec⟩
  · rintro ω ⟨a, ha, hc⟩
    obtain ⟨h, h1, m, hm, hnr, hp⟩ := hspec ω a ha
    exact ⟨h, h1, m, hm, hnr, a, hp, hc⟩
  · rintro ω ⟨a, ha, hc⟩
    obtain ⟨h, h1, m, hm, hnr, hp⟩ := hspec ω a ha
    exact ⟨h, h1, m, hm, hnr, a, hp, hc⟩
  · constructor
    · rintro ⟨a, ha⟩
      exact steps_ne_top_of_halts (output_some ha).1
    · intro hne
      have hh : ∃ n, pc (need13 F ε T) (pad θ) (fun k => Y k ω) n = none := by
        by_contra hcon
        exact hne (steps_eq_top fun n hn => hcon ⟨n, hn⟩)
      obtain ⟨n, hn⟩ := hh
      obtain ⟨h, m, hr⟩ := halted_retAt (F := F) (ε := ε) hstop hn
      obtain ⟨a, ha⟩ := retAct13_of_retAt hr
      exact ⟨a, (output_eq _ ⟨n, hn⟩).trans ha⟩

/-- **Safety of the returned action on a potential-outcome environment** (the setting of
`SeqSched.main_gap_exact_sequential`; no schedule hypothesis):
`P(the sequential run returns an ε-incorrect action) ≤ δ/15 < δ`, the `ε = 0` clause, and
"outputs an action iff it halts". -/
theorem main_gap_exact_returned_sequential [IsProbabilityMeasure μ] (F : Family K α)
    (hK2 : 2 ≤ K) {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {R : ℕ → Fin K → Ω → ℝ} (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ n i ω, R n i ω ∈ Set.Icc (0 : ℝ) 1)
    (hRmean : ∀ n i, μ[R n i | 𝒢 n] =ᵐ[μ] fun _ => θ i)
    (hRvar : ∀ n i, μ[fun ω => (R n i ω - θ i) ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => s i)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) :
    (μ {ω | ∃ a, polOut13 F ε T θ (polY (need13 F ε T) θ R) ω = some a ∧ ¬ Correct F ε θ a}
        ≤ ENNReal.ofReal (δ / 15) ∧ δ / 15 < δ) ∧
    (ε = 0 → μ {ω | ∃ a, polOut13 F ε T θ (polY (need13 F ε T) θ R) ω = some a ∧
        ¬ ∃ y ∈ F.S a, θ y = thetaStar θ} ≤ ENNReal.ofReal (δ / 15)) ∧
    (∀ ω, (∃ a, polOut13 F ε T θ (polY (need13 F ε T) θ R) ω = some a) ↔
      polSteps (need13 F ε T) θ (polY (need13 F ε T) θ R) ω ≠ ⊤) := by
  obtain ⟨hE, hV, hdrv⟩ := pot_seq (need13_req F ε (stops_of_tok hδ hT)) hθ hRm hRr hRmean hRvar
  obtain ⟨h1, h2, h3, -⟩ := main_gap_exact_returned F hK2 hε hε4 hδ hδ2 hθ hs hE hV hT hdrv
  exact ⟨h1, h2, h3⟩

end returned13

/-! ## B. The whole of `thm:c12-safe` / `thm:c12-cost`, and the returned action -/

section c12full

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}
  {μ : Measure Ω} {θ s : Fin K → ℝ} {𝒢 : Filtration ℕ m0}

/-- The table realised by the sequentially executed single-epoch policy. -/
def tab12 (F : Family K α) (ε : ℝ) (Tt : ℕ → ℝ) (θ : Fin K → ℝ) (Y : ℕ → Ω → ℝ) :
    Slot K → Ω → ℝ := seqTab θ Y (polTau (need12 F ε Tt) θ Y)

/-- **The action returned by the single-epoch policy on the table `x`**: the action selected
by the scan at the first returning round `m ≤ M`. -/
def retAct12 (F : Family K α) (ε : ℝ) (Tt : ℕ → ℝ) (x : Slot K → ℝ) : Option α := by
  classical
  exact if hx : ∃ m, m ≤ Mc ε ∧ Returns F ε (dec ε (lo (evOf coordTab 0) (calOf coordTab 0) Tt x)
      (hi (evOf coordTab 0) (calOf coordTab 0) Tt x) m) then
    scanAct F ε (dec ε (lo (evOf coordTab 0) (calOf coordTab 0) Tt x)
      (hi (evOf coordTab 0) (calOf coordTab 0) Tt x) (Nat.find hx))
    else none

lemma retAct12_spec {F : Family K α} {ε : ℝ} {Tt : ℕ → ℝ} {x : Slot K → ℝ} {a : α}
    (h : retAct12 F ε Tt x = some a) :
    ∃ m, m ≤ Mc ε ∧ NoRet F ε (lo (evOf coordTab 0) (calOf coordTab 0) Tt x)
        (hi (evOf coordTab 0) (calOf coordTab 0) Tt x) m ∧
      Passes F ε (dec ε (lo (evOf coordTab 0) (calOf coordTab 0) Tt x)
        (hi (evOf coordTab 0) (calOf coordTab 0) Tt x) m) a := by
  classical
  unfold retAct12 at h
  by_cases hx : ∃ m, m ≤ Mc ε ∧ Returns F ε (dec ε
      (lo (evOf coordTab 0) (calOf coordTab 0) Tt x)
      (hi (evOf coordTab 0) (calOf coordTab 0) Tt x) m)
  · rw [dif_pos hx] at h
    exact ⟨Nat.find hx, (Nat.find_spec hx).1, fun m' hm' hR =>
      Nat.find_min hx hm' ⟨hm'.le.trans (Nat.find_spec hx).1, hR⟩, scanAct_passes h⟩
  · rw [dif_neg hx] at h
    exact absurd h (by simp)

/-- The action returned by the sequentially executed single-epoch policy on the path `ω`. -/
def polOut12 (F : Family K α) (ε : ℝ) (Tt : ℕ → ℝ) (θ : Fin K → ℝ) (Y : ℕ → Ω → ℝ)
    (ω : Ω) : Option α :=
  output (need12 F ε Tt) (retAct12 F ε Tt) (pad θ) (fun k => Y k ω)

/-- **`thm:c12-safe` (all three clauses), `thm:c12-finite`, `thm:c12-cost` (both lines of
`eq:c12-cost`, and `eq:c12-order`) for the sequentially executed single-epoch policy, with the
returned action.**  In any sequential experiment driven by the policy, with
`X = tab12` the realised table, `Yev = evOf X 0`, `Ycal = calOf X 0`:
* `SeqSched.SeqC12Result` (schedule facts, safety clause (3), completion, cost identity, first
  line of `eq:c12-cost`, `eq:c12-order`);
* `thm:c12-safe` (1): the coverage event `𝒢` has probability `≥ 1 - ζ`;
* `thm:c12-safe` (2): on `𝒢`, at every reached round all records cover and every passing
  action is `ε`-correct;
* `ζ ≤ δ`;
* the second line of `eq:c12-cost`;
* **the run always outputs an action, and `P(the returned action is ε-incorrect) ≤ δ`.** -/
theorem c12_sequential_full [IsProbabilityMeasure μ] (F : Family K α) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K} {Y : ℕ → Ω → ℝ}
    (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y)
    {Tt : ℕ → ℝ} (hT : TOK (etaC K δ ε) Tt) {Ninit : ℝ} (hNi : 0 ≤ Ninit)
    (hdrv : ∀ n ω, I n ω = arm (need12 F ε Tt) (pad θ) (fun k => Y k ω) n) :
    SeqC12Result μ F ε δ θ s 𝒢 Tt Ninit I Y ∧
    μ (GoodSet F ε θ (lo (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt)
      (hi (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt) (Mc ε))ᶜ
        ≤ ENNReal.ofReal (zetaC δ ε) ∧
    (∀ ω ∈ GoodSet F ε θ (lo (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt)
        (hi (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt) (Mc ε),
      ∀ m, m ≤ Mc ε →
      NoRet F ε (lo (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt ω)
        (hi (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt ω) m →
      (∀ i, (dec ε (lo (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt ω)
          (hi (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt ω) m).L i ≤ θ i ∧
        θ i ≤ (dec ε (lo (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt ω)
          (hi (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt ω) m).U i) ∧
      ∀ a, Passes F ε (dec ε (lo (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt ω)
          (hi (evOf (tab12 F ε Tt θ Y) 0) (calOf (tab12 F ε Tt θ Y) 0) Tt ω) m) a →
        Correct F ε θ a) ∧
    zetaC δ ε ≤ δ ∧
    Ninit + 2 * Cstar K δ ε *
        ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε)) ≤
      Ninit + 2 * Cstar K δ ε * (1 + δ / 64) * ∑ i, Dsc (s i) (kIdx (gI F ε θ i)) ∧
    (∀ ω, ∃ a, polOut12 F ε Tt θ Y ω = some a) ∧
    μ {ω | ∃ a, polOut12 F ε Tt θ Y ω = some a ∧ ¬ Correct F ε θ a} ≤ ENNReal.ofReal δ := by
  have hη : 0 < etaC K δ ε := etaC_pos K hδ hε
  have hN := need12_req F ε (stops12_of_tok (K := K) hη hT)
  have res := c12_sequential_driven F hδ hδ1 hε hε1 hθ hs hE hV hT hNi hdrv
  have rf : RunFacts (need12 F ε Tt) 𝒢 θ I Y := res.1
  have hC := (seq_epochContract hθ hE rf.sched).epoch 0
  have hK := (seq_epochCostContract hθ (fun i => (hs i).1) hE hV rf.sched).epoch 0
  obtain ⟨s1, s2, s3, s4⟩ := c12_safe_concrete F hδ hδ1 hε hε1 hθ hC hT
  have hfin : ∀ ω, fin (need12 F ε Tt) (pad θ) (fun k => Y k ω) =
      fun σ => tab12 F ε Tt θ Y σ ω := fun ω => (funext fun σ => seqTab_polTau σ ω).symm
  have hhalt : ∀ ω, ∃ n, pc (need12 F ε Tt) (pad θ) (fun k => Y k ω) n = none := fun ω =>
    halts_of_finite hN (need12_finite F ε _)
  refine ⟨res, s1, s2, s4, (CloseGap.c12_cost F hδ hδ1 hε hε1 hθ hs hC hK hT hNi).2,
    fun ω => ?_, (measure_mono ?_).trans s3⟩
  · have hret := (c12_finite_concrete F hε (evOf (tab12 F ε Tt θ Y) 0)
      (calOf (tab12 F ε Tt θ Y) 0) hη hT).1 ω
    have hx : ∃ m, m ≤ Mc ε ∧ Returns F ε (dec ε
        (lo (evOf coordTab 0) (calOf coordTab 0) Tt (fun σ => tab12 F ε Tt θ Y σ ω))
        (hi (evOf coordTab 0) (calOf coordTab 0) Tt (fun σ => tab12 F ε Tt θ Y σ ω)) m) := hret
    classical
    obtain ⟨a, ha⟩ := scanAct_of_returns (Nat.find_spec hx).2
    refine ⟨a, ?_⟩
    show output (need12 F ε Tt) (retAct12 F ε Tt) (pad θ) (fun k => Y k ω) = some a
    rw [output_eq _ (hhalt ω), hfin ω]
    unfold retAct12
    rw [dif_pos hx]
    exact ha
  · rintro ω ⟨a, ha, hc⟩
    have h2 := (output_some ha).2
    rw [hfin ω] at h2
    obtain ⟨m, hm, hnr, hp⟩ := retAct12_spec h2
    exact ⟨m, hm, hnr, a, hp, hc⟩

end c12full

/-! ## C. The attempt-loop policy of `thm:c11-total`, sequentially executed

Slots: `(b, j, i, m, ℓ, t)` with `j` the attempt, `m = 0` the pilot call and `m = 1` the
validation call of terminal `i` (the table model of `FinalC11`).  The request order `key` is
the order of the policy: attempt, pilots of all terminals, (planning), validations. -/

section routineR

open JointRootCert.FinalC11

variable {Ω : Type*} {Ye Yc : ℕ → ℕ → Ω → ℝ} {T : ℕ → ℝ} {r : ℝ} {ω : Ω}

lemma stpR_stop (hex : ∃ n, StopAtR Ye Yc T r n ω) :
    StopAtR Ye Yc T r (stpR Ye Yc T r ω) ω := by
  classical
  exact (Nat.find_spec (stopR_ex Ye Yc T r ω)).resolve_right (not_not.2 hex)

lemma stpR_le' {n : ℕ} (h : StopAtR Ye Yc T r n ω) : stpR Ye Yc T r ω ≤ n := by
  classical
  exact Nat.find_min' _ (Or.inl h)

lemma stpR_min' {n : ℕ} (h : n < stpR Ye Yc T r ω) : ¬ StopAtR Ye Yc T r n ω :=
  fun hn => absurd (stpR_le' hn) (not_le.2 h)

lemma le_stpR_iff (hex : ∃ n, StopAtR Ye Yc T r n ω) (ℓ : ℕ) :
    ℓ ≤ stpR Ye Yc T r ω ↔ ∀ ℓ', ℓ' < ℓ → ¬ StopAtR Ye Yc T r ℓ' ω := by
  constructor
  · intro hl ℓ' hℓ'
    exact stpR_min' (lt_of_lt_of_le hℓ' hl)
  · intro hall
    by_contra hlt
    exact hall _ (not_le.1 hlt) (stpR_stop hex)

variable {K : ℕ} {Tt : ℕ → ℝ} {x x' : Slot K → ℝ} {j : ℕ} {i : Fin K} {m : ℕ}

lemma stopAtR_congr {ℓ : ℕ}
    (hag : ∀ b t, t < 2 ^ ℓ → x (b, j, i, m, ℓ, t) = x' (b, j, i, m, ℓ, t)) :
    StopAtR (evOf coordTab j i m) (calOf coordTab j i m) Tt r ℓ x ↔
      StopAtR (evOf coordTab j i m) (calOf coordTab j i m) Tt r ℓ x' := by
  have hc : stageMean (calOf coordTab j i m ℓ) ℓ x = stageMean (calOf coordTab j i m ℓ) ℓ x' :=
    stageMean_congr' fun t ht => hag false t ht
  have hq : stageQ (evOf coordTab j i m ℓ) (stageMean (calOf coordTab j i m ℓ) ℓ) ℓ x =
      stageQ (evOf coordTab j i m ℓ) (stageMean (calOf coordTab j i m ℓ) ℓ) ℓ x' := by
    unfold stageQ
    rw [hc]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [show evOf coordTab j i m ℓ t x = evOf coordTab j i m ℓ t x' from
      hag true t (mem_range.1 ht)]
  unfold StopAtR stageR
  rw [hq]

/-- A call of the routine reads only the blocks of the stages up to its stopping stage. -/
lemma callR_congr (hex : ∃ n, StopAtR (evOf coordTab j i m) (calOf coordTab j i m) Tt r n x)
    (hag : ∀ b ℓ t, ℓ ≤ stpR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x → t < 2 ^ ℓ →
      x (b, j, i, m, ℓ, t) = x' (b, j, i, m, ℓ, t)) :
    stpR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x =
        stpR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x' ∧
      ctrR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x =
        ctrR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x' := by
  have hS : ∀ ℓ, ℓ ≤ stpR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x →
      (StopAtR (evOf coordTab j i m) (calOf coordTab j i m) Tt r ℓ x ↔
        StopAtR (evOf coordTab j i m) (calOf coordTab j i m) Tt r ℓ x') :=
    fun ℓ hℓ => stopAtR_congr fun b t ht => hag b ℓ t hℓ ht
  have h1 := (hS _ le_rfl).1 (stpR_stop hex)
  have hle : stpR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x' ≤
      stpR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x := stpR_le' h1
  have hge : stpR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x ≤
      stpR (evOf coordTab j i m) (calOf coordTab j i m) Tt r x' := by
    by_contra hlt
    exact stpR_min' (not_le.1 hlt) ((hS _ hle).2 (stpR_stop ⟨_, h1⟩))
  have hst := le_antisymm hge hle
  refine ⟨hst, ?_⟩
  unfold ctrR
  rw [← hst]
  exact stageMean_congr' fun t ht => hag true _ t le_rfl ht

end routineR

section rule11

open JointRootCert.FinalC11

variable {K : ℕ} [NeZero K] {α : Type*}

/-- **The data of the attempt-loop policy with a planner that is a function of the table**:
retained sets, fallback actions, stage budgets, tolerance, error budget, and the planner's
proposal `(pact, pU, pp)` of each attempt. -/
structure Planner (K : ℕ) (α : Type*) where
  S : α → Finset (Fin K)
  fb : Fin K → α
  Tb : ℝ → ℕ → ℝ
  pact : ℕ → (Slot K → ℝ) → α
  pU : ℕ → (Slot K → ℝ) → Finset (Fin K)
  pp : ℕ → (Slot K → ℝ) → Fin K → Fin K → ℝ
  ε : ℝ
  δ : ℝ

/-- The policy `FinalC11.Pol` of the planner on a table of observations `Z` over `Ω`. -/
def Planner.on (Q : Planner K α) {Ω : Type*} (Z : Slot K → Ω → ℝ) : Pol Ω K α where
  S := Q.S
  fb := Q.fb
  Yev := evOf Z
  Ycal := calOf Z
  Tb := Q.Tb
  pact := fun j ω => Q.pact j (fun σ => Z σ ω)
  pU := fun j ω => Q.pU j (fun σ => Z σ ω)
  pp := fun j ω => Q.pp j (fun σ => Z σ ω)
  ε := Q.ε
  δ := Q.δ

/-- The policy on the space of tables. -/
abbrev Planner.can (Q : Planner K α) : Pol (Slot K → ℝ) K α := Q.on coordTab

variable (Q : Planner K α)

/-- Call `(j, i, m)` is made on the table `x` (given that attempt `j` is): every pilot call,
and the validation calls of the outsiders of the frozen action and of the frozen witnesses. -/
def Val11 (x : Slot K → ℝ) (j : ℕ) (i : Fin K) (m : ℕ) : Prop :=
  m = 0 ∨ (m = 1 ∧ (i ∉ Q.S (Q.can.act j x) ∨ i ∈ Q.can.Uset j x))

/-- The stopping stage of call `(j, i, m)`. -/
def stg11 (x : Slot K → ℝ) (j : ℕ) (i : Fin K) (m : ℕ) : ℕ :=
  if m = 0 then Q.can.pstop j i x else Q.can.vstop j i x

lemma stg11_zero (x : Slot K → ℝ) (j : ℕ) (i : Fin K) :
    stg11 Q x j i 0 = Q.can.pstop j i x := if_pos rfl

lemma stg11_one (x : Slot K → ℝ) (j : ℕ) (i : Fin K) :
    stg11 Q x j i 1 = Q.can.vstop j i x := if_neg one_ne_zero

/-- **The request rule of the attempt-loop policy**: slot `(b, j, i, m, ℓ, t)` is requested
iff attempt `j` is made, the call `(j, i, m)` is made, `ℓ` is at most its stopping stage and
`t < 2^ℓ`. -/
def need11 (x : Slot K → ℝ) (σ : Slot K) : Prop :=
  x ∈ Q.can.reach σ.2.1 ∧ Val11 Q x σ.2.1 σ.2.2.1 σ.2.2.2.1 ∧
    σ.2.2.2.2.1 ≤ stg11 Q x σ.2.1 σ.2.2.1 σ.2.2.2.1 ∧ σ.2.2.2.2.2 < 2 ^ σ.2.2.2.2.1

/-- Every call of the routine stops, on every table. -/
structure Stops11 : Prop where
  pil : ∀ (j : ℕ) (i : Fin K) (x : Slot K → ℝ),
    ∃ n, StopAtR (evOf coordTab j i 0) (calOf coordTab j i 0) (Q.Tb Q.can.etaP) Q.can.r n x
  val : ∀ (j : ℕ) (a : α) (V : Finset (Fin K)) (i : Fin K) (x : Slot K → ℝ), V.Nonempty →
    ∃ n, StopAtR (evOf coordTab j i 1) (calOf coordTab j i 1) (Q.Tb (Q.can.etaV j a V i))
      Q.can.r n x

/-- `x'` agrees with `x` on the slots requested on `x` in the attempts `< j` and in the calls
`m < mm` of attempt `j`. -/
def Ag (x x' : Slot K → ℝ) (j mm : ℕ) : Prop :=
  ∀ σ' : Slot K, (σ'.2.1 < j ∨ (σ'.2.1 = j ∧ σ'.2.2.2.1 < mm)) → need11 Q x σ' → x σ' = x' σ'

/-- **Locality of the planner** (the hypothesis on an arbitrary planner): the proposal of
attempt `j` depends only on observations the sequential run has actually made when it plans,
i.e. on the requested entries of the earlier attempts and of the pilots of attempt `j`. -/
def PlanLocal : Prop :=
  ∀ (j : ℕ) (x x' : Slot K → ℝ), x ∈ Q.can.reach j → Ag Q x x' j 1 →
    Q.pact j x = Q.pact j x' ∧ Q.pU j x = Q.pU j x' ∧ Q.pp j x = Q.pp j x'

variable {Q} {x x' : Slot K → ℝ}

lemma ag_mono {j j' mm mm' : ℕ} (h : j' < j ∨ (j' = j ∧ mm' ≤ mm)) (hag : Ag Q x x' j mm) :
    Ag Q x x' j' mm' := by
  intro σ' hσ'
  refine hag σ' ?_
  rcases h with h | ⟨h1, h2⟩ <;> rcases hσ' with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h3 h)
  · exact Or.inl (h3 ▸ h)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h3.trans h1, lt_of_lt_of_le h4 h2⟩

lemma reach_mono11 {j j' : ℕ} (h : j' ≤ j) (hr : x ∈ Q.can.reach j) : x ∈ Q.can.reach j' :=
  fun j'' hj'' => hr j'' (lt_of_lt_of_le hj'' h)

/-- The pilot calls of a made attempt read only requested entries. -/
lemma pilot_congr (hst : Stops11 Q) {j : ℕ} (hr : x ∈ Q.can.reach j) (hag : Ag Q x x' j 1)
    (i : Fin K) :
    Q.can.pstop j i x = Q.can.pstop j i x' ∧ Q.can.pc j i x = Q.can.pc j i x' :=
  callR_congr (hst.pil j i x) fun b ℓ t hℓ ht =>
    hag (b, j, i, 0, ℓ, t) (Or.inr ⟨rfl, Nat.zero_lt_one⟩)
      ⟨hr, Or.inl rfl, by rw [stg11_zero]; exact hℓ, ht⟩

/-- The frozen portfolio of a made attempt is decided by requested entries. -/
lemma plan_congr (hst : Stops11 Q) (hloc : PlanLocal Q) {j : ℕ} (hr : x ∈ Q.can.reach j)
    (hag : Ag Q x x' j 1) :
    Q.can.act j x = Q.can.act j x' ∧ Q.can.Uset j x = Q.can.Uset j x' := by
  classical
  have hpc : (fun i => Q.can.pc j i x) = fun i => Q.can.pc j i x' :=
    funext fun i => (pilot_congr hst hr hag i).2
  obtain ⟨e1, e2, e3⟩ := hloc j x x' hr hag
  have e1' : Q.can.pact j x = Q.can.pact j x' := e1
  have e2' : Q.can.pU j x = Q.can.pU j x' := e2
  have e3' : Q.can.pp j x = Q.can.pp j x' := e3
  have hys : Q.can.ystar j x = Q.can.ystar j x' := by
    unfold Pol.ystar
    rw [hpc]
  have hG : Q.can.Good j x ↔ Q.can.Good j x' := by
    unfold Pol.Good
    rw [e1', e2', e3', hpc]
  constructor
  · unfold Pol.act
    by_cases hg : Q.can.Good j x
    · rw [if_pos hg, if_pos (hG.1 hg), e1']
    · rw [if_neg hg, if_neg (fun h => hg (hG.2 h)), hys]
  · unfold Pol.Uset
    by_cases hg : Q.can.Good j x
    · rw [if_pos hg, if_pos (hG.1 hg), e2']
    · rw [if_neg hg, if_neg (fun h => hg (hG.2 h)), hys]

/-- The validation calls made in a made attempt read only requested entries. -/
lemma val_congr (hst : Stops11 Q) (hloc : PlanLocal Q) {j : ℕ} (hr : x ∈ Q.can.reach j)
    (hag : Ag Q x x' j 2) {i : Fin K}
    (hv : i ∉ Q.S (Q.can.act j x) ∨ i ∈ Q.can.Uset j x) :
    Q.can.vc j i x = Q.can.vc j i x' := by
  obtain ⟨ea, eU⟩ := plan_congr hst hloc hr (ag_mono (Or.inr ⟨rfl, by norm_num⟩) hag)
  show ctrR (evOf coordTab j i 1) (calOf coordTab j i 1)
      (Q.Tb (Q.can.etaV j (Q.can.act j x) (Q.can.Uset j x) i)) Q.can.r x =
    ctrR (evOf coordTab j i 1) (calOf coordTab j i 1)
      (Q.Tb (Q.can.etaV j (Q.can.act j x') (Q.can.Uset j x') i)) Q.can.r x'
  rw [← ea, ← eU]
  exact (callR_congr (hst.val j _ _ i x (Pol.Uset_nonempty j x)) fun b ℓ t hℓ ht =>
    hag (b, j, i, 1, ℓ, t) (Or.inr ⟨rfl, by norm_num⟩)
      ⟨hr, Or.inr ⟨rfl, hv⟩, by rw [stg11_one]; exact hℓ, ht⟩).2

/-- The acceptance test of a made attempt is decided by requested entries. -/
lemma acc_congr (hst : Stops11 Q) (hloc : PlanLocal Q) {j : ℕ} (hr : x ∈ Q.can.reach j)
    (hag : Ag Q x x' j 2) : Q.can.Acc j x ↔ Q.can.Acc j x' := by
  obtain ⟨ea, eU⟩ := plan_congr hst hloc hr (ag_mono (Or.inr ⟨rfl, by norm_num⟩) hag)
  constructor
  · intro h z hz
    have hz' : z ∉ Q.can.S (Q.can.act j x) := by rw [ea]; exact hz
    obtain ⟨y, hy, hle⟩ := h z hz'
    refine ⟨y, eU ▸ hy, ?_⟩
    show min 1 (Q.can.vc j z x' + Q.can.r) ≤ Q.can.ε + max 0 (Q.can.vc j y x' - Q.can.r)
    rw [← val_congr hst hloc hr hag (Or.inl hz'), ← val_congr hst hloc hr hag (Or.inr hy)]
    exact hle
  · intro h z hz
    have hz' : z ∉ Q.can.S (Q.can.act j x') := by rw [← ea]; exact hz
    obtain ⟨y, hy, hle⟩ := h z hz'
    have hy' : y ∈ Q.can.Uset j x := by rw [eU]; exact hy
    refine ⟨y, hy', ?_⟩
    show min 1 (Q.can.vc j z x + Q.can.r) ≤ Q.can.ε + max 0 (Q.can.vc j y x - Q.can.r)
    rw [val_congr hst hloc hr hag (Or.inl hz), val_congr hst hloc hr hag (Or.inr hy')]
    exact hle

lemma reach_congr (hst : Stops11 Q) (hloc : PlanLocal Q) {j : ℕ} (hr : x ∈ Q.can.reach j)
    (hag : Ag Q x x' j 0) : x' ∈ Q.can.reach j := by
  intro j' hj' hacc
  exact hr j' hj' ((acc_congr hst hloc (reach_mono11 hj'.le hr) (ag_mono (Or.inl hj') hag)).2 hacc)

/-- **Non-anticipation of the attempt-loop policy** (sharp form). -/
lemma need11_localN (hst : Stops11 Q) (hloc : PlanLocal Q) (x x' : Slot K → ℝ) (σ : Slot K)
    (hag : ∀ σ', key σ' < key σ → need11 Q x σ' → x σ' = x' σ') (hN : need11 Q x σ) :
    need11 Q x' σ := by
  obtain ⟨b, j, i, m, ℓ, t⟩ := σ
  obtain ⟨hr, hval, hℓ, ht⟩ := hN
  dsimp only at hr hval hℓ ht
  have hAg : Ag Q x x' j m := by
    intro σ' hσ'
    refine hag σ' ?_
    rw [key_lt]
    rcases hσ' with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
  have hr' : x' ∈ Q.can.reach j := reach_congr hst hloc hr (ag_mono (Or.inr ⟨rfl, Nat.zero_le m⟩) hAg)
  rcases hval with rfl | ⟨rfl, hv⟩
  · refine ⟨hr', Or.inl rfl, ?_, ht⟩
    rw [stg11_zero] at hℓ
    show ℓ ≤ stg11 Q x' j i 0
    rw [stg11_zero]
    show ℓ ≤ stpR (evOf coordTab j i 0) (calOf coordTab j i 0) (Q.Tb Q.can.etaP) Q.can.r x'
    rw [le_stpR_iff (hst.pil j i x')]
    intro ℓ' hℓ'
    rw [← stopAtR_congr (x := x) (x' := x') fun b' t' ht' => hag (b', j, i, 0, ℓ', t') (by
      rw [key_lt]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hℓ'⟩⟩⟩)
      ⟨hr, Or.inl rfl, by rw [stg11_zero]; exact hℓ'.le.trans hℓ, ht'⟩]
    exact (le_stpR_iff (hst.pil j i x) ℓ).1 hℓ ℓ' hℓ'
  · obtain ⟨ea, eU⟩ := plan_congr hst hloc hr hAg
    refine ⟨hr', Or.inr ⟨rfl, by rw [← ea, ← eU]; exact hv⟩, ?_, ht⟩
    rw [stg11_one] at hℓ
    show ℓ ≤ stg11 Q x' j i 1
    rw [stg11_one]
    show ℓ ≤ stpR (evOf coordTab j i 1) (calOf coordTab j i 1)
      (Q.Tb (Q.can.etaV j (Q.can.act j x') (Q.can.Uset j x') i)) Q.can.r x'
    rw [← ea, ← eU, le_stpR_iff (hst.val j _ _ i x' (Pol.Uset_nonempty j x))]
    intro ℓ' hℓ'
    rw [← stopAtR_congr (x := x) (x' := x') fun b' t' ht' => hag (b', j, i, 1, ℓ', t') (by
      rw [key_lt]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hℓ'⟩⟩⟩)
      ⟨hr, Or.inr ⟨rfl, hv⟩, by rw [stg11_one]; exact hℓ'.le.trans hℓ, ht'⟩]
    exact (le_stpR_iff (hst.val j _ _ i x (Pol.Uset_nonempty j x)) ℓ).1 hℓ ℓ' hℓ'

variable (Q)

lemma need11_start (x : Slot K → ℝ) : need11 Q x slot0 :=
  ⟨fun j' hj' => absurd hj' (Nat.not_lt_zero _), Or.inl rfl, Nat.zero_le _, by norm_num [slot0]⟩

lemma need11_fin (x : Slot K → ℝ) (σ : Slot K) :
    {σ' | key σ' < key σ ∧ need11 Q x σ'}.Finite := by
  obtain ⟨b, j, i, m, ℓ, t⟩ := σ
  set L : ℕ := (range (j + 1) ×ˢ (univ : Finset (Fin K)) ×ˢ range 2).sup
    (fun q => stg11 Q x q.1 q.2.1 q.2.2) with hL
  refine ((univ : Finset Bool) ×ˢ range (j + 1) ×ˢ (univ : Finset (Fin K)) ×ˢ range 2 ×ˢ
    range (L + 1) ×ˢ range (2 ^ L)).finite_toSet.subset ?_
  rintro ⟨b', j', i', m', ℓ', t'⟩ ⟨hk, -, hval, hℓ, ht⟩
  dsimp only at hval hℓ ht
  have hj : j' ≤ j := by
    rw [key_lt] at hk
    rcases hk with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le
  have hm : m' < 2 := by
    rcases hval with h | ⟨h, -⟩ <;> omega
  have hℓL : ℓ' ≤ L := hℓ.trans (Finset.le_sup (f := fun q : ℕ × Fin K × ℕ =>
      stg11 Q x q.1 q.2.1 q.2.2) (b := (j', i', m')) (by simp; omega))
  have htL : t' < 2 ^ L := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) hℓL)
  simp only [coe_product, coe_univ, coe_range, Set.mem_prod, Set.mem_univ, Set.mem_Iio,
    true_and]
  omega

variable {Q}

lemma planSig_le_pi (j : ℕ) : Q.can.planSig j ≤ (inferInstance : MeasurableSpace (Slot K → ℝ)) :=
  obsSig_le fun h i m ℓ t _ => ⟨measurable_coordTab _, measurable_coordTab _⟩

lemma planM_can {θ s : Fin K → ℝ} (hA : Q.can.Adm θ s) (j : ℕ) : Pol.PlanM Q.can j :=
  ⟨fun i ℓ t => measurable_coordTab _, fun i ℓ t => measurable_coordTab _,
    fun a => planSig_le_pi j _ (hA.plan_act j a), fun V => planSig_le_pi j _ (hA.plan_U j V),
    fun z y => (hA.plan_p j z y).mono (planSig_le_pi j) le_rfl⟩

lemma need11_meas [Countable α] {θ s : Fin K → ℝ} (hA : Q.can.Adm θ s) (σ : Slot K) :
    MeasurableSet {x : Slot K → ℝ | need11 Q x σ} := by
  obtain ⟨b, j, i, m, ℓ, t⟩ := σ
  have h1 : ∀ (j : ℕ) (i : Fin K) ℓ t, Measurable (Q.can.Yev j i 1 ℓ t) ∧
      Measurable (Q.can.Ycal j i 1 ℓ t) := fun j i ℓ t =>
    ⟨measurable_coordTab _, measurable_coordTab _⟩
  have hreach : MeasurableSet (Q.can.reach j) :=
    Pol.reach_meas j fun j' _ => (planM_can hA j').acc_meas (h1 j')
  have hval : MeasurableSet {x : Slot K → ℝ | Val11 Q x j i m} :=
    (MeasurableSet.const (m = 0)).union ((MeasurableSet.const (m = 1)).inter
      ((planM_can hA j).active_meas i))
  have hstg : MeasurableSet {x : Slot K → ℝ | ℓ ≤ stg11 Q x j i m} := by
    by_cases hm : m = 0
    · have e : {x : Slot K → ℝ | ℓ ≤ stg11 Q x j i m} =
          {x | ℓ ≤ stpR (evOf coordTab j i 0) (calOf coordTab j i 0) (Q.Tb Q.can.etaP)
            Q.can.r x} := by
        ext x
        simp only [Set.mem_setOf_eq, stg11, hm, if_true]
        rfl
      rw [e]
      exact measurableSet_le measurable_const
        (measurable_stpR (fun _ _ => measurable_coordTab _) (fun _ _ => measurable_coordTab _))
    · have hcell : ∀ k : α × Finset (Fin K), MeasurableSet {x : Slot K → ℝ |
          ℓ ≤ stpR (evOf coordTab j i 1) (calOf coordTab j i 1)
            (Q.Tb (Q.can.etaV j k.1 k.2 i)) Q.can.r x} := fun k =>
        measurableSet_le measurable_const
          (measurable_stpR (fun _ _ => measurable_coordTab _) (fun _ _ => measurable_coordTab _))
      have hJ : ∀ k : α × Finset (Fin K),
          MeasurableSet {x : Slot K → ℝ | (Q.can.act j x, Q.can.Uset j x) = k} :=
        (planM_can hA j).cell
      have e : {x : Slot K → ℝ | ℓ ≤ stg11 Q x j i m} =
          ⋃ k : α × Finset (Fin K), ({x : Slot K → ℝ | (Q.can.act j x, Q.can.Uset j x) = k} ∩
            {x : Slot K → ℝ | ℓ ≤ stpR (evOf coordTab j i 1) (calOf coordTab j i 1)
              (Q.Tb (Q.can.etaV j k.1 k.2 i)) Q.can.r x}) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
        have hs : stg11 Q x j i m = stpR (evOf coordTab j i 1) (calOf coordTab j i 1)
            (Q.Tb (Q.can.etaV j (Q.can.act j x) (Q.can.Uset j x) i)) Q.can.r x := if_neg hm
        rw [hs]
        constructor
        · intro h
          exact ⟨_, rfl, h⟩
        · rintro ⟨k, rfl, h⟩
          exact h
      rw [e]
      exact MeasurableSet.iUnion fun k => (hJ k).inter (hcell k)
  exact hreach.inter (hval.inter (hstg.inter (MeasurableSet.const (t < 2 ^ ℓ))))

lemma stops11_of_adm [Countable α] {θ s : Fin K → ℝ} (hA : Q.can.Adm θ s) : Stops11 Q where
  pil j i x := ⟨stpR (evOf coordTab j i 0) (calOf coordTab j i 0) (Q.Tb Q.can.etaP) Q.can.r x,
    stpR_spec (Ye := evOf coordTab j i 0) (Yc := calOf coordTab j i 0) Q.can.etaP_pos
      (Pol.r_pos hA) (hA.tok _) x⟩
  val j a V i x hV := ⟨stpR (evOf coordTab j i 1) (calOf coordTab j i 1)
      (Q.Tb (Q.can.etaV j a V i)) Q.can.r x,
    stpR_spec (Ye := evOf coordTab j i 1) (Yc := calOf coordTab j i 1)
      (Q.can.etaV_pos hA.δ_pos j a hV i) (Pol.r_pos hA) (hA.tok _) x⟩

/-- The request rule of the attempt-loop policy satisfies the requirements of the
program-counter construction, for an admissible policy with a local planner. -/
theorem need11_req [Countable α] {θ s : Fin K → ℝ} (hA : Q.can.Adm θ s) (hloc : PlanLocal Q) :
    Req (need11 Q) where
  localN := need11_localN (stops11_of_adm hA) hloc
  fin := need11_fin Q
  start := need11_start Q
  meas := need11_meas hA
  succ x b h i m ℓ t hN := ⟨hN.1, hN.2.1, hN.2.2.1, lt_trans (Nat.lt_succ_self t) hN.2.2.2⟩

/-- A planner that proposes the same portfolio on every table is local. -/
lemma planLocal_const (h : ∀ j x x', Q.pact j x = Q.pact j x' ∧ Q.pU j x = Q.pU j x' ∧
    Q.pp j x = Q.pp j x') : PlanLocal Q := fun j x x' _ _ => h j x x'

/-- **A planner that is a function of the pilot centres of the current and the earlier
attempts is local.** -/
lemma planLocal_of_pilots (hst : Stops11 Q)
    (h : ∀ j x x', (∀ j', j' ≤ j → ∀ i, Q.can.pc j' i x = Q.can.pc j' i x') →
      Q.pact j x = Q.pact j x' ∧ Q.pU j x = Q.pU j x' ∧ Q.pp j x = Q.pp j x') :
    PlanLocal Q := fun j x x' hr hag =>
  h j x x' fun j' hj' i =>
    (pilot_congr hst (reach_mono11 hj' hr)
      (ag_mono ((Nat.lt_or_eq_of_le hj').imp id fun e => ⟨e, le_rfl⟩) hag) i).2

/-- The side conditions `Adm` transfer from the space of tables to any table over `Ω`. -/
lemma adm_on {θ s : Fin K → ℝ} (hA : Q.can.Adm θ s) {Ω : Type*} (Z : Slot K → Ω → ℝ) :
    (Q.on Z).Adm θ s := by
  have hG : ∀ j, MeasurableSpace.comap (fun ω σ => Z σ ω) (Q.can.planSig j) ≤
      (Q.on Z).planSig j := fun j => by
    rw [MeasurableSpace.comap_le_iff_le_map]
    exact obsSig_le fun h i m ℓ t hD =>
      ⟨fun u hu => (obsSig_ev (Yev := evOf Z) (Ycal := calOf Z) hD i ℓ t) hu,
        fun u hu => (obsSig_cal (Yev := evOf Z) (Ycal := calOf Z) hD i ℓ t) hu⟩
  exact
    { ε_pos := hA.ε_pos
      ε_le := hA.ε_le
      δ_pos := hA.δ_pos
      δ_le := hA.δ_le
      θ_mem := hA.θ_mem
      s_mem := hA.s_mem
      fb_mem := hA.fb_mem
      tok := hA.tok
      plan_act := fun j a => hG j _ ⟨_, hA.plan_act j a, rfl⟩
      plan_U := fun j V => hG j _ ⟨_, hA.plan_U j V, rfl⟩
      plan_p := fun j z y u hu => hG j _ ⟨_, hA.plan_p j z y hu, rfl⟩ }

variable (Q)

open Classical in
/-- **The cost functional of `thm:c11-total` is the number of requested slots**:
`∑_j 1{H > j} · (pilot observations + validation observations of attempt j)`. -/
theorem need11_count {Ω : Type*} (Z : Slot K → Ω → ℝ) (ω : Ω) :
    ∑' σ : Slot K, (if need11 Q (fun σ => Z σ ω) σ then (1 : ℝ≥0∞) else 0) =
      ∑' j, ((Q.on Z).reach j).indicator ((Q.on Z).cost j) ω := by
  set x : Slot K → ℝ := fun σ => Z σ ω with hx
  have inner : ∀ (b : Bool) (j : ℕ) (i : Fin K) (m : ℕ),
      ∑' ℓ : ℕ, ∑' t : ℕ, (if need11 Q x (b, j, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0)
        = if (x ∈ Q.can.reach j ∧ Val11 Q x j i m)
          then ((∑ ℓ ∈ range (stg11 Q x j i m + 1), 2 ^ ℓ : ℕ) : ℝ≥0∞) else 0 := by
    intro b j i m
    by_cases hP : x ∈ Q.can.reach j ∧ Val11 Q x j i m
    · rw [if_pos hP, ← tsum_stages]
      refine tsum_congr fun ℓ => tsum_congr fun t => ?_
      have e : need11 Q x (b, j, i, m, ℓ, t) ↔ (ℓ ≤ stg11 Q x j i m ∧ t < 2 ^ ℓ) :=
        ⟨fun hN => ⟨hN.2.2.1, hN.2.2.2⟩, fun hN => ⟨hP.1, hP.2, hN.1, hN.2⟩⟩
      simp only [e]
    · have : ∀ ℓ t : ℕ, (if need11 Q x (b, j, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) = 0 :=
        fun ℓ t => if_neg fun hN => hP ⟨hN.1, hN.2.1⟩
      rw [if_neg hP]
      simp [this]
  have step : ∀ (j : ℕ) (i : Fin K) (m : ℕ),
      ∑' b : Bool, ∑' ℓ : ℕ, ∑' t : ℕ,
        (if need11 Q x (b, j, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) =
      if (x ∈ Q.can.reach j ∧ Val11 Q x j i m)
        then ((∑ ℓ ∈ range (stg11 Q x j i m + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) else 0 := by
    intro j i m
    simp_rw [inner]
    rw [tsum_fintype, Fintype.sum_bool]
    by_cases hP : x ∈ Q.can.reach j ∧ Val11 Q x j i m
    · simp only [if_pos hP]
      push_cast
      rw [← two_mul, mul_sum]
    · simp only [if_neg hP, add_zero]
  have hm : ∀ (j : ℕ) (i : Fin K),
      ∑' m : ℕ, (if (x ∈ Q.can.reach j ∧ Val11 Q x j i m)
        then ((∑ ℓ ∈ range (stg11 Q x j i m + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) else 0) =
      (if x ∈ Q.can.reach j then (Q.can.pobs j i x : ℝ≥0∞) else 0) +
        (if (x ∈ Q.can.reach j ∧ (i ∉ Q.S (Q.can.act j x) ∨ i ∈ Q.can.Uset j x))
          then (Q.can.vobs j i x : ℝ≥0∞) else 0) := by
    intro j i
    rw [tsum_eq_sum (s := range 2) (fun m hm => if_neg (fun hc => hm (by
      rcases hc.2 with h | ⟨h, -⟩ <;> simp [h]))), sum_range_succ, sum_range_one]
    congr 1
    · by_cases hr : x ∈ Q.can.reach j
      · rw [if_pos ⟨hr, Or.inl rfl⟩, if_pos hr, stg11_zero]
        rfl
      · rw [if_neg (fun hc => hr hc.1), if_neg hr]
    · by_cases hr : x ∈ Q.can.reach j ∧ (i ∉ Q.S (Q.can.act j x) ∨ i ∈ Q.can.Uset j x)
      · rw [if_pos ⟨hr.1, Or.inr ⟨rfl, hr.2⟩⟩, if_pos hr, stg11_one]
        rfl
      · rw [if_neg hr, if_neg]
        rintro ⟨h1, h2 | ⟨-, h2⟩⟩
        · exact absurd h2 one_ne_zero
        · exact hr ⟨h1, h2⟩
  calc ∑' σ : Slot K, (if need11 Q x σ then (1 : ℝ≥0∞) else 0)
      = ∑' (b : Bool) (j : ℕ) (i : Fin K) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if need11 Q x (b, j, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) := by
        simp_rw [ENNReal.tsum_prod']
    _ = ∑' (j : ℕ) (b : Bool) (i : Fin K) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if need11 Q x (b, j, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        ENNReal.tsum_comm
    _ = ∑' (j : ℕ) (i : Fin K) (b : Bool) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if need11 Q x (b, j, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun j => ENNReal.tsum_comm
    _ = ∑' (j : ℕ) (i : Fin K) (m : ℕ) (b : Bool) (ℓ : ℕ) (t : ℕ),
          (if need11 Q x (b, j, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun j => tsum_congr fun i => ENNReal.tsum_comm
    _ = ∑' j, ((Q.on Z).reach j).indicator ((Q.on Z).cost j) ω := by
        refine tsum_congr fun j => ?_
        rw [tsum_fintype]
        simp_rw [step, hm]
        rw [sum_add_distrib]
        by_cases hr : x ∈ Q.can.reach j
        · have hr' : ω ∈ (Q.on Z).reach j := hr
          rw [Set.indicator_of_mem hr']
          show _ = ∑ i, ((Q.on Z).pobs j i ω : ℝ≥0∞) +
            ∑ i, Set.indicator {ω | i ∉ (Q.on Z).S ((Q.on Z).act j ω) ∨ i ∈ (Q.on Z).Uset j ω}
              (fun ω => ((Q.on Z).vobs j i ω : ℝ≥0∞)) ω
          congr 1
          · exact sum_congr rfl fun i _ => by rw [if_pos hr]; rfl
          · refine sum_congr rfl fun i _ => ?_
            by_cases hv : i ∉ Q.S (Q.can.act j x) ∨ i ∈ Q.can.Uset j x
            · have hv' : ω ∈ {ω | i ∉ (Q.on Z).S ((Q.on Z).act j ω) ∨ i ∈ (Q.on Z).Uset j ω} :=
                hv
              rw [if_pos ⟨hr, hv⟩, Set.indicator_of_mem hv']
              rfl
            · have hv' : ω ∉ {ω | i ∉ (Q.on Z).S ((Q.on Z).act j ω) ∨ i ∈ (Q.on Z).Uset j ω} :=
                hv
              rw [if_neg (fun hc => hv hc.2), Set.indicator_of_notMem hv']
        · have hr' : ω ∉ (Q.on Z).reach j := hr
          rw [Set.indicator_of_notMem hr']
          simp [hr]

end rule11

/-! ### `thm:c11-total` for the sequentially executed attempt-loop policy -/

section main11

open JointRootCert.FinalC11

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*} [Countable α]
  {μ : Measure Ω} {θ s : Fin K → ℝ} {𝒢 : Filtration ℕ m0}

/-- The attempt-loop policy on the table realised by its own sequential run. -/
def pol11 (Q : Planner K α) (θ : Fin K → ℝ) (Y : ℕ → Ω → ℝ) : Pol Ω K α :=
  Q.on (seqTab θ Y (polTau (need11 Q) θ Y))

/-- **The conclusion of `thm:c11-total` for the sequentially executed attempt-loop policy** in
a sequential experiment `(I, Y)`; `P = pol11` is the policy on the realised table:
1. `RunFacts`: the request times are a faithful schedule, injective on executed slots, and the
   executed steps are exactly the steps before the policy returns;
2. `δ`-safety: `P(some made attempt accepts an ε-incorrect action) ≤ δ`;
3. the policy returns almost surely; 4. `P(H > j) ≤ (1/8)^j`; 5. `E H ≤ 8/7`;
6. on every path the number of sequential observations is the cost functional
   `∑_j 1{H > j} · cost_j`;
7. `eq:c11-total-cost` and 8. `eq:c11-order` (with the additive `1`, see the audit) for
   `N_init + E[number of sequential observations]`. -/
def SeqC11Result (μ : Measure Ω) (Q : Planner K α) (θ s : Fin K → ℝ) (𝒢 : Filtration ℕ m0)
    (Ninit : ℝ) (I : ℕ → Ω → Fin K) (Y : ℕ → Ω → ℝ) : Prop :=
  RunFacts (need11 Q) 𝒢 θ I Y ∧
  μ (⋃ j, (pol11 Q θ Y).reach j ∩ {ω | (pol11 Q θ Y).Acc j ω ∧
      NewDF.Incorrect θ Q.ε (Q.S ((pol11 Q θ Y).act j ω))}) ≤ ENNReal.ofReal Q.δ ∧
  μ (⋂ j, (pol11 Q θ Y).reach j) = 0 ∧
  (∀ j, μ ((pol11 Q θ Y).reach j) ≤ ENNReal.ofReal ((1 / 8) ^ j)) ∧
  ∫⁻ ω, (pol11 Q θ Y).attempts ω ∂μ ≤ ENNReal.ofReal (8 / 7) ∧
  (∀ ω, polSteps (need11 Q) θ Y ω =
    ∑' j, ((pol11 Q θ Y).reach j).indicator ((pol11 Q θ Y).cost j) ω) ∧
  ∫⁻ ω, (ENNReal.ofReal Ninit + polSteps (need11 Q) θ Y ω) ∂μ ≤
    ENNReal.ofReal (Ninit + 16 / 7 * (pol11 Q θ Y).SB s +
      1024 / 7 * (pol11 Q θ Y).SD s * Real.log (2 / Q.δ) +
      2048 * Real.log 2 / 49 * (pol11 Q θ Y).SD s) ∧
  ∫⁻ ω, (ENNReal.ofReal Ninit + polSteps (need11 Q) θ Y ω) ∂μ ≤
    ENNReal.ofReal (Ninit + 12000 * 32768 * ((∑ i, s i / Q.ε ^ 2 + K / Q.ε) *
      (1 + Real.log (K / Q.δ) + Real.log (1 / Q.ε))))

/-- **`thm:c11-total` for the sequentially executed attempt-loop policy, in any sequential
experiment driven by it.**  `Q` is the policy data with a planner that is a function of the
table; `hA`: the deterministic side conditions of `FinalC11` (ranges, admissible budgets, the
planner measurable in the planning history); `hloc`: the planner is local (`PlanLocal`: its
proposal depends only on entries the run has observed when it plans).  `(I, Y)` is a sequential
experiment (`SeqExp`, `SeqVar`) whose coordinates are those asked for by the program counter of
the policy (`hdrv`).  No schedule hypothesis.  Composition: `need11_req`, `runFacts`, the
contracts of `FinalGap.seq_epochContract`/`seq_epochCostContract`, `adm_on`,
`FinalC11.Pol.c11_total`, `c11_total_order` (with `E₀ = Ω`), and the cost identity
`need11_count`, `tsum_exec_eq_steps`. -/
theorem c11_total_driven [IsProbabilityMeasure μ] (Q : Planner K α)
    (hA : Q.can.Adm θ s) (hloc : PlanLocal Q)
    {I : ℕ → Ω → Fin K} {Y : ℕ → Ω → ℝ}
    (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y) {Ninit : ℝ} (hNi : 0 ≤ Ninit)
    (hdrv : ∀ n ω, I n ω = arm (need11 Q) (pad θ) (fun k => Y k ω) n) :
    SeqC11Result μ Q θ s 𝒢 Ninit I Y := by
  have hN := need11_req hA hloc
  have rf : RunFacts (need11 Q) 𝒢 θ I Y := runFacts hN hE.adapted hdrv
  have hθ := hA.θ_mem
  have hC := seq_epochContract hθ hE rf.sched
  have hK := seq_epochCostContract hθ (fun i => (hA.s_mem i).1) hE hV rf.sched
  have hA' : (pol11 Q θ Y).Adm θ s := adm_on hA _
  have hcount : ∀ ω, polSteps (need11 Q) θ Y ω =
      ∑' j, ((pol11 Q θ Y).reach j).indicator ((pol11 Q θ Y).cost j) ω := fun ω => by
    classical
    rw [← rf.count ω]
    show _ = ∑' j, ((Q.on (seqTab θ Y (polTau (need11 Q) θ Y))).reach j).indicator
      ((Q.on (seqTab θ Y (polTau (need11 Q) θ Y))).cost j) ω
    rw [← need11_count Q (seqTab θ Y (polTau (need11 Q) θ Y)) ω]
    refine tsum_congr fun σ => ?_
    by_cases h : polTau (need11 Q) θ Y σ ω ≠ ⊤
    · rw [if_pos h, if_pos ((rf.faithful ω σ).1 h)]
    · rw [if_neg h, if_neg (fun hN' => h ((rf.faithful ω σ).2 hN'))]
  obtain ⟨h1, h2, h3, h4, h5⟩ := Pol.c11_total (P := pol11 Q θ Y) hA' hC hK (E0 := Set.univ)
    (fun _ _ _ _ => MeasurableSet.univ) hNi
  have h6 := (Pol.c11_total_order (P := pol11 Q θ Y) hA' hC hK (E0 := Set.univ)
    (fun _ _ _ _ => MeasurableSet.univ) hNi).1
  simp only [Measure.restrict_univ, measure_univ, mul_one] at h5 h6
  have htau : ∀ ω, ENNReal.ofReal Ninit + polSteps (need11 Q) θ Y ω =
      (pol11 Q θ Y).tau Ninit ω := fun ω => by rw [hcount ω]; rfl
  refine ⟨rf, h1, by simpa using h2, fun j => by simpa using h3 j, by simpa using h4, hcount,
    ?_, ?_⟩
  · exact (lintegral_congr htau).trans_le h5
  · exact (lintegral_congr htau).trans_le h6

/-- **`thm:c11-total` for the sequentially executed attempt-loop policy on a potential-outcome
environment; no schedule hypothesis** (the setting of `SeqSched.main_gap_exact_sequential`). -/
theorem c11_total_sequential [IsProbabilityMeasure μ] (Q : Planner K α)
    (hA : Q.can.Adm θ s) (hloc : PlanLocal Q)
    {R : ℕ → Fin K → Ω → ℝ} (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ n i ω, R n i ω ∈ Set.Icc (0 : ℝ) 1)
    (hRmean : ∀ n i, μ[R n i | 𝒢 n] =ᵐ[μ] fun _ => θ i)
    (hRvar : ∀ n i, μ[fun ω => (R n i ω - θ i) ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => s i)
    {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqExp μ θ 𝒢 (polI (need11 Q) θ R) (polY (need11 Q) θ R) ∧
    SeqVar μ θ s 𝒢 (polI (need11 Q) θ R) (polY (need11 Q) θ R) ∧
    SeqC11Result μ Q θ s 𝒢 Ninit (polI (need11 Q) θ R) (polY (need11 Q) θ R) := by
  obtain ⟨hE, hV, hdrv⟩ := pot_seq (need11_req hA hloc) hA.θ_mem hRm hRr hRmean hRvar
  exact ⟨hE, hV, c11_total_driven Q hA hloc hE hV hNi hdrv⟩

/-- **`thm:c11-total` for independent streams read sequentially** (each pull returns the next
unread entry of the terminal's stream; `SeqSchedb.stream_seqExp`). -/
theorem c11_total_streams_sequential [IsProbabilityMeasure μ] (Q : Planner K α)
    (hA : Q.can.Adm θ s) (hloc : PlanLocal Q) {Z : Fin K → ℕ → Ω → ℝ}
    (hZ : ∀ i k, Measurable (Z i k)) (hZr : ∀ i k ω, Z i k ω ∈ Set.Icc (0 : ℝ) 1)
    (hInd : iIndepFun (fun q : Fin K × ℕ => Z q.1 q.2) μ)
    (hmean : ∀ i k, ∫ ω, Z i k ω ∂μ = θ i)
    (hvar : ∀ i k, ∫ ω, (Z i k ω - θ i) ^ 2 ∂μ ≤ s i) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqC11Result μ Q θ s
      (SeqSchedb.natF (need11 Q) θ Z (SeqSchedb.measurable_strY (need11_req hA hloc) hZ))
      Ninit (SeqSchedb.strI (need11 Q) θ Z) (SeqSchedb.strY (need11 Q) θ Z) :=
  c11_total_driven Q hA hloc
    (SeqSchedb.stream_seqExp (need11_req hA hloc) hA.θ_mem hZ hZr hInd hmean)
    (SeqSchedb.stream_seqVar (need11_req hA hloc) hA.θ_mem (fun i => (hA.s_mem i).1) hZ hZr
      hInd hvar) hNi (fun n ω => rfl)

/-- The fallback-only planner (its proposal is never valid, so every attempt uses the fallback
portfolio), with the canonical stage budgets `Tstd`. -/
def fbPlanner (S : α → Finset (Fin K)) (fb : Fin K → α) (ε δ : ℝ) : Planner K α where
  S := S
  fb := fb
  Tb := Tstd
  pact := fun _ _ => fb 0
  pU := fun _ _ => ∅
  pp := fun _ _ _ _ => 0
  ε := ε
  δ := δ

lemma fbPlanner_local (S : α → Finset (Fin K)) (fb : Fin K → α) (ε δ : ℝ) :
    PlanLocal (fbPlanner S fb ε δ) :=
  planLocal_const fun _ _ _ => ⟨rfl, rfl, rfl⟩

lemma fbPlanner_adm (S : α → Finset (Fin K)) (fb : Fin K → α) (hfb : ∀ y, y ∈ S (fb y))
    {θ s : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (fbPlanner S fb ε δ).can.Adm θ s where
  ε_pos := hε
  ε_le := hε1
  δ_pos := hδ
  δ_le := hδ1
  θ_mem := hθ
  s_mem := hs
  fb_mem := hfb
  tok := fun η => tok_std η
  plan_act := fun j a => @MeasurableSet.const _ ((fbPlanner S fb ε δ).can.planSig j) (fb 0 = a)
  plan_U := fun j V =>
    @MeasurableSet.const _ ((fbPlanner S fb ε δ).can.planSig j) ((∅ : Finset (Fin K)) = V)
  plan_p := fun _ _ _ => measurable_const

/-- **`thm:c11-total` for the sequentially executed attempt-loop policy on the Bernoulli
sequential environment** (fallback-only planner): no hypothesis beyond the parameters, so the
hypotheses of `c11_total_sequential` are jointly satisfiable. -/
theorem c11_total_sequential_bernoulli (S : α → Finset (Fin K)) (fb : Fin K → α)
    (hfb : ∀ y, y ∈ S (fb y)) {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqC11Result (bernSpace θ) (fbPlanner S fb ε δ) θ (fun i => θ i * (1 - θ i)) bernG Ninit
      (polI (need11 (fbPlanner S fb ε δ)) θ bernR)
      (polY (need11 (fbPlanner S fb ε δ)) θ bernR) := by
  have hA := fbPlanner_adm S fb hfb hθ (bern_var_range hθ) hε hε1 hδ hδ1
  have hloc := fbPlanner_local S fb ε δ
  have hRm : ∀ n (i : Fin K), Measurable[(bernG (K := K)) (n + 1)] (bernR n i) := fun n i =>
    measurable_sig bernObs (S := {σ : Slot K | σ.2.1 < n + 1}) (Nat.lt_succ_self n)
  obtain ⟨hE, hV⟩ := bern_seqExp hθ (I := polI (need11 (fbPlanner S fb ε δ)) θ bernR)
    (polI_pred (need11_req hA hloc) hRm)
  exact c11_total_driven _ hA hloc hE hV hNi (polI_eq bernR)

end main11

end

end JointRootCert.SeqSched11
