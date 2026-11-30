/-
The sequential execution of the gap-exact policy (`thm:c12`, `thm:c13`, `thm:main-gap-exact`):
the schedule of the manuscript's own policy inside a sequential adaptive experiment.

`FinalGap` proves the gap-exact chain for the sequential model `SeqExp` *for any given schedule*
(`Sched`), with `Faithful` as a further hypothesis for the cost.  Here the schedule is
constructed and both are derived.

Construction.
* `key`: the order in which the policy issues its requests (epoch, round, coordinate, stage,
  calibration block before evaluation block, index).
* `Req N`: what is needed from a request rule `N x σ` ("the table policy run on the table `x`
  reads slot `σ`"): non-anticipation in the sharp form (decided by the *requested* entries
  before `σ`), finitely many requests before any slot, measurability.
* `run`/`pc`/`tab`/`arm`/`time`: the program counter.  After each response the policy stores
  it in its table and moves to the next slot requested on the current table (`nxt`); `none`
  means it has returned.  This fixes the coordinate rule (`arm`) and the request times (`time`).
* Pathwise facts: requests are executed in increasing order (`pc_mono`), no slot twice
  (`pc_inj`, `time_injOn`), the steps of the policy are an initial segment of the global steps
  (`pc_none_of_le`), **executed = requested on the final table** (`time_ne_top_iff_need`), the
  number of executed slots is the number of steps (`tsum_exec_eq_steps`), and the program
  counter does not depend on the padding of unexecuted slots (`pc_pad_indep`; hence the policy
  does not use `θ`: `polI_theta_indep`, `polTau_theta_indep`).
* In a sequential experiment: `polTau` is a `FinalGap.Sched` (`polTau_sched`) and is faithful
  (`polTau_faithful`); `RunFacts` collects the structural facts.
* `polI`/`polY`: the policy driving a potential-outcome environment (`pot_seq`).

Request rules.
* `need13` (restart policy of `thm:c13`, = `FinalGap.Needed` on the coordinate table),
  `need13_req`; `need13_congr`, `dec13_congr`: requests and decisions depend only on the
  requested entries.
* `need12` (single-epoch policy of `thm:c12`), `need12_req`, `need12_count`.

Final theorems (no schedule hypothesis; cost = number of sequential observations `polSteps`).
* `main_gap_exact_driven` (any sequential experiment whose coordinates are the policy's),
  `main_gap_exact_sequential` (potential-outcome environment), and
  `main_gap_exact_sequential_bernoulli`; `c13_total_driven` (`eq:c13-total`).
* `c12_sequential_driven`, `c12_sequential`, `c12_sequential_bernoulli`
  (`thm:c12-safe`(3), `thm:c12-finite`, `thm:c12-cost`).
Independent streams read in the order of the pulls are in `SeqSchedb`.

Modelling notes.  After the policy has returned, the coordinate rule is the constant `0`
(the environment goes on, those steps are not steps of the policy and are not counted).
The safety clauses are those of `FinalGap.MainGapClaim`, stated for the table policy on the
realised table `seqTab`; `RunFacts.faithful`, `RunFacts.resp` and `dec13_congr` say that this
table policy reads exactly the responses received by the sequential run.  The attempt-loop
policy `FinalC11.Pol` (`thm:c11-total`) is not treated here.
-/
import JointRootCert.FinalGap
import JointRootCert.FinalC11

universe u

namespace JointRootCert.SeqSched

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewC12 JointRootCert.NewC10 JointRootCert.CloseC12 JointRootCert.FinalGap

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

/-! ## The request order on slots -/

section order

variable {K : ℕ}

/-- The order in which the policy issues its requests: epoch `h`, round `m`, coordinate `i`,
stage `ℓ`, calibration block before evaluation block, index `t` (lexicographic). -/
abbrev Key (K : ℕ) : Type := ℕ ×ₗ ℕ ×ₗ Fin K ×ₗ ℕ ×ₗ Bool ×ₗ ℕ

/-- The position of a slot `(b, h, i, m, ℓ, t)` in the request order. -/
def key (σ : Slot K) : Key K :=
  toLex (σ.2.1, toLex (σ.2.2.2.1, toLex (σ.2.2.1, toLex (σ.2.2.2.2.1, toLex (σ.1, σ.2.2.2.2.2)))))

lemma key_lt (a b : Slot K) : key a < key b ↔
    a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ (a.2.2.2.1 < b.2.2.2.1 ∨ a.2.2.2.1 = b.2.2.2.1 ∧
      (a.2.2.1 < b.2.2.1 ∨ a.2.2.1 = b.2.2.1 ∧ (a.2.2.2.2.1 < b.2.2.2.2.1 ∨
        a.2.2.2.2.1 = b.2.2.2.2.1 ∧ (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.2.2.2.2 < b.2.2.2.2.2)))) := by
  simp only [key, Prod.Lex.toLex_lt_toLex]

lemma key_injective : Function.Injective (key (K := K)) := by
  rintro ⟨b, h, i, m, ℓ, t⟩ ⟨b', h', i', m', ℓ', t'⟩ hk
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
  subst h1 h2 h3 h4 h5 h6
  rfl

/-- The first request: the first calibration observation of stage `0` of the call of coordinate
`0` in round `0` of epoch `0`. -/
def slot0 [NeZero K] : Slot K := (false, 0, 0, 0, 0, 0)

lemma key_slot0_le [NeZero K] (σ : Slot K) : key (slot0 (K := K)) ≤ key σ := by
  rw [← not_lt, key_lt]
  obtain ⟨b, h, i, m, ℓ, t⟩ := σ
  simp [slot0]

end order

/-! ## The program counter of a request rule, pathwise

`N x σ`: "the table policy, run on the table `x`, requests slot `σ`".  The sequential policy
keeps the table of the responses received so far (padded) and a program counter; after each
response it moves the counter to the next requested slot of the *current* table. -/

section machine

variable {K : ℕ} [NeZero K]

/-- What the construction needs from a request rule `N`. -/
structure Req (N : (Slot K → ℝ) → Slot K → Prop) : Prop where
  /-- non-anticipation: whether `σ` is requested is decided by the entries of the requested
  slots before `σ` -/
  localN : ∀ x x' σ, (∀ σ', key σ' < key σ → N x σ' → x σ' = x' σ') → N x σ → N x' σ
  /-- finitely many requests before any slot -/
  fin : ∀ x σ, {σ' | key σ' < key σ ∧ N x σ'}.Finite
  /-- the first slot is always requested -/
  start : ∀ x, N x slot0
  meas : ∀ σ, MeasurableSet {x | N x σ}
  /-- blocks are requested from their first observation on -/
  succ : ∀ x b h i m ℓ t, N x (b, h, i, m, ℓ, t + 1) → N x (b, h, i, m, ℓ, t)

lemma Req.local_ {N : (Slot K → ℝ) → Slot K → Prop} (hN : Req N) (x x' : Slot K → ℝ)
    (σ : Slot K) (h : ∀ σ', key σ' < key σ → x σ' = x' σ') (hσ : N x σ) : N x' σ :=
  hN.localN x x' σ (fun σ' hσ' _ => h σ' hσ') hσ

variable (N : (Slot K → ℝ) → Slot K → Prop)

open Classical in
/-- The next requested slot after `σ` on the table `x` (`none`: the policy has returned). -/
def nxt (x : Slot K → ℝ) (σ : Slot K) : Option (Slot K) :=
  if h : ∃ σ', key σ < key σ' ∧ N x σ' then
    some ((InvImage.wf key wellFounded_lt).min {σ' | key σ < key σ' ∧ N x σ'} h)
  else none

variable {N}

lemma nxt_eq_some_iff {x : Slot K → ℝ} {σ σ' : Slot K} :
    nxt N x σ = some σ' ↔ key σ < key σ' ∧ N x σ' ∧
      ∀ σ'', key σ < key σ'' → N x σ'' → key σ' ≤ key σ'' := by
  classical
  unfold nxt
  split_ifs with h
  · have hm := (InvImage.wf key wellFounded_lt).min_mem {σ' | key σ < key σ' ∧ N x σ'} h
    have hmin := fun a ha =>
      (InvImage.wf key wellFounded_lt).not_lt_min {σ' | key σ < key σ' ∧ N x σ'} (x := a) ha
    constructor
    · intro e
      rw [Option.some.injEq] at e
      rw [← e]
      exact ⟨hm.1, hm.2, fun a h1 h2 => not_lt.1 (hmin a ⟨h1, h2⟩)⟩
    · rintro ⟨h1, h2, h3⟩
      rw [Option.some.injEq]
      exact key_injective (le_antisymm (not_lt.1 (hmin σ' ⟨h1, h2⟩)) (h3 _ hm.1 hm.2))
  · constructor
    · intro e; exact absurd e (by simp)
    · rintro ⟨h1, h2, -⟩; exact absurd ⟨σ', h1, h2⟩ h

lemma nxt_eq_none_iff {x : Slot K → ℝ} {σ : Slot K} :
    nxt N x σ = none ↔ ∀ σ', key σ < key σ' → ¬ N x σ' := by
  classical
  unfold nxt
  split_ifs with h
  · constructor
    · intro e; exact absurd e (by simp)
    · intro h'; obtain ⟨σ', h1, h2⟩ := h; exact absurd h2 (h' σ' h1)
  · constructor
    · intro _ σ' h1 h2; exact h ⟨σ', h1, h2⟩
    · intro _; rfl

variable (N)

open Classical in
/-- **The sequential execution of a request rule** on the stream `y` of observed responses
(`y n` is the response received at global step `n`), with padding `p`: the state after `n`
steps is the padded table of the responses received so far and the program counter (the slot
executed at step `n`; `none` once the policy has returned). -/
def run (p : Slot K → ℝ) (y : ℕ → ℝ) : ℕ → (Slot K → ℝ) × Option (Slot K)
  | 0 => (p, some slot0)
  | n + 1 =>
    ((fun σ => if (run p y n).2 = some σ then y n else (run p y n).1 σ),
      (run p y n).2.bind
        (nxt N (fun σ => if (run p y n).2 = some σ then y n else (run p y n).1 σ)))

/-- The table of the responses received before step `n`. -/
def tab (p : Slot K → ℝ) (y : ℕ → ℝ) (n : ℕ) : Slot K → ℝ := (run N p y n).1

/-- The slot executed at step `n` (`none`: the policy has returned). -/
def pc (p : Slot K → ℝ) (y : ℕ → ℝ) (n : ℕ) : Option (Slot K) := (run N p y n).2

/-- The coordinate queried at step `n` (coordinate `0` after the return; those steps are not
steps of the policy). -/
def arm (p : Slot K → ℝ) (y : ℕ → ℝ) (n : ℕ) : Fin K :=
  match pc N p y n with
  | some σ => σ.2.2.1
  | none => 0

open Classical in
/-- The step at which slot `σ` is executed (`⊤`: never). -/
def time (p : Slot K → ℝ) (y : ℕ → ℝ) (σ : Slot K) : WithTop ℕ :=
  if h : ∃ n, pc N p y n = some σ then ((Nat.find h : ℕ) : WithTop ℕ) else ⊤

open Classical in
/-- The final table: the response of the step executing `σ`, the padding if there is none. -/
def fin (p : Slot K → ℝ) (y : ℕ → ℝ) (σ : Slot K) : ℝ :=
  if h : ∃ n, pc N p y n = some σ then y (Nat.find h) else p σ

variable {N} {p : Slot K → ℝ} {y : ℕ → ℝ}

lemma pc_zero : pc N p y 0 = some slot0 := rfl

lemma tab_zero : tab N p y 0 = p := rfl

open Classical in
lemma tab_succ (n : ℕ) (σ : Slot K) :
    tab N p y (n + 1) σ = if pc N p y n = some σ then y n else tab N p y n σ := rfl

lemma pc_succ (n : ℕ) : pc N p y (n + 1) = (pc N p y n).bind (nxt N (tab N p y (n + 1))) := rfl

lemma pc_succ_some {n : ℕ} {σ' : Slot K} (h : pc N p y (n + 1) = some σ') :
    ∃ σ, pc N p y n = some σ ∧ nxt N (tab N p y (n + 1)) σ = some σ' := by
  rw [pc_succ] at h
  exact Option.bind_eq_some_iff.1 h

lemma pc_none_succ {n : ℕ} (h : pc N p y n = none) : pc N p y (n + 1) = none := by
  rw [pc_succ, h]; rfl

/-- After the return the policy stays returned: the steps of the policy are an initial segment
of the global steps. -/
lemma pc_none_of_le {n k : ℕ} (h : pc N p y n = none) (hk : n ≤ k) : pc N p y k = none := by
  induction hk with
  | refl => exact h
  | step _ ih => exact pc_none_succ ih

/-- Requests are executed in increasing request order. -/
lemma pc_mono : ∀ (n j : ℕ) (a b : Slot K), j < n → pc N p y j = some a → pc N p y n = some b →
    key a < key b := by
  intro n
  induction n with
  | zero => intro j a b hj; omega
  | succ n ih =>
    intro j a b hj ha hb
    obtain ⟨σ, hσ, hnx⟩ := pc_succ_some hb
    have h1 := (nxt_eq_some_iff.1 hnx).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
    · exact (ih j a σ hj' ha hσ).trans h1
    · subst hj'
      rw [ha] at hσ
      rw [Option.some.injEq] at hσ
      rw [hσ]; exact h1

/-- No slot is executed twice. -/
lemma pc_inj {j n : ℕ} {a : Slot K} (hj : pc N p y j = some a) (hn : pc N p y n = some a) :
    j = n := by
  rcases lt_trichotomy j n with h | h | h
  · exact absurd (pc_mono n j a a h hj hn) (lt_irrefl _)
  · exact h
  · exact absurd (pc_mono j n a a h hn hj) (lt_irrefl _)

lemma tab_exec : ∀ (n j : ℕ) (σ : Slot K), j < n → pc N p y j = some σ →
    tab N p y n σ = y j := by
  intro n
  induction n with
  | zero => intro j σ hj; omega
  | succ n ih =>
    intro j σ hj hσ
    rw [tab_succ]
    by_cases hn : pc N p y n = some σ
    · rw [if_pos hn, pc_inj hσ hn]
    · rw [if_neg hn]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
      · exact ih j σ hj' hσ
      · subst hj'; exact absurd hσ hn

lemma tab_pad : ∀ (n : ℕ) (σ : Slot K), (∀ j, j < n → pc N p y j ≠ some σ) →
    tab N p y n σ = p σ := by
  intro n
  induction n with
  | zero => intro σ _; rfl
  | succ n ih =>
    intro σ h
    rw [tab_succ, if_neg (h n (Nat.lt_succ_self n))]
    exact ih σ fun j hj => h j (Nat.lt_succ_of_lt hj)

lemma fin_exec {j : ℕ} {σ : Slot K} (h : pc N p y j = some σ) : fin N p y σ = y j := by
  classical
  unfold fin
  rw [dif_pos ⟨j, h⟩, pc_inj (Nat.find_spec (⟨j, h⟩ : ∃ n, pc N p y n = some σ)) h]

lemma fin_pad {σ : Slot K} (h : ∀ j, pc N p y j ≠ some σ) : fin N p y σ = p σ := by
  classical
  unfold fin
  rw [dif_neg (fun ⟨j, hj⟩ => h j hj)]

/-- The table before step `n` agrees with the final table at every slot that is not executed
at a step `≥ n`. -/
lemma tab_eq_fin {n : ℕ} {σ : Slot K} (h : ∀ j, n ≤ j → pc N p y j ≠ some σ) :
    tab N p y n σ = fin N p y σ := by
  by_cases he : ∃ j, pc N p y j = some σ
  · obtain ⟨j, hj⟩ := he
    have hjn : j < n := not_le.1 fun hle => h j hle hj
    rw [tab_exec n j σ hjn hj, fin_exec hj]
  · rw [tab_pad n σ (fun j _ hj => he ⟨j, hj⟩), fin_pad (fun j hj => he ⟨j, hj⟩)]

lemma time_eq_iff {σ : Slot K} {n : ℕ} :
    time N p y σ = (n : WithTop ℕ) ↔ pc N p y n = some σ := by
  classical
  unfold time
  split_ifs with h
  · constructor
    · intro e
      have e' : Nat.find h = n := by exact_mod_cast e
      rw [← e']; exact Nat.find_spec h
    · intro e
      have e' : Nat.find h = n := pc_inj (Nat.find_spec h) e
      exact_mod_cast e'
  · constructor
    · intro e; exact absurd e (by simp)
    · intro e; exact absurd ⟨n, e⟩ h

lemma time_ne_top_iff {σ : Slot K} : time N p y σ ≠ ⊤ ↔ ∃ n, pc N p y n = some σ := by
  classical
  unfold time
  split_ifs with h
  · simp [h]
  · simp [h]

lemma time_le_iff {σ : Slot K} {n : ℕ} :
    time N p y σ ≤ (n : WithTop ℕ) ↔ ∃ k, k ≤ n ∧ pc N p y k = some σ := by
  constructor
  · intro h
    have hne : time N p y σ ≠ ⊤ := fun e => by rw [e] at h; simp at h
    obtain ⟨k, hk⟩ := time_ne_top_iff.1 hne
    rw [time_eq_iff.2 hk] at h
    exact ⟨k, by exact_mod_cast h, hk⟩
  · rintro ⟨k, hk, hpc⟩
    rw [time_eq_iff.2 hpc]
    exact_mod_cast hk

/-- **The execution times are injective on executed slots.** -/
lemma time_injOn {σ σ' : Slot K} (h : time N p y σ ≠ ⊤) (e : time N p y σ = time N p y σ') :
    σ = σ' := by
  obtain ⟨n, hn⟩ := time_ne_top_iff.1 h
  have h' := time_eq_iff.1 (e ▸ time_eq_iff.2 hn)
  rw [hn] at h'
  exact Option.some.inj h'

/-- An executed slot precedes every later slot of the request order. -/
lemma time_ord {a b : Slot K} (hab : key a < key b) :
    time N p y a = ⊤ ∨ time N p y a < time N p y b := by
  by_cases ha : time N p y a = ⊤
  · exact Or.inl ha
  · right
    obtain ⟨j, hj⟩ := time_ne_top_iff.1 ha
    by_cases hb : time N p y b = ⊤
    · rw [hb]; exact lt_top_iff_ne_top.2 ha
    · obtain ⟨n, hn⟩ := time_ne_top_iff.1 hb
      rw [time_eq_iff.2 hj, time_eq_iff.2 hn]
      rcases lt_trichotomy j n with h | h | h
      · exact_mod_cast h
      · subst h; rw [hj] at hn; rw [Option.some.inj hn] at hab; exact absurd hab (lt_irrefl _)
      · exact absurd (pc_mono j n b a h hn hj) (not_lt.2 hab.le)

/-- **Every executed slot is requested by the table policy on the final table.** -/
lemma exec_need (hN : Req N) : ∀ (n : ℕ) (σ : Slot K), pc N p y n = some σ →
    N (fin N p y) σ := by
  intro n σ hσ
  cases n with
  | zero =>
    rw [pc_zero, Option.some.injEq] at hσ
    rw [← hσ]; exact hN.start _
  | succ n =>
    obtain ⟨a, ha, hnx⟩ := pc_succ_some hσ
    refine hN.local_ _ _ σ (fun σ' hσ' => tab_eq_fin fun j hj hpc => ?_) (nxt_eq_some_iff.1 hnx).2.1
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact absurd (pc_mono j (n + 1) σ σ' h hσ hpc) (not_lt.2 hσ'.le)
    · rw [← h, hσ, Option.some.injEq] at hpc
      rw [hpc] at hσ'; exact lt_irrefl _ hσ'

/-- **Every slot requested by the table policy on the final table is executed.** -/
lemma need_exec (hN : Req N) {σ : Slot K} (hσ : N (fin N p y) σ) :
    ∃ n, pc N p y n = some σ := by
  by_contra hne
  have hne' : ∀ n, pc N p y n ≠ some σ := fun n h => hne ⟨n, h⟩
  have hbelow : ∀ n a, pc N p y n = some a → key a < key σ := by
    intro n
    induction n with
    | zero =>
      intro a ha
      rw [pc_zero, Option.some.injEq] at ha
      rw [← ha]
      exact lt_of_le_of_ne (key_slot0_le σ) fun h => hne' 0 (by rw [pc_zero, key_injective h])
    | succ n ih =>
      intro b hb
      obtain ⟨a, ha, hnx⟩ := pc_succ_some hb
      obtain ⟨h1, h2, h3⟩ := nxt_eq_some_iff.1 hnx
      by_contra hcon
      have hσb : key σ ≤ key b := not_lt.1 hcon
      have hNσ : N (tab N p y (n + 1)) σ :=
        hN.local_ _ _ σ (fun σ' hσ' => (tab_eq_fin fun j hj hpc => by
          rcases Nat.lt_or_eq_of_le hj with h | h
          · exact absurd (pc_mono j (n + 1) b σ' h hb hpc) (not_lt.2 (hσ'.le.trans hσb))
          · rw [← h, hb, Option.some.injEq] at hpc
            rw [hpc] at hσb; exact absurd hσ' (not_lt.2 hσb)).symm) hσ
      have hbσ := h3 σ (ih a ha) hNσ
      exact hne' (n + 1) (by rw [hb, key_injective (le_antisymm hbσ hσb)])
  by_cases hh : ∃ n, pc N p y n = none
  · classical
    have hmin := fun k => Nat.find_min hh (m := k)
    have hsp := Nat.find_spec hh
    cases hn : Nat.find hh with
    | zero => rw [hn, pc_zero] at hsp; exact absurd hsp (by simp)
    | succ k =>
      rw [hn] at hsp
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hmin k (by omega))
      have hsp' := hsp
      rw [pc_succ, ha, Option.bind_some] at hsp'
      refine (nxt_eq_none_iff.1 hsp') σ (hbelow k a ha) ?_
      refine hN.local_ _ _ σ (fun σ' _ => (tab_eq_fin fun j hj hpc => ?_).symm) hσ
      have := pc_none_of_le hsp hj
      rw [this] at hpc; exact absurd hpc (by simp)
  · have hall : ∀ n, ∃ a, pc N p y n = some a := fun n =>
      Option.ne_none_iff_exists'.1 fun h => hh ⟨n, h⟩
    choose a ha using hall
    have hinj : Function.Injective a := fun i j hij => pc_inj (ha i) (hij ▸ ha j)
    have hsub : Set.range a ⊆ {σ' | key σ' < key σ ∧ N (fin N p y) σ'} := by
      rintro _ ⟨n, rfl⟩
      exact ⟨hbelow n _ (ha n), exec_need hN n _ (ha n)⟩
    exact Set.infinite_range_of_injective hinj ((hN.fin _ σ).subset hsub)

/-- **Faithfulness, pathwise**: the executed slots are exactly the slots requested by the table
policy on the final table. -/
theorem time_ne_top_iff_need (hN : Req N) (σ : Slot K) :
    time N p y σ ≠ ⊤ ↔ N (fin N p y) σ := by
  rw [time_ne_top_iff]
  exact ⟨fun ⟨n, hn⟩ => exec_need hN n σ hn, need_exec hN⟩

/-- **The requests of the table policy depend only on the requested entries**: two tables
that agree on every slot requested on the first have the same requested slots. -/
theorem need_congr (hN : Req N) {x x' : Slot K → ℝ} (hag : ∀ σ, N x σ → x σ = x' σ)
    (σ : Slot K) : N x σ ↔ N x' σ := by
  induction σ using (InvImage.wf (key (K := K)) wellFounded_lt).induction with
  | _ σ ih =>
    constructor
    · exact hN.localN x x' σ fun σ' _ h => hag σ' h
    · exact hN.localN x' x σ fun σ' hlt h' => (hag σ' ((ih σ' hlt).2 h')).symm

/-- The slots requested on the current table up to the current slot are the executed ones. -/
lemma need_le_exec (hN : Req N) : ∀ (n : ℕ) (c σ : Slot K), pc N p y n = some c →
    key σ ≤ key c → N (tab N p y (n + 1)) σ → ∃ j, j ≤ n ∧ pc N p y j = some σ := by
  intro n
  induction n with
  | zero =>
    intro c σ hc hle _
    rw [pc_zero, Option.some.injEq] at hc
    rw [← hc] at hle
    exact ⟨0, le_rfl, by rw [pc_zero, key_injective (le_antisymm hle (key_slot0_le σ))]⟩
  | succ n ih =>
    intro c σ hc hle hNσ
    rcases eq_or_lt_of_le hle with he | hlt
    · exact ⟨n + 1, le_rfl, by rw [hc, key_injective he]⟩
    · obtain ⟨a, ha, hnx⟩ := pc_succ_some hc
      obtain ⟨h1, h2, h3⟩ := nxt_eq_some_iff.1 hnx
      have hNσ' : N (tab N p y (n + 1)) σ := by
        refine hN.local_ _ _ σ (fun σ' hσ' => ?_) hNσ
        rw [tab_succ (n + 1) σ', if_neg]
        rw [hc, Option.some.injEq]
        rintro rfl
        exact absurd hσ' (not_lt.2 hlt.le)
      have hσa : key σ ≤ key a := by
        by_contra hcon
        exact absurd (h3 σ (not_le.1 hcon) hNσ') (not_le.2 hlt)
      obtain ⟨j, hj, hpc⟩ := ih a σ ha hσa hNσ'
      exact ⟨j, Nat.le_succ_of_le hj, hpc⟩

lemma nxt_transfer (hN : Req N) {X X' : Slot K → ℝ} {c σ' : Slot K}
    (hX : ∀ σ, key σ ≤ key c → N X σ → X σ = X' σ) (h : nxt N X c = some σ') : N X' σ' := by
  obtain ⟨h1, h2, h3⟩ := nxt_eq_some_iff.1 h
  refine hN.localN X X' σ' (fun σ'' hlt hN'' => hX σ'' ?_ hN'') h2
  by_contra hcon
  exact absurd (h3 σ'' (not_le.1 hcon) hN'') (not_le.2 hlt)

lemma nxt_congr (hN : Req N) {X X' : Slot K → ℝ} {c : Slot K}
    (hX : ∀ σ, key σ ≤ key c → N X σ → X σ = X' σ)
    (hX' : ∀ σ, key σ ≤ key c → N X' σ → X' σ = X σ) : nxt N X c = nxt N X' c := by
  cases h : nxt N X c with
  | none =>
    cases h' : nxt N X' c with
    | none => rfl
    | some ρ =>
      exact absurd (nxt_transfer hN hX' h')
        (nxt_eq_none_iff.1 h ρ (nxt_eq_some_iff.1 h').1)
  | some σ' =>
    have hσ' := nxt_transfer hN hX h
    obtain ⟨h1, h2, h3⟩ := nxt_eq_some_iff.1 h
    cases h' : nxt N X' c with
    | none => exact absurd hσ' (nxt_eq_none_iff.1 h' σ' h1)
    | some ρ =>
      obtain ⟨g1, g2, g3⟩ := nxt_eq_some_iff.1 h'
      have hρ := nxt_transfer hN hX' h'
      rw [key_injective (le_antisymm (h3 ρ g1 hρ) (g3 σ' h1 hσ'))]

/-- **The program counter does not depend on the padding**: the policy never reads an entry
of a slot it has not executed. -/
theorem pc_pad_indep (hN : Req N) (p p' : Slot K → ℝ) (y : ℕ → ℝ) :
    ∀ n j, j ≤ n → pc N p y j = pc N p' y j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [Nat.le_zero.1 hj]; rfl
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact ih j (Nat.lt_succ_iff.1 hlt)
    · rw [pc_succ, pc_succ, ih n le_rfl]
      cases hc : pc N p' y n with
      | none => rfl
      | some c =>
        have hc0 : pc N p y n = some c := (ih n le_rfl).trans hc
        show nxt N (tab N p y (n + 1)) c = nxt N (tab N p' y (n + 1)) c
        refine nxt_congr hN (fun σ hle hNσ => ?_) (fun σ hle hNσ => ?_)
        · obtain ⟨k, hk, hpc⟩ := need_le_exec hN n c σ hc0 hle hNσ
          rw [tab_exec (n + 1) k σ (Nat.lt_succ_of_le hk) hpc,
            tab_exec (n + 1) k σ (Nat.lt_succ_of_le hk) ((ih k hk).symm.trans hpc)]
        · obtain ⟨k, hk, hpc⟩ := need_le_exec hN n c σ hc hle hNσ
          rw [tab_exec (n + 1) k σ (Nat.lt_succ_of_le hk) hpc,
            tab_exec (n + 1) k σ (Nat.lt_succ_of_le hk) ((ih k hk).trans hpc)]

/-- The coordinate rule and the request times do not depend on the padding. -/
theorem arm_pad_indep (hN : Req N) (p p' : Slot K → ℝ) (y : ℕ → ℝ) (n : ℕ) :
    arm N p y n = arm N p' y n := by
  unfold arm
  rw [pc_pad_indep hN p p' y n n le_rfl]

theorem time_pad_indep (hN : Req N) (p p' : Slot K → ℝ) (y : ℕ → ℝ) (σ : Slot K) :
    time N p y σ = time N p' y σ := by
  by_cases h : ∃ n, pc N p y n = some σ
  · obtain ⟨n, hn⟩ := h
    rw [time_eq_iff.2 hn, time_eq_iff.2 ((pc_pad_indep hN p p' y n n le_rfl).symm.trans hn)]
  · have h' : ¬ ∃ n, pc N p' y n = some σ := fun ⟨n, hn⟩ =>
      h ⟨n, (pc_pad_indep hN p p' y n n le_rfl).trans hn⟩
    rw [not_not.1 (mt time_ne_top_iff.1 h), not_not.1 (mt time_ne_top_iff.1 h')]

theorem steps_pad_indep (hN : Req N) (p p' : Slot K → ℝ) (y : ℕ → ℝ) :
    (∑' n : ℕ, (if pc N p y n ≠ none then (1 : ℝ≥0∞) else 0)) =
      ∑' n : ℕ, (if pc N p' y n ≠ none then (1 : ℝ≥0∞) else 0) := by
  have e : pc N p y = pc N p' y := funext fun n => pc_pad_indep hN p p' y n n le_rfl
  rw [e]

end machine

/-! ## Counting the steps of the sequential run -/

section count

variable {K : ℕ} [NeZero K] {N : (Slot K → ℝ) → Slot K → Prop} {p : Slot K → ℝ} {y : ℕ → ℝ}

variable (N p y) in
open Classical in
/-- **The number of sequential observations of the policy**: the number of global steps at
which the policy is still running (has not returned).  By `pc_none_of_le` these steps are an
initial segment `{0, …, steps − 1}` of the global steps (`steps_eq_of_halt`), so `steps` is the
stopping time of the sequential run (`⊤` if it never returns, `steps_eq_top`). -/
def steps : ℝ≥0∞ := ∑' n : ℕ, (if pc N p y n ≠ none then (1 : ℝ≥0∞) else 0)

/-- If the policy returns at step `n` (first step with no request), it took exactly `n`
observations. -/
lemma steps_eq_of_halt {n : ℕ} (h : pc N p y n = none) (hlt : ∀ k, k < n → pc N p y k ≠ none) :
    steps N p y = n := by
  classical
  unfold steps
  rw [tsum_eq_sum (s := range n) (fun k hk => if_neg (not_not.2
    (pc_none_of_le h (not_lt.1 fun h' => hk (mem_range.2 h'))))),
    sum_congr rfl (fun k hk => if_pos (hlt k (mem_range.1 hk)))]
  simp

lemma steps_eq_top (h : ∀ n, pc N p y n ≠ none) : steps N p y = ⊤ := by
  classical
  unfold steps
  simp only [h, ne_eq, not_false_eq_true, if_true]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

open Classical in
/-- **The number of executed slots is the number of sequential observations**: slots and
steps of the policy are in bijection (each step of the policy executes one slot, no slot is
executed twice). -/
theorem tsum_exec_eq_steps :
    ∑' σ : Slot K, (if time N p y σ ≠ ⊤ then (1 : ℝ≥0∞) else 0) = steps N p y := by
  unfold steps
  have hs : ∀ n : ℕ,
      n ∈ Function.support (fun n : ℕ => if pc N p y n ≠ none then (1 : ℝ≥0∞) else 0) →
      ∃ a, pc N p y n = some a := by
    intro n hn
    refine Option.ne_none_iff_exists'.1 fun h => hn ?_
    simp [h]
  refine tsum_eq_tsum_of_ne_zero_bij (fun n => (pc N p y n.1).getD slot0) ?_ ?_ ?_
  · rintro ⟨n, hn⟩ ⟨k, hk⟩ e
    obtain ⟨a, ha⟩ := hs n hn
    obtain ⟨b, hb⟩ := hs k hk
    simp only [ha, hb, Option.getD_some] at e
    exact Subtype.ext (pc_inj ha (e ▸ hb))
  · intro σ hσ
    have ht : time N p y σ ≠ ⊤ := by
      by_contra h
      exact hσ (by simp [h])
    obtain ⟨n, hn⟩ := time_ne_top_iff.1 ht
    exact ⟨⟨n, by simp [Function.mem_support, hn]⟩, by simp [hn]⟩
  · rintro ⟨n, hn⟩
    obtain ⟨a, ha⟩ := hs n hn
    have ht : time N p y a ≠ ⊤ := time_ne_top_iff.2 ⟨n, ha⟩
    simp [ha, ht]

end count

/-! ## Measurability of the request rule on the space of tables -/

section meas

variable {K : ℕ} [NeZero K] {N : (Slot K → ℝ) → Slot K → Prop}

lemma measurableSet_nxt (hN : Req N) (σ : Slot K) (c : Option (Slot K)) :
    MeasurableSet {x : Slot K → ℝ | nxt N x σ = c} := by
  have hsome : ∀ σ', MeasurableSet {x : Slot K → ℝ | nxt N x σ = some σ'} := by
    intro σ'
    simp only [nxt_eq_some_iff]
    have e : {x : Slot K → ℝ | key σ < key σ' ∧ N x σ' ∧
          ∀ σ'', key σ < key σ'' → N x σ'' → key σ' ≤ key σ''} =
        {x | key σ < key σ'} ∩ ({x | N x σ'} ∩
          ⋂ σ'', {x | key σ < key σ'' → (key σ' ≤ key σ'' ∨ ¬ N x σ'')}) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨a, b, c⟩
        refine ⟨a, b, fun s hs => ?_⟩
        by_cases h : N x s
        · exact Or.inl (c s hs h)
        · exact Or.inr h
      · rintro ⟨a, b, c⟩
        exact ⟨a, b, fun s hs hn => (c s hs).resolve_right (not_not.2 hn)⟩
    rw [e]
    exact (MeasurableSet.const _).inter ((hN.meas σ').inter (MeasurableSet.iInter fun σ'' =>
      InstC10.measurableSet_imp _ ((MeasurableSet.const _).union (hN.meas σ'').compl)))
  cases c with
  | some σ' => exact hsome σ'
  | none =>
    have e : {x : Slot K → ℝ | nxt N x σ = none} = (⋃ σ', {x | nxt N x σ = some σ'})ᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact Option.eq_none_iff_forall_ne_some
    rw [e]
    exact (MeasurableSet.iUnion hsome).compl

end meas

/-! ## The schedule of a request rule in a sequential experiment -/

section sched

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K]
  {N : (Slot K → ℝ) → Slot K → Prop} {𝒢 : Filtration ℕ m0} {θ : Fin K → ℝ} {Y : ℕ → Ω → ℝ}

/-- The padding of the table: unexecuted slots hold the constant `θ_i` (as in `seqTab`). -/
def pad (θ : Fin K → ℝ) : Slot K → ℝ := fun σ => θ σ.2.2.1

variable (N θ Y) in
/-- **The schedule of the policy**: `polTau σ ω` is the global step at which the sequential
run of the policy, fed with the responses `Y · ω`, executes slot `σ` (`⊤`: never). -/
def polTau (σ : Slot K) (ω : Ω) : WithTop ℕ := time N (pad θ) (fun k => Y k ω) σ

variable (𝒢 N θ Y) in
/-- The state of the run before step `n` is decided by the history before step `n`. -/
def MeasAt (n : ℕ) : Prop :=
  (∀ σ, Measurable[𝒢 n] fun ω => tab N (pad θ) (fun k => Y k ω) n σ) ∧
  ∀ c, MeasurableSet[𝒢 n] {ω | pc N (pad θ) (fun k => Y k ω) n = c}

lemma measAt_zero : MeasAt N 𝒢 θ Y 0 :=
  ⟨fun σ => @measurable_const _ _ _ (𝒢 0) (pad θ σ),
    fun c => @MeasurableSet.const _ (𝒢 0) (some slot0 = c)⟩

lemma measAt_succ (hN : Req N) {n : ℕ} (ih : MeasAt N 𝒢 θ Y n)
    (hY : Measurable[𝒢 (n + 1)] (Y n)) : MeasAt N 𝒢 θ Y (n + 1) := by
  classical
  have h1 : ∀ σ, Measurable[𝒢 (n + 1)] fun ω => tab N (pad θ) (fun k => Y k ω) (n + 1) σ := by
    intro σ
    simp only [tab_succ]
    exact Measurable.ite (𝒢.mono (Nat.le_succ n) _ (ih.2 (some σ))) hY
      ((ih.1 σ).mono (𝒢.mono (Nat.le_succ n)) le_rfl)
  refine ⟨h1, fun c => ?_⟩
  have hX : Measurable[𝒢 (n + 1)] fun ω => tab N (pad θ) (fun k => Y k ω) (n + 1) :=
    @measurable_pi_lambda _ _ _ (𝒢 (n + 1)) _ _ h1
  have e : {ω | pc N (pad θ) (fun k => Y k ω) (n + 1) = c} =
      ⋃ c0 : Option (Slot K), ({ω | pc N (pad θ) (fun k => Y k ω) n = c0} ∩
        {ω | c0.bind (nxt N (tab N (pad θ) (fun k => Y k ω) (n + 1))) = c}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, pc_succ]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨c0, rfl, h⟩; exact h
  rw [e]
  refine MeasurableSet.iUnion fun c0 => (𝒢.mono (Nat.le_succ n) _ (ih.2 c0)).inter ?_
  cases c0 with
  | none => exact @MeasurableSet.const _ (𝒢 (n + 1)) ((none : Option (Slot K)) = c)
  | some σ => exact hX (measurableSet_nxt hN σ c)

lemma measAt_all (hN : Req N) (hY : ∀ n, Measurable[𝒢 (n + 1)] (Y n)) :
    ∀ n, MeasAt N 𝒢 θ Y n := by
  intro n
  induction n with
  | zero => exact measAt_zero
  | succ n ih => exact measAt_succ hN ih (hY n)

lemma arm_eq (p : Slot K → ℝ) (y : ℕ → ℝ) (n : ℕ) :
    arm N p y n = (match pc N p y n with | some σ => σ.2.2.1 | none => 0) := rfl

lemma arm_meas_of_measAt {n : ℕ} (h : MeasAt N 𝒢 θ Y n) (i : Fin K) :
    MeasurableSet[𝒢 n] {ω | arm N (pad θ) (fun k => Y k ω) n = i} := by
  have e : {ω | arm N (pad θ) (fun k => Y k ω) n = i} =
      ⋃ c : Option (Slot K), ({ω | pc N (pad θ) (fun k => Y k ω) n = c} ∩
        {ω | (match c with | some σ => σ.2.2.1 | none => (0 : Fin K)) = i}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, arm_eq]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨c0, rfl, h⟩; exact h
  rw [e]
  exact MeasurableSet.iUnion fun c => (h.2 c).inter (MeasurableSet.const _)

/-- The final table of the run is the table `seqTab` read off the sequential experiment along
the schedule `polTau`. -/
lemma seqTab_polTau (σ : Slot K) (ω : Ω) :
    seqTab θ Y (polTau N θ Y) σ ω = fin N (pad θ) (fun k => Y k ω) σ := by
  by_cases h : ∃ n, pc N (pad θ) (fun k => Y k ω) n = some σ
  · obtain ⟨n, hn⟩ := h
    rw [seqTab_executed θ Y _ (time_eq_iff.2 hn : polTau N θ Y σ ω = _), fin_exec hn]
  · have ht : polTau N θ Y σ ω = ⊤ := by
      by_contra h'
      exact h (time_ne_top_iff.1 h')
    rw [fin_pad (fun j hj => h ⟨j, hj⟩)]
    exact stopVal_top ht

/-- **The request times of the sequentially executed policy form a schedule** (`FinalGap.Sched`)
in every sequential experiment whose coordinates are the ones the policy asks for. -/
theorem polTau_sched (hN : Req N) (hY : ∀ n, Measurable[𝒢 (n + 1)] (Y n))
    {I : ℕ → Ω → Fin K} (hI : ∀ n ω, I n ω = arm N (pad θ) (fun k => Y k ω) n) :
    Sched 𝒢 I (polTau N θ Y) where
  st σ := by
    intro n
    have e : {ω | polTau N θ Y σ ω ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ {k | k ≤ n}, {ω | pc N (pad θ) (fun j => Y j ω) k = some σ} := by
      ext ω
      simp only [polTau, time_le_iff, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    show MeasurableSet[𝒢 n] {ω | polTau N θ Y σ ω ≤ (n : WithTop ℕ)}
    rw [e]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
      𝒢.mono hk _ ((measAt_all hN hY k).2 _)
  arm σ ω n h := by
    rw [hI, arm_eq, time_eq_iff.1 h]
  ev_succ h i m ℓ t ω := by
    by_cases hb : polTau N θ Y (true, h, i, m, ℓ, t + 1) ω = ⊤
    · exact Or.inr hb
    · left
      have hb' := (time_ne_top_iff_need hN _).1 hb
      have ha := (time_ne_top_iff_need hN _).2 (hN.succ _ _ _ _ _ _ _ hb')
      exact (time_ord (a := (true, h, i, m, ℓ, t)) (b := (true, h, i, m, ℓ, t + 1))
        (by rw [key_lt]; simp)).resolve_left ha
  cal_succ h i m ℓ t ω := by
    by_cases hb : polTau N θ Y (false, h, i, m, ℓ, t + 1) ω = ⊤
    · exact Or.inr hb
    · left
      have hb' := (time_ne_top_iff_need hN _).1 hb
      have ha := (time_ne_top_iff_need hN _).2 (hN.succ _ _ _ _ _ _ _ hb')
      exact (time_ord (a := (false, h, i, m, ℓ, t)) (b := (false, h, i, m, ℓ, t + 1))
        (by rw [key_lt]; simp)).resolve_left ha
  cal_ev h i m ℓ t ω := time_ord (by rw [key_lt]; simp)
  rounds b b' h i m ℓ j m' ℓ' t hm' ω := time_ord (by rw [key_lt]; simp [hm'])
  epochs b b' h i m ℓ h' j m' ℓ' t hh' ω := time_ord (by rw [key_lt]; simp [hh'])

/-- **Faithfulness of the schedule** (abstract form): the sequential run executes exactly the
slots that the table policy requests on the realised table `seqTab`. -/
theorem polTau_faithful (hN : Req N) (ω : Ω) (σ : Slot K) :
    polTau N θ Y σ ω ≠ ⊤ ↔ N (fun σ => seqTab θ Y (polTau N θ Y) σ ω) σ := by
  have e : (fun σ => seqTab θ Y (polTau N θ Y) σ ω) = fin N (pad θ) (fun k => Y k ω) :=
    funext fun σ => seqTab_polTau σ ω
  rw [e]
  exact time_ne_top_iff_need hN σ

end sched

/-! ## Driving a potential-outcome environment with the policy -/

section potential

variable {K : ℕ} [NeZero K] (N : (Slot K → ℝ) → Slot K → Prop)

open Classical in
/-- The run of the policy on potential responses `r n i` (the response step `n` would give if
coordinate `i` were queried): at each step the policy's coordinate is queried. -/
def runR (p : Slot K → ℝ) (r : ℕ → Fin K → ℝ) : ℕ → (Slot K → ℝ) × Option (Slot K)
  | 0 => (p, some slot0)
  | n + 1 =>
    ((fun σ => if (runR p r n).2 = some σ then
        r n (match (runR p r n).2 with | some σ => σ.2.2.1 | none => 0) else (runR p r n).1 σ),
      (runR p r n).2.bind
        (nxt N (fun σ => if (runR p r n).2 = some σ then
          r n (match (runR p r n).2 with | some σ => σ.2.2.1 | none => 0)
          else (runR p r n).1 σ)))

/-- The coordinate the policy queries at step `n` on the potential responses `r`. -/
def armR (p : Slot K → ℝ) (r : ℕ → Fin K → ℝ) (n : ℕ) : Fin K :=
  match (runR N p r n).2 with
  | some σ => σ.2.2.1
  | none => 0

/-- The response the policy receives at step `n`. -/
def respR (p : Slot K → ℝ) (r : ℕ → Fin K → ℝ) (n : ℕ) : ℝ := r n (armR N p r n)

variable {N}

lemma runR_eq (p : Slot K → ℝ) (r : ℕ → Fin K → ℝ) :
    ∀ n, runR N p r n = run N p (respR N p r) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ← ih]
    rfl

lemma armR_eq (p : Slot K → ℝ) (r : ℕ → Fin K → ℝ) (n : ℕ) :
    armR N p r n = arm N p (respR N p r) n := by
  unfold armR arm pc
  rw [runR_eq]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {𝒢 : Filtration ℕ m0} {θ : Fin K → ℝ}

variable (N θ) in
/-- **The coordinate rule of the sequentially executed policy** on a potential-outcome
environment `R`. -/
def polI (R : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin K :=
  armR N (pad θ) (fun k i => R k i ω) n

variable (N θ) in
/-- The responses received by the sequentially executed policy. -/
def polY (R : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := R n (polI N θ R n ω) ω

lemma polI_eq (R : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) :
    polI N θ R n ω = arm N (pad θ) (fun k => polY N θ R k ω) n :=
  armR_eq (pad θ) (fun k i => R k i ω) n

lemma pot_measAt (hN : Req N) {R : ℕ → Fin K → Ω → ℝ}
    (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i)) : ∀ n, MeasAt N 𝒢 θ (polY N θ R) n := by
  intro n
  induction n with
  | zero => exact measAt_zero
  | succ n ih =>
    refine measAt_succ hN ih ?_
    have hI : ∀ i, MeasurableSet[𝒢 n] {ω | polI N θ R n ω = i} := fun i => by
      simp only [polI_eq]
      exact arm_meas_of_measAt ih i
    exact NewDF.measurable_dep (fun i => 𝒢.mono (Nat.le_succ n) _ (hI i)) (hRm n)

/-- The coordinate rule of the policy is predictable. -/
lemma polI_pred (hN : Req N) {R : ℕ → Fin K → Ω → ℝ}
    (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i)) (n : ℕ) (i : Fin K) :
    MeasurableSet[𝒢 n] {ω | polI N θ R n ω = i} := by
  simp only [polI_eq]
  exact arm_meas_of_measAt (pot_measAt hN hRm n) i

end potential

/-! ## The request rule of the restarted precision policy (`thm:c13`) -/

section rule13

variable {K : ℕ} [NeZero K] {α : Type*}

/-- The coordinate table on the space of tables: entry `σ` of the table `x`. -/
def coordTab : Slot K → (Slot K → ℝ) → ℝ := fun σ x => x σ

lemma measurable_coordTab (σ : Slot K) : Measurable (coordTab σ) := measurable_pi_apply σ

/-- **The request rule of the restarted policy**: slot `σ` is requested on the table `x` iff
the table policy of `NewC12`/`CloseC12` (epochs `Entered`, calls `Queried`, stages up to the
stopping stage `stp` of the concrete routine) reads it (`FinalGap.Needed`). -/
def need13 (F : Family K α) (ε : ℝ) (T : ℕ → ℕ → ℝ) (x : Slot K → ℝ) (σ : Slot K) : Prop :=
  Needed F ε (evOf coordTab) (calOf coordTab) T x σ

/-- Every call of the concrete routine stops, on every table (true for admissible budgets,
`stops_of_tok`). -/
def Stops (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ (h : ℕ) (i : Fin K) (m : ℕ) (x : Slot K → ℝ),
    ∃ n, StopAt (evOf coordTab h) (calOf coordTab h) (T h) i m n x

lemma etaE_pos' {δ : ℝ} (hδ : 0 < δ) (h : ℕ) : 0 < etaE K δ h := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  unfold etaE zetaE
  positivity

lemma stops_of_tok {δ : ℝ} (hδ : 0 < δ) {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) :
    Stops (K := K) T := fun h i m x =>
  ⟨_, stp_spec' (evOf coordTab h) (calOf coordTab h) (T h) (etaE_pos' hδ h) (hT h) i m x⟩

section congr

variable {Tt : ℕ → ℝ} {x x' : Slot K → ℝ} {h : ℕ} {i : Fin K} {m : ℕ}

/-- The stopping test of a stage reads only the stage's two blocks. -/
lemma stopAt_congr {ℓ : ℕ} (hag : ∀ b t, x (b, h, i, m, ℓ, t) = x' (b, h, i, m, ℓ, t)) :
    StopAt (evOf coordTab h) (calOf coordTab h) Tt i m ℓ x ↔
      StopAt (evOf coordTab h) (calOf coordTab h) Tt i m ℓ x' := by
  simp only [StopAt, stageR, stageQ, calM, stageMean, evOf, calOf, coordTab, hag]

lemma stp_congr (hag : ∀ b ℓ t, x (b, h, i, m, ℓ, t) = x' (b, h, i, m, ℓ, t)) :
    stp (evOf coordTab h) (calOf coordTab h) Tt i m x =
      stp (evOf coordTab h) (calOf coordTab h) Tt i m x' := by
  classical
  have hS : ∀ n, StopAt (evOf coordTab h) (calOf coordTab h) Tt i m n x ↔
      StopAt (evOf coordTab h) (calOf coordTab h) Tt i m n x' :=
    fun n => stopAt_congr fun b t => hag b n t
  unfold stp
  exact Nat.find_congr' (by intro n; simp only [hS])

lemma ctr_congr (hag : ∀ b ℓ t, x (b, h, i, m, ℓ, t) = x' (b, h, i, m, ℓ, t)) :
    ctr (evOf coordTab h) (calOf coordTab h) Tt i m x =
      ctr (evOf coordTab h) (calOf coordTab h) Tt i m x' := by
  unfold ctr
  rw [stp_congr hag]
  simp only [stageMean, evOf, coordTab, hag]

lemma lo_congr (hag : ∀ b ℓ t, x (b, h, i, m, ℓ, t) = x' (b, h, i, m, ℓ, t)) :
    lo (evOf coordTab h) (calOf coordTab h) Tt x i m =
      lo (evOf coordTab h) (calOf coordTab h) Tt x' i m := by
  unfold lo
  rw [ctr_congr hag]

lemma hi_congr (hag : ∀ b ℓ t, x (b, h, i, m, ℓ, t) = x' (b, h, i, m, ℓ, t)) :
    hi (evOf coordTab h) (calOf coordTab h) Tt x i m =
      hi (evOf coordTab h) (calOf coordTab h) Tt x' i m := by
  unfold hi
  rw [ctr_congr hag]

/-- A stage is run iff no earlier stage met the stopping rule. -/
lemma le_stp_iff {Ω : Type*} {Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ} {ω : Ω}
    (hex : ∃ n, StopAt Yev Ycal Tt i m n ω) (ℓ : ℕ) :
    ℓ ≤ stp Yev Ycal Tt i m ω ↔ ∀ ℓ', ℓ' < ℓ → ¬ StopAt Yev Ycal Tt i m ℓ' ω := by
  constructor
  · intro hl ℓ' hℓ'
    exact stp_min Yev Ycal Tt (lt_of_lt_of_le hℓ' hl)
  · intro hall
    by_contra hlt
    exact hall _ (not_le.1 hlt) (stp_spec Yev Ycal Tt hex)

end congr

section policy

variable {ε : ℝ} {l u l' u' : Fin K → ℕ → ℝ}

/-- The state at the start of round `m` reads only the intervals of the rounds `< m`. -/
lemma stAt_congr : ∀ m, (∀ j m', m' < m → l j m' = l' j m' ∧ u j m' = u' j m') →
    stAt ε l u m = stAt ε l' u' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hag
    have e1 : (fun i => l i m) = fun i => l' i m :=
      funext fun i => (hag i m (Nat.lt_succ_self m)).1
    have e2 : (fun i => u i m) = fun i => u' i m :=
      funext fun i => (hag i m (Nat.lt_succ_self m)).2
    show archive ε (meas (fun i => l i m) (fun i => u i m) (stAt ε l u m)) =
      archive ε (meas (fun i => l' i m) (fun i => u' i m) (stAt ε l' u' m))
    rw [ih fun j m' hm' => hag j m' (Nat.lt_succ_of_lt hm'), e1, e2]

lemma dec_congr {m : ℕ} (hag : ∀ j m', m' ≤ m → l j m' = l' j m' ∧ u j m' = u' j m') :
    dec ε l u m = dec ε l' u' m := by
  have e1 : (fun i => l i m) = fun i => l' i m := funext fun i => (hag i m le_rfl).1
  have e2 : (fun i => u i m) = fun i => u' i m := funext fun i => (hag i m le_rfl).2
  show meas (fun i => l i m) (fun i => u i m) (stAt ε l u m) =
    meas (fun i => l' i m) (fun i => u' i m) (stAt ε l' u' m)
  rw [stAt_congr m fun j m' hm' => hag j m' hm'.le, e1, e2]

lemma noRet_congr (F : Family K α) {m : ℕ}
    (hag : ∀ j m', m' < m → l j m' = l' j m' ∧ u j m' = u' j m') (hN : NoRet F ε l u m) :
    NoRet F ε l' u' m := by
  intro m' hm'
  rw [← dec_congr fun j m'' hm'' => hag j m'' (lt_of_le_of_lt hm'' hm')]
  exact hN m' hm'

lemma queried_congr (F : Family K α) {i : Fin K} {m : ℕ}
    (hag : ∀ j m', m' < m → l j m' = l' j m' ∧ u j m' = u' j m') (hQ : Queried F ε l u i m) :
    Queried F ε l' u' i m :=
  ⟨noRet_congr F hag hQ.1, by rw [← stAt_congr m hag]; exact hQ.2⟩

end policy

variable (F : Family K α) (ε : ℝ) {T : ℕ → ℕ → ℝ}

/-- **Non-anticipation of the table policy**: whether slot `σ` is requested is decided by the
table entries that precede `σ` in the request order. -/
lemma need13_local (hstop : Stops (K := K) T) (x x' : Slot K → ℝ) (σ : Slot K)
    (hag : ∀ σ', key σ' < key σ → x σ' = x' σ') (hN : need13 F ε T x σ) :
    need13 F ε T x' σ := by
  obtain ⟨b, h, i, m, ℓ, t⟩ := σ
  obtain ⟨⟨hE, hmh, hQ⟩, hℓ, ht⟩ := hN
  dsimp only at hE hmh hQ hℓ ht
  have hlo : ∀ h' j m', (h' < h ∨ (h' = h ∧ m' < m)) →
      lo (evOf coordTab h') (calOf coordTab h') (T h') x j m' =
        lo (evOf coordTab h') (calOf coordTab h') (T h') x' j m' ∧
      hi (evOf coordTab h') (calOf coordTab h') (T h') x j m' =
        hi (evOf coordTab h') (calOf coordTab h') (T h') x' j m' := by
    intro h' j m' hlt
    have hag' : ∀ b' ℓ' t', x (b', h', j, m', ℓ', t') = x' (b', h', j, m', ℓ', t') :=
      fun b' ℓ' t' => hag _ (by
        rw [key_lt]
        rcases hlt with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Or.inl h2⟩)
    exact ⟨lo_congr hag', hi_congr hag'⟩
  refine ⟨⟨?_, hmh, ?_⟩, ?_, ht⟩
  · intro h' hh'
    have e1 : loE (evOf coordTab) (calOf coordTab) T x' h' =
        loE (evOf coordTab) (calOf coordTab) T x h' :=
      funext fun j => funext fun m' => ((hlo h' j m' (Or.inl hh')).1).symm
    have e2 : hiE (evOf coordTab) (calOf coordTab) T x' h' =
        hiE (evOf coordTab) (calOf coordTab) T x h' :=
      funext fun j => funext fun m' => ((hlo h' j m' (Or.inl hh')).2).symm
    rw [e1, e2]
    exact hE h' hh'
  · exact queried_congr F (fun j m' hm' => hlo h j m' (Or.inr ⟨rfl, hm'⟩)) hQ
  · show ℓ ≤ stp (evOf coordTab h) (calOf coordTab h) (T h) i m x'
    rw [le_stp_iff (hstop h i m x')]
    intro ℓ' hℓ'
    rw [← stopAt_congr (x := x) (x' := x') fun b' t' => hag _ (by
      rw [key_lt]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hℓ'⟩⟩⟩)]
    exact (le_stp_iff (hstop h i m x) ℓ).1 hℓ ℓ' hℓ'

lemma need13_start (x : Slot K → ℝ) : need13 F ε T x slot0 := by
  refine ⟨⟨fun h' hh' => absurd hh' (Nat.not_lt_zero _), le_rfl,
    fun m' hm' => absurd hm' (Nat.not_lt_zero _), ?_⟩, Nat.zero_le _, by norm_num [slot0]⟩
  show (0 : Fin K) ∈ (init : St K).A
  simp [init]

lemma need13_meas (σ : Slot K) : MeasurableSet {x : Slot K → ℝ | need13 F ε T x σ} := by
  obtain ⟨b, h, i, m, ℓ, t⟩ := σ
  have hlo : ∀ h' j m', Measurable fun x : Slot K → ℝ =>
      lo (evOf coordTab h') (calOf coordTab h') (T h') x j m' := fun h' j m' =>
    measurable_lo (fun _ _ => measurable_coordTab _) (fun _ _ => measurable_coordTab _)
  have hhi : ∀ h' j m', Measurable fun x : Slot K → ℝ =>
      hi (evOf coordTab h') (calOf coordTab h') (T h') x j m' := fun h' j m' =>
    measurable_hi (fun _ _ => measurable_coordTab _) (fun _ _ => measurable_coordTab _)
  have hE : MeasurableSet (EntSet F ε (loE (evOf (coordTab (K := K))) (calOf coordTab) T)
      (hiE (evOf coordTab) (calOf coordTab) T) h) :=
    measurableSet_EntSet F ε h (fun h' j m _ => hlo h' j m) (fun h' j m _ => hhi h' j m)
  have hQ : MeasurableSet (QSet F ε (lo (evOf (coordTab (K := K)) h) (calOf coordTab h) (T h))
      (hi (evOf coordTab h) (calOf coordTab h) (T h)) i m) :=
    measurableSet_QSet F ε (n := m) (fun j m' _ => hlo h j m') (fun j m' _ => hhi h j m') i
      le_rfl
  have hS : MeasurableSet {x : Slot K → ℝ |
      ℓ ≤ stp (evOf coordTab h) (calOf coordTab h) (T h) i m x} :=
    measurableSet_le measurable_const
      (measurable_stp (fun _ _ => measurable_coordTab _) (fun _ _ => measurable_coordTab _))
  exact (hE.inter ((MeasurableSet.const (m ≤ h)).inter hQ)).inter
    (hS.inter (MeasurableSet.const (t < 2 ^ ℓ)))

lemma need13_fin (x : Slot K → ℝ) (σ : Slot K) :
    {σ' | key σ' < key σ ∧ need13 F ε T x σ'}.Finite := by
  obtain ⟨b, h, i, m, ℓ, t⟩ := σ
  set L : ℕ := (range (h + 1) ×ˢ (univ : Finset (Fin K)) ×ˢ range (h + 1)).sup
    (fun q => stp (evOf coordTab q.1) (calOf coordTab q.1) (T q.1) q.2.1 q.2.2 x) with hL
  refine ((univ : Finset Bool) ×ˢ range (h + 1) ×ˢ (univ : Finset (Fin K)) ×ˢ range (h + 1) ×ˢ
    range (L + 1) ×ˢ range (2 ^ L)).finite_toSet.subset ?_
  rintro ⟨b', h', i', m', ℓ', t'⟩ ⟨hk, ⟨⟨-, hmh, -⟩, hℓ, ht⟩⟩
  dsimp only at hmh hℓ ht
  have hh : h' ≤ h := by
    rw [key_lt] at hk
    rcases hk with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le
  have hℓL : ℓ' ≤ L := hℓ.trans (Finset.le_sup (f := fun q : ℕ × Fin K × ℕ =>
      stp (evOf coordTab q.1) (calOf coordTab q.1) (T q.1) q.2.1 q.2.2 x)
    (b := (h', i', m')) (by simp; omega))
  have htL : t' < 2 ^ L := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) hℓL)
  simp only [coe_product, coe_univ, coe_range, Set.mem_prod, Set.mem_univ, Set.mem_Iio,
    true_and]
  omega

section strong

lemma stageMean_congr' {Ω Ω' : Type*} {Y : ℕ → Ω → ℝ} {Y' : ℕ → Ω' → ℝ} {ω : Ω} {ω' : Ω'}
    {ℓ : ℕ} (h : ∀ t, t < 2 ^ ℓ → Y t ω = Y' t ω') : stageMean Y ℓ ω = stageMean Y' ℓ ω' := by
  unfold stageMean
  rw [sum_congr rfl fun t ht => h t (mem_range.1 ht)]

variable {Tt : ℕ → ℝ} {x x' : Slot K → ℝ} {h : ℕ} {i : Fin K} {m : ℕ}

/-- The stopping test of a stage reads only the `2^ℓ` entries of each of its two blocks. -/
lemma stopAt_congr' {ℓ : ℕ}
    (hag : ∀ b t, t < 2 ^ ℓ → x (b, h, i, m, ℓ, t) = x' (b, h, i, m, ℓ, t)) :
    StopAt (evOf coordTab h) (calOf coordTab h) Tt i m ℓ x ↔
      StopAt (evOf coordTab h) (calOf coordTab h) Tt i m ℓ x' := by
  have hc : calM (calOf coordTab h) i m ℓ x = calM (calOf coordTab h) i m ℓ x' :=
    stageMean_congr' fun t ht => hag false t ht
  have hq : stageQ (evOf coordTab h i m ℓ) (calM (calOf coordTab h) i m ℓ) ℓ x =
      stageQ (evOf coordTab h i m ℓ) (calM (calOf coordTab h) i m ℓ) ℓ x' := by
    unfold stageQ
    rw [hc]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [show evOf coordTab h i m ℓ t x = evOf coordTab h i m ℓ t x' from
      hag true t (mem_range.1 ht)]
  unfold StopAt stageR
  rw [hq]

/-- **A call reads only its requested entries**: if the call stops on `x` and `x'` agrees with
`x` on the blocks of the stages up to the stopping stage, the call returns the same interval. -/
lemma call_congr (hex : ∃ n, StopAt (evOf coordTab h) (calOf coordTab h) Tt i m n x)
    (hag : ∀ b ℓ t, ℓ ≤ stp (evOf coordTab h) (calOf coordTab h) Tt i m x → t < 2 ^ ℓ →
      x (b, h, i, m, ℓ, t) = x' (b, h, i, m, ℓ, t)) :
    lo (evOf coordTab h) (calOf coordTab h) Tt x i m =
        lo (evOf coordTab h) (calOf coordTab h) Tt x' i m ∧
      hi (evOf coordTab h) (calOf coordTab h) Tt x i m =
        hi (evOf coordTab h) (calOf coordTab h) Tt x' i m := by
  have hS : ∀ ℓ, ℓ ≤ stp (evOf coordTab h) (calOf coordTab h) Tt i m x →
      (StopAt (evOf coordTab h) (calOf coordTab h) Tt i m ℓ x ↔
        StopAt (evOf coordTab h) (calOf coordTab h) Tt i m ℓ x') :=
    fun ℓ hℓ => stopAt_congr' fun b t ht => hag b ℓ t hℓ ht
  have h1 := (hS _ le_rfl).1 (stp_spec _ _ _ hex)
  have hle : stp (evOf coordTab h) (calOf coordTab h) Tt i m x' ≤
      stp (evOf coordTab h) (calOf coordTab h) Tt i m x := stp_le _ _ _ h1
  have hge : stp (evOf coordTab h) (calOf coordTab h) Tt i m x ≤
      stp (evOf coordTab h) (calOf coordTab h) Tt i m x' := by
    by_contra hlt
    exact stp_min _ _ _ (not_le.1 hlt) ((hS _ hle).2 (stp_spec _ _ _ ⟨_, h1⟩))
  have hst := le_antisymm hle hge
  have hc : ctr (evOf coordTab h) (calOf coordTab h) Tt i m x =
      ctr (evOf coordTab h) (calOf coordTab h) Tt i m x' := by
    unfold ctr
    rw [hst]
    exact stageMean_congr' fun t ht => hag true _ t le_rfl ht
  exact ⟨by unfold lo; rw [hc], by unfold hi; rw [hc]⟩

variable {ε : ℝ} {l u l' u' : Fin K → ℕ → ℝ}

lemma meas_congr' {a b a' b' : Fin K → ℝ} {s : St K}
    (hag : ∀ j, j ∈ s.A → a j = a' j ∧ b j = b' j) : meas a b s = meas a' b' s := by
  have e1 : (fun i => if i ∈ s.A then max (s.L i) (a i) else s.L i) =
      fun i => if i ∈ s.A then max (s.L i) (a' i) else s.L i := funext fun i => by
    by_cases hi : i ∈ s.A
    · rw [if_pos hi, if_pos hi, (hag i hi).1]
    · rw [if_neg hi, if_neg hi]
  have e2 : (fun i => if i ∈ s.A then min (s.U i) (b i) else s.U i) =
      fun i => if i ∈ s.A then min (s.U i) (b' i) else s.U i := funext fun i => by
    by_cases hi : i ∈ s.A
    · rw [if_pos hi, if_pos hi, (hag i hi).2]
    · rw [if_neg hi, if_neg hi]
  unfold meas
  rw [e1, e2]

/-- The state at the start of round `m` reads only the intervals of the *active* coordinates
of the rounds `< m`. -/
lemma stAt_congr' : ∀ m, (∀ m', m' < m → ∀ j, j ∈ (stAt ε l u m').A →
      l j m' = l' j m' ∧ u j m' = u' j m') → stAt ε l u m = stAt ε l' u' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hag
    show archive ε (meas (fun i => l i m) (fun i => u i m) (stAt ε l u m)) =
      archive ε (meas (fun i => l' i m) (fun i => u' i m) (stAt ε l' u' m))
    rw [← ih fun m' hm' => hag m' (Nat.lt_succ_of_lt hm'),
      meas_congr' (hag m (Nat.lt_succ_self m))]

lemma dec_congr' {m : ℕ} (hag : ∀ m', m' ≤ m → ∀ j, j ∈ (stAt ε l u m').A →
      l j m' = l' j m' ∧ u j m' = u' j m') : dec ε l u m = dec ε l' u' m := by
  show meas (fun i => l i m) (fun i => u i m) (stAt ε l u m) =
    meas (fun i => l' i m) (fun i => u' i m) (stAt ε l' u' m)
  rw [← stAt_congr' m fun m' hm' => hag m' hm'.le, meas_congr' (hag m le_rfl)]

lemma queried_congr' (F : Family K α) {i : Fin K} {m : ℕ}
    (hag : ∀ m', m' < m → ∀ j, j ∈ (stAt ε l u m').A → l j m' = l' j m' ∧ u j m' = u' j m')
    (hQ : Queried F ε l u i m) : Queried F ε l' u' i m := by
  refine ⟨fun m' hm' => ?_, by rw [← stAt_congr' m hag]; exact hQ.2⟩
  rw [← dec_congr' fun m'' hm'' => hag m'' (lt_of_le_of_lt hm'' hm')]
  exact hQ.1 m' hm'

variable (F : Family K α) (ε) {T : ℕ → ℕ → ℝ}

/-- **Non-anticipation of the table policy, sharp form**: whether slot `σ` is requested is
decided by the entries of the *requested* slots that precede `σ` in the request order. -/
lemma need13_localN (hstop : Stops (K := K) T) (x x' : Slot K → ℝ) (σ : Slot K)
    (hag : ∀ σ', key σ' < key σ → need13 F ε T x σ' → x σ' = x' σ')
    (hN : need13 F ε T x σ) : need13 F ε T x' σ := by
  obtain ⟨b, h, i, m, ℓ, t⟩ := σ
  obtain ⟨⟨hE, hmh, hQ⟩, hℓ, ht⟩ := hN
  dsimp only at hE hmh hQ hℓ ht
  have hcall : ∀ h' j m', (h' < h ∨ (h' = h ∧ m' < m)) →
      Entered F ε (loE (evOf coordTab) (calOf coordTab) T x)
        (hiE (evOf coordTab) (calOf coordTab) T x) h' → m' ≤ h' →
      Queried F ε (loE (evOf coordTab) (calOf coordTab) T x h')
        (hiE (evOf coordTab) (calOf coordTab) T x h') j m' →
      loE (evOf coordTab) (calOf coordTab) T x h' j m' =
          loE (evOf coordTab) (calOf coordTab) T x' h' j m' ∧
        hiE (evOf coordTab) (calOf coordTab) T x h' j m' =
          hiE (evOf coordTab) (calOf coordTab) T x' h' j m' := by
    intro h' j m' hlt hE' hm' hQ'
    exact call_congr (hstop h' j m' x) fun b' ℓ' t' hℓ' ht' => hag _ (by
      rw [key_lt]
      rcases hlt with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Or.inl h2⟩) ⟨⟨hE', hm', hQ'⟩, hℓ', ht'⟩
  refine ⟨⟨?_, hmh, ?_⟩, ?_, ht⟩
  · rintro h' hh' ⟨m0, hm0, hR⟩
    have hE' : Entered F ε (loE (evOf coordTab) (calOf coordTab) T x)
        (hiE (evOf coordTab) (calOf coordTab) T x) h' := fun h'' hh'' =>
      hE h'' (lt_trans hh'' hh')
    have hNR : ∀ m', m' ≤ h' → ¬ Returns F ε (dec ε
        (loE (evOf coordTab) (calOf coordTab) T x h')
        (hiE (evOf coordTab) (calOf coordTab) T x h') m') := fun m' hm' hR' =>
      hE h' hh' ⟨m', hm', hR'⟩
    have e := dec_congr' (ε := ε) (l := loE (evOf coordTab) (calOf coordTab) T x h')
      (u := hiE (evOf coordTab) (calOf coordTab) T x h')
      (l' := loE (evOf coordTab) (calOf coordTab) T x' h')
      (u' := hiE (evOf coordTab) (calOf coordTab) T x' h') (m := m0)
      (fun m' hm' j hj => hcall h' j m' (Or.inl hh') hE' (hm'.trans hm0)
        ⟨fun m'' hm'' => hNR m'' (by omega), hj⟩)
    exact hNR m0 hm0 (by rw [e]; exact hR)
  · exact queried_congr' F (l' := loE (evOf coordTab) (calOf coordTab) T x' h)
      (u' := hiE (evOf coordTab) (calOf coordTab) T x' h)
      (fun m' hm' j hj => hcall h j m' (Or.inr ⟨rfl, hm'⟩) hE (le_trans (le_of_lt hm') hmh)
        ⟨fun m'' hm'' => hQ.1 m'' (lt_trans hm'' hm'), hj⟩) hQ
  · show ℓ ≤ stp (evOf coordTab h) (calOf coordTab h) (T h) i m x'
    rw [le_stp_iff (hstop h i m x')]
    intro ℓ' hℓ'
    rw [← stopAt_congr' (x := x) (x' := x') fun b' t' ht' => hag _ (by
      rw [key_lt]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hℓ'⟩⟩⟩)
      ⟨⟨hE, hmh, hQ⟩, hℓ'.le.trans hℓ, ht'⟩]
    exact (le_stp_iff (hstop h i m x) ℓ).1 hℓ ℓ' hℓ'

end strong

/-- The request rule of the restarted policy satisfies the requirements of the program-counter
construction. -/
theorem need13_req (hstop : Stops (K := K) T) : Req (need13 F ε T) where
  localN := need13_localN (F := F) (ε := ε) hstop
  fin := need13_fin F ε
  start := need13_start F ε
  meas := need13_meas F ε
  succ x b h i m ℓ t hN := ⟨hN.1, hN.2.1, lt_trans (Nat.lt_succ_self t) hN.2.2⟩

end rule13

/-! ## The structural facts of the sequential run -/

section facts

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K]
  {N : (Slot K → ℝ) → Slot K → Prop} {𝒢 : Filtration ℕ m0} {θ : Fin K → ℝ}

variable (N θ) in
/-- **The number of sequential observations of the policy on the path `ω`** (the stopping time
of the sequential run, `⊤` if it never returns). -/
def polSteps (Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := steps N (pad θ) (fun k => Y k ω)

variable (N 𝒢 θ) in
/-- **What the sequential run of a request rule `N` does** in a sequential experiment `(I, Y)`:
* `sched`: its request times `polTau` form a schedule (`FinalGap.Sched`);
* `faithful`: the executed slots are exactly the slots the table policy requests on the realised
  table `seqTab`;
* `inj`: no two executed slots share a step;
* `step_iff`, `initial`: the steps at which a slot is executed are exactly the steps before the
  policy returns, an initial segment `{0, …, N − 1}` of the global steps (no other pulls);
* `arm`, `resp`: at such a step the coordinate queried is the slot's coordinate and the table
  entry of the slot is the response received at that step;
* `count`: the number of executed slots is the number `polSteps` of sequential observations. -/
structure RunFacts (I : ℕ → Ω → Fin K) (Y : ℕ → Ω → ℝ) : Prop where
  sched : Sched 𝒢 I (polTau N θ Y)
  faithful : ∀ ω σ, polTau N θ Y σ ω ≠ ⊤ ↔ N (fun σ => seqTab θ Y (polTau N θ Y) σ ω) σ
  inj : ∀ ω σ σ', polTau N θ Y σ ω ≠ ⊤ → polTau N θ Y σ ω = polTau N θ Y σ' ω → σ = σ'
  step_iff : ∀ ω (n : ℕ), (∃ σ, polTau N θ Y σ ω = (n : WithTop ℕ)) ↔
    pc N (pad θ) (fun k => Y k ω) n ≠ none
  initial : ∀ ω (n k : ℕ), k ≤ n → pc N (pad θ) (fun k => Y k ω) n ≠ none →
    pc N (pad θ) (fun k => Y k ω) k ≠ none
  arm : ∀ ω (n : ℕ) σ, pc N (pad θ) (fun k => Y k ω) n = some σ → I n ω = σ.2.2.1
  resp : ∀ ω (n : ℕ) σ, pc N (pad θ) (fun k => Y k ω) n = some σ →
    seqTab θ Y (polTau N θ Y) σ ω = Y n ω
  halt : ∀ ω (n : ℕ), pc N (pad θ) (fun k => Y k ω) n = none →
    (∀ k, k < n → pc N (pad θ) (fun k => Y k ω) k ≠ none) → polSteps N θ Y ω = n
  count : ∀ ω, ∑' σ : Slot K, (if polTau N θ Y σ ω ≠ ⊤ then (1 : ℝ≥0∞) else 0) =
    polSteps N θ Y ω

theorem runFacts (hN : Req N) {I : ℕ → Ω → Fin K} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable[𝒢 (n + 1)] (Y n))
    (hI : ∀ n ω, I n ω = arm N (pad θ) (fun k => Y k ω) n) : RunFacts N 𝒢 θ I Y where
  sched := polTau_sched hN hY hI
  faithful := polTau_faithful hN
  inj ω σ σ' := time_injOn
  step_iff ω n := by
    constructor
    · rintro ⟨σ, h⟩
      rw [time_eq_iff.1 h]
      simp
    · intro h
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
      exact ⟨a, time_eq_iff.2 ha⟩
  initial ω n k hk h := fun hk0 => h (pc_none_of_le hk0 hk)
  arm ω n σ h := by rw [hI, arm_eq, h]
  resp ω n σ h := seqTab_executed θ Y _ (time_eq_iff.2 h : polTau N θ Y σ ω = _)
  halt ω n h hlt := steps_eq_of_halt h hlt
  count ω := tsum_exec_eq_steps

/-- A potential-outcome environment driven by the sequential run of a request rule is a
sequential experiment (`SeqExp`, `SeqVar`) whose coordinates are the ones the policy asks
for. -/
theorem pot_seq (hN : Req N) {μ : Measure Ω} [IsFiniteMeasure μ] {s : Fin K → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {R : ℕ → Fin K → Ω → ℝ}
    (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ n i ω, R n i ω ∈ Set.Icc (0 : ℝ) 1)
    (hRmean : ∀ n i, μ[R n i | 𝒢 n] =ᵐ[μ] fun _ => θ i)
    (hRvar : ∀ n i, μ[fun ω => (R n i ω - θ i) ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => s i) :
    SeqExp μ θ 𝒢 (polI N θ R) (polY N θ R) ∧ SeqVar μ θ s 𝒢 (polI N θ R) (polY N θ R) ∧
    ∀ n ω, polI N θ R n ω = arm N (pad θ) (fun k => polY N θ R k ω) n :=
  ⟨seqExp_of_potential hRm hRr hRmean (polI_pred hN hRm),
    seqVar_of_potential hθ hRm hRr hRvar (polI_pred hN hRm), polI_eq R⟩

end facts

/-! ## `thm:main-gap-exact`, `thm:c13-total` for the sequentially executed policy -/

section main13

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}
  {μ : Measure Ω} {θ s : Fin K → ℝ} {𝒢 : Filtration ℕ m0}

/-- The cost clauses of `thm:main-gap-exact` (`eq:main-gap-cost`, and its form uniform in
`ε ≤ Γ₀`) for a cost `N_init + Nobs`, `Nobs ω` being a number of observations on the path. -/
def SeqCostClaim (μ : Measure Ω) (F : Family K α) (ε δ : ℝ) (θ s : Fin K → ℝ) (Ninit : ℝ)
    (Nobs : Ω → ℝ≥0∞) : Prop :=
  (0 < Gsep F ε θ →
    ∫⁻ ω, (ENNReal.ofReal Ninit + Nobs ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
        ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
          (1 + Real.log (gI F ε θ i / Gsep F ε θ)) *
          (Real.log (K / δ) + Real.log (1 / Gsep F ε θ)))) ∧
  (0 < Gam0 F θ → ε ≤ Gam0 F θ →
    ∫⁻ ω, (ENNReal.ofReal Ninit + Nobs ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
        ∑ i, (s i / max (Gam0 F θ) (gapD θ i) ^ 2 + 1 / max (Gam0 F θ) (gapD θ i)) *
          (1 + Real.log (max (Gam0 F θ) (gapD θ i) / Gam0 F θ)) *
          (Real.log (K / δ) + Real.log (1 / Gam0 F θ))))

/-- **The conclusion of `thm:main-gap-exact` for the sequentially executed restart policy** in
a sequential experiment `(I, Y)`, with `τ = polTau` the policy's own schedule:
1. `RunFacts`: `τ` is a schedule, it is faithful, injective on executed slots, and the executed
   steps are exactly the steps `0, …, N − 1` before the policy returns;
2. `Faithful` (the statement of `FinalGap`);
3. `MainGapClaim` on the realised table (safety, the `ε = 0` clause, almost-sure return and the
   cost bounds for the cost functional of the table policy);
4. on every path the cost functional *is* the number `polSteps` of sequential observations;
5. if `G_sep > 0` the sequential run stops almost surely;
6. `SeqCostClaim`: `eq:main-gap-cost` (and its uniform form) bounds
   `N_init + E[number of sequential observations]`. -/
def SeqGapResult (μ : Measure Ω) (F : Family K α) (ε δ : ℝ) (θ s : Fin K → ℝ)
    (𝒢 : Filtration ℕ m0) (T : ℕ → ℕ → ℝ) (Ninit : ℝ) (I : ℕ → Ω → Fin K)
    (Y : ℕ → Ω → ℝ) : Prop :=
  RunFacts (need13 F ε T) 𝒢 θ I Y ∧
  Faithful F ε θ Y (polTau (need13 F ε T) θ Y) T ∧
  MainGapClaim μ F ε δ θ s (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
    (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T Ninit ∧
  (∀ ω, polSteps (need13 F ε T) θ Y ω = ∑' h, ∑ i, ∑ m ∈ range (h + 1),
    NcallE F ε (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
      (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T h i m ω) ∧
  (0 < Gsep F ε θ → μ {ω | polSteps (need13 F ε T) θ Y ω = ⊤} = 0) ∧
  SeqCostClaim μ F ε δ θ s Ninit (polSteps (need13 F ε T) θ Y)

/-- If the sequential run of the restart policy never returns, every epoch is entered. -/
lemma entered_of_never_halts (F : Family K α) (ε : ℝ) {T : ℕ → ℕ → ℝ}
    (hstop : Stops (K := K) T) {p : Slot K → ℝ} {y : ℕ → ℝ}
    (hne : ∀ n, pc (need13 F ε T) p y n ≠ none) (h : ℕ) :
    Entered F ε (loE (evOf coordTab) (calOf coordTab) T (fin (need13 F ε T) p y))
      (hiE (evOf coordTab) (calOf coordTab) T (fin (need13 F ε T) p y)) h := by
  have hN := need13_req F ε hstop
  have hall : ∀ n, ∃ a, pc (need13 F ε T) p y n = some a := fun n =>
    Option.ne_none_iff_exists'.1 (hne n)
  choose a ha using hall
  have hinj : Function.Injective a := fun i j hij => pc_inj (ha i) (hij ▸ ha j)
  have hfin := hN.fin (fin (need13 F ε T) p y) ((false, h, 0, 0, 0, 0) : Slot K)
  have hex : ∃ n, ¬ key (a n) < key ((false, h, 0, 0, 0, 0) : Slot K) := by
    by_contra hcon
    have hcon' : ∀ n, key (a n) < key ((false, h, 0, 0, 0, 0) : Slot K) := fun n =>
      not_not.1 fun hn => hcon ⟨n, hn⟩
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨hcon' n, exec_need hN n _ (ha n)⟩
  obtain ⟨n, hn⟩ := hex
  have hh : h ≤ (a n).2.1 := by
    by_contra hlt
    exact hn (by rw [key_lt]; exact Or.inl (not_le.1 hlt))
  have hE := (exec_need hN n _ (ha n)).1.1
  intro h' hh'
  exact hE h' (lt_of_lt_of_le hh' hh)

/-- **`thm:main-gap-exact` for the sequentially executed policy, in any sequential experiment
driven by it.**  Let `(I_n, Y_n)` be a sequential experiment (`SeqExp`, `SeqVar`: martingale
contract, no independence) in which the coordinate queried at each step is the one asked for by
the program counter of the restarted precision policy, run on the responses received so far
(`hdrv`).  Then the policy's own request times form a schedule, the schedule is faithful, and
all clauses of `thm:main-gap-exact` hold with the cost equal to the number of sequential
observations (`SeqGapResult`).  No schedule hypothesis: `Sched` and `Faithful` are derived
(`polTau_sched`, `polTau_faithful` with `need13_req`), and composed with
`FinalGap.main_gap_exact_seq`, `FinalGap.executed_count`, `tsum_exec_eq_steps`. -/
theorem main_gap_exact_driven [IsProbabilityMeasure μ] (F : Family K α) (hK2 : 2 ≤ K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K} {Y : ℕ → Ω → ℝ}
    (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit)
    (hdrv : ∀ n ω, I n ω = arm (need13 F ε T) (pad θ) (fun k => Y k ω) n) :
    SeqGapResult μ F ε δ θ s 𝒢 T Ninit I Y := by
  have hstop : Stops (K := K) T := stops_of_tok hδ hT
  have hN := need13_req F ε hstop
  have rf : RunFacts (need13 F ε T) 𝒢 θ I Y := runFacts hN hE.adapted hdrv
  have hfaith : Faithful F ε θ Y (polTau (need13 F ε T) θ Y) T := rf.faithful
  have main := main_gap_exact_seq F hK2 hε hε4 hδ hδ2 hθ hs hE hV rf.sched hT hNi
  have hcount : ∀ ω, polSteps (need13 F ε T) θ Y ω = ∑' h, ∑ i, ∑ m ∈ range (h + 1),
      NcallE F ε (evOf (seqTab θ Y (polTau (need13 F ε T) θ Y)))
        (calOf (seqTab θ Y (polTau (need13 F ε T) θ Y))) T h i m ω := fun ω =>
    (rf.count ω).symm.trans (executed_count F ε hfaith ω)
  obtain ⟨c1, c2, c3, c4⟩ := id main
  refine ⟨rf, hfaith, main, hcount, fun hG => ?_, fun hG => ?_, fun hG hle => ?_⟩
  · refine measure_mono_null (fun ω (hω : polSteps (need13 F ε T) θ Y ω = ⊤) => ?_) (c3 hG).1
    have hne : ∀ n, pc (need13 F ε T) (pad θ) (fun k => Y k ω) n ≠ none := by
      by_contra hcon
      have hex : ∃ n, pc (need13 F ε T) (pad θ) (fun k => Y k ω) n = none := by
        by_contra h'
        exact hcon fun n hn => h' ⟨n, hn⟩
      classical
      have := steps_eq_of_halt (Nat.find_spec hex) (fun k hk => Nat.find_min hex hk)
      rw [polSteps, this] at hω
      exact ENNReal.natCast_ne_top _ hω
    rw [Set.mem_iInter]
    intro h
    have hEnt := entered_of_never_halts F ε hstop hne h
    have e : (fun σ => seqTab θ Y (polTau (need13 F ε T) θ Y) σ ω) =
        fin (need13 F ε T) (pad θ) (fun k => Y k ω) := funext fun σ => seqTab_polTau σ ω
    rw [← e] at hEnt
    exact hEnt
  · exact (lintegral_congr fun ω => by rw [hcount ω]).trans_le (c3 hG).2
  · exact (lintegral_congr fun ω => by rw [hcount ω]).trans_le (c4 hG hle)

/-- **`thm:main-gap-exact` for the sequentially executed policy on a potential-outcome
environment; no schedule hypothesis.**  `R n i` is the response step `n` would give if
coordinate `i` were queried (`𝒢 (n+1)`-measurable, in `[0,1]`, conditional mean `θ_i` and
conditional variance at most `s_i` given the history `𝒢 n`; no independence).  The restarted
precision policy is run sequentially: `polI` is the coordinate its program counter asks for at
each step, `polY` the response it receives.  Then `(polI, polY)` is a sequential experiment
(`SeqExp`, `SeqVar`) and `SeqGapResult` holds: the request times are a faithful schedule and
the clauses of `thm:main-gap-exact` hold with the cost `N_init +` the number of sequential
observations.  The policy's inputs are `ε`, `δ`, `K`, the family, the budgets `T` and the
padding values (which are never read on a requested slot). -/
theorem main_gap_exact_sequential [IsProbabilityMeasure μ] (F : Family K α) (hK2 : 2 ≤ K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {R : ℕ → Fin K → Ω → ℝ} (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ n i ω, R n i ω ∈ Set.Icc (0 : ℝ) 1)
    (hRmean : ∀ n i, μ[R n i | 𝒢 n] =ᵐ[μ] fun _ => θ i)
    (hRvar : ∀ n i, μ[fun ω => (R n i ω - θ i) ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => s i)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqExp μ θ 𝒢 (polI (need13 F ε T) θ R) (polY (need13 F ε T) θ R) ∧
    SeqVar μ θ s 𝒢 (polI (need13 F ε T) θ R) (polY (need13 F ε T) θ R) ∧
    SeqGapResult μ F ε δ θ s 𝒢 T Ninit (polI (need13 F ε T) θ R)
      (polY (need13 F ε T) θ R) := by
  obtain ⟨hE, hV, hdrv⟩ := pot_seq (need13_req F ε (stops_of_tok hδ hT)) hθ hRm hRr hRmean hRvar
  exact ⟨hE, hV, main_gap_exact_driven F hK2 hε hε4 hδ hδ2 hθ hs hE hV hT hNi hdrv⟩

/-- **`thm:main-gap-exact` for the sequentially executed policy on the Bernoulli sequential
environment**: on `bernSpace θ` with the history filtration `bernG` and the independent
Bernoulli(`θ_i`) potential responses `bernR n i`, with `s_i = θ_i (1 - θ_i)`.  No hypothesis
beyond the parameters: the hypotheses of `main_gap_exact_sequential` are jointly satisfiable. -/
theorem main_gap_exact_sequential_bernoulli (F : Family K α) (hK2 : 2 ≤ K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqGapResult (bernSpace θ) F ε δ θ (fun i => θ i * (1 - θ i)) bernG T Ninit
      (polI (need13 F ε T) θ bernR) (polY (need13 F ε T) θ bernR) := by
  have hRm : ∀ n (i : Fin K), Measurable[(bernG (K := K)) (n + 1)] (bernR n i) := fun n i =>
    measurable_sig bernObs (S := {σ : Slot K | σ.2.1 < n + 1}) (Nat.lt_succ_self n)
  have hN := need13_req F ε (stops_of_tok hδ hT)
  obtain ⟨hE, hV⟩ := bern_seqExp hθ (I := polI (need13 F ε T) θ bernR) (polI_pred hN hRm)
  exact main_gap_exact_driven F hK2 hε hε4 hδ hδ2 hθ (bern_var_range hθ) hE hV hT hNi
    (polI_eq bernR)

/-- **`thm:c13-total` (`eq:c13-total`, explicit constants) for the sequentially executed
policy**: in any sequential experiment driven by the restart policy, if `G > 0`,
`N_init + E[number of sequential observations] ≤
 N_init + C_δ ∑_i [(H - k_i + 2 + ρ/(1-ρ)) B_{i,k_i}(η_H) + 128 D_{i,k_i} c₀ ρ/(1-ρ)²]`.
Composition: `CloseGap.c13_total` with the contracts of `FinalGap.seq_epochContract`,
`seq_epochCostContract` for the policy's own schedule, and the cost identity of
`main_gap_exact_driven`. -/
theorem c13_total_driven [IsProbabilityMeasure μ] (F : Family K α) (hK2 : 2 ≤ K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hG0 : 0 < Gsep F ε θ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K} {Y : ℕ → Ω → ℝ}
    (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit)
    (hdrv : ∀ n ω, I n ω = arm (need13 F ε T) (pad θ) (fun k => Y k ω) n) :
    ∫⁻ ω, (ENNReal.ofReal Ninit + polSteps (need13 F ε T) θ Y ω) ∂μ ≤
      ENNReal.ofReal (Ninit + Cdel δ *
        ∑ i, totalTerm K δ (s i) (kIdx (Gsep F ε θ)) (kIdx (gI F ε θ i))) := by
  obtain ⟨rf, -, -, hcount, -, -⟩ :=
    main_gap_exact_driven F hK2 hε hε4 hδ hδ2 hθ hs hE hV hT hNi hdrv
  exact (lintegral_congr fun ω => by rw [hcount ω]).trans_le
    (CloseGap.c13_total F hδ (by linarith) hε hG0 hθ hs (seq_epochContract hθ hE rf.sched)
      (seq_epochCostContract hθ (fun i => (hs i).1) hE hV rf.sched) hT hNi)

end main13

/-! ## The policy reads only the responses it has received

The program counter keeps a padded table, and the padding used above is `θ_i` (so that the
final table is `FinalGap.seqTab`).  The policy does not know `θ`: its coordinate rule, its
request times and the decisions of the table policy are the same for every padding. -/

section indep

variable {K : ℕ} [NeZero K] {N : (Slot K → ℝ) → Slot K → Prop}

/-- The state before step `n` depends only on the responses of the steps `< n`. -/
lemma run_congr_y (p : Slot K → ℝ) {y y' : ℕ → ℝ} :
    ∀ n, (∀ k, k < n → y k = y' k) → run N p y n = run N p y' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hy
    simp only [run]
    rw [ih fun k hk => hy k (Nat.lt_succ_of_lt hk), hy n (Nat.lt_succ_self n)]

/-- **The coordinate rule of the sequentially executed policy on a potential-outcome
environment does not depend on the padding.** -/
theorem armR_pad_indep (hN : Req N) (p p' : Slot K → ℝ) (r : ℕ → Fin K → ℝ) (n : ℕ) :
    armR N p r n = armR N p' r n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hy : ∀ k, k < n → respR N p r k = respR N p' r k := fun k hk => by
      unfold respR
      rw [ih k hk]
    rw [armR_eq, armR_eq]
    unfold arm pc
    rw [run_congr_y p n hy]
    exact congrArg (fun c : Option (Slot K) => (match c with | some σ => σ.2.2.1 | none => 0))
      (pc_pad_indep hN p p' (respR N p' r) n n le_rfl)

variable {Ω : Type*}

/-- **The policy does not use `θ`**: on every potential-outcome environment the coordinates it
queries and the responses it receives are the same whatever values pad the unexecuted slots. -/
theorem polI_theta_indep (hN : Req N) (θ θ' : Fin K → ℝ) (R : ℕ → Fin K → Ω → ℝ) :
    polI N θ R = polI N θ' R ∧ polY N θ R = polY N θ' R := by
  have h1 : polI N θ R = polI N θ' R := funext fun n => funext fun ω =>
    armR_pad_indep hN (pad θ) (pad θ') (fun k i => R k i ω) n
  refine ⟨h1, ?_⟩
  unfold polY
  rw [h1]

/-- In any sequential experiment, the request times and the number of observations of the
policy do not depend on the padding. -/
theorem polTau_theta_indep (hN : Req N) (θ θ' : Fin K → ℝ) (Y : ℕ → Ω → ℝ) :
    polTau N θ Y = polTau N θ' Y ∧ polSteps N θ Y = polSteps N θ' Y :=
  ⟨funext fun σ => funext fun ω => time_pad_indep hN (pad θ) (pad θ') (fun k => Y k ω) σ,
    funext fun ω => steps_pad_indep hN (pad θ) (pad θ') (fun k => Y k ω)⟩

end indep

section decisions

variable {K : ℕ} [NeZero K] {α : Type*} (F : Family K α) (ε : ℝ) {T : ℕ → ℕ → ℝ}

/-- **The requests of the restarted policy depend only on the requested entries**: two tables
that agree on the slots requested on the first have the same requested slots. -/
theorem need13_congr (hstop : Stops (K := K) T) {x x' : Slot K → ℝ}
    (hag : ∀ σ, need13 F ε T x σ → x σ = x' σ) (σ : Slot K) :
    need13 F ε T x σ ↔ need13 F ε T x' σ :=
  need_congr (need13_req F ε hstop) hag σ

/-- **The decisions of the table policy depend only on the requested entries**: if `x'` agrees
with `x` on the slots requested on `x`, then at every reached round `m` of every entered epoch
`h` the two tables give the same decision state (records `L`, `U` and active set), hence the
same passing actions, the same return decision and the same archive.  With `RunFacts.faithful`
(requested = executed) and `RunFacts.resp` (the entry of an executed slot is the response
received), the decisions of the policy on `seqTab` are functions of the responses actually
received; the padding of the unexecuted slots is never read. -/
theorem dec13_congr (hstop : Stops (K := K) T) {x x' : Slot K → ℝ}
    (hag : ∀ σ, need13 F ε T x σ → x σ = x' σ) {h : ℕ}
    (hE : Entered F ε (loE (evOf coordTab) (calOf coordTab) T x)
      (hiE (evOf coordTab) (calOf coordTab) T x) h) {m : ℕ} (hm : m ≤ h)
    (hNR : NoRet F ε (loE (evOf coordTab) (calOf coordTab) T x h)
      (hiE (evOf coordTab) (calOf coordTab) T x h) m) :
    dec ε (loE (evOf coordTab) (calOf coordTab) T x h)
        (hiE (evOf coordTab) (calOf coordTab) T x h) m =
      dec ε (loE (evOf coordTab) (calOf coordTab) T x' h)
        (hiE (evOf coordTab) (calOf coordTab) T x' h) m :=
  dec_congr' (l' := loE (evOf coordTab) (calOf coordTab) T x' h)
    (u' := hiE (evOf coordTab) (calOf coordTab) T x' h) fun m' hm' j hj =>
    call_congr (hstop h j m' x) fun b ℓ t hℓ ht =>
      hag _ ⟨⟨hE, hm'.trans hm, ⟨fun m'' hm'' => hNR m'' (lt_of_lt_of_le hm'' hm'), hj⟩⟩, hℓ, ht⟩

end decisions

/-! ## The single-epoch policy of `thm:c12`, sequentially executed

The single-epoch policy uses the epoch-`0` slice of the slot table: rounds `m ≤ M = Mc ε`,
calls `Estimate(i, r_m, η)` with one confidence `η = ζ/(K(M+1))`. -/

section halting

variable {K : ℕ} [NeZero K] {N : (Slot K → ℝ) → Slot K → Prop} {p : Slot K → ℝ} {y : ℕ → ℝ}

/-- If the table policy requests finitely many slots on the final table, the sequential run
returns. -/
lemma halts_of_finite (hN : Req N) (hfin : {σ | N (fin N p y) σ}.Finite) :
    ∃ n, pc N p y n = none := by
  by_contra hh
  have hall : ∀ n, ∃ a, pc N p y n = some a := fun n =>
    Option.ne_none_iff_exists'.1 fun h => hh ⟨n, h⟩
  choose a ha using hall
  have hinj : Function.Injective a := fun i j hij => pc_inj (ha i) (hij ▸ ha j)
  refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact exec_need hN n _ (ha n)

lemma steps_ne_top_of_halts (h : ∃ n, pc N p y n = none) : steps N p y ≠ ⊤ := by
  classical
  rw [steps_eq_of_halt (Nat.find_spec h) (fun k hk => Nat.find_min h hk)]
  exact ENNReal.natCast_ne_top _

end halting

section rule12

variable {K : ℕ} [NeZero K] {α : Type*}

/-- **The request rule of the single-epoch policy** (`thm:c12`): slot `(b, 0, i, m, ℓ, t)` is
requested iff `m ≤ M`, the call `(i, m)` is entered, `ℓ` is at most its stopping stage and
`t < 2^ℓ`. -/
def need12 (F : Family K α) (ε : ℝ) (Tt : ℕ → ℝ) (x : Slot K → ℝ) (σ : Slot K) : Prop :=
  σ.2.1 = 0 ∧ σ.2.2.2.1 ≤ Mc ε ∧
  Queried F ε (lo (evOf coordTab 0) (calOf coordTab 0) Tt x)
    (hi (evOf coordTab 0) (calOf coordTab 0) Tt x) σ.2.2.1 σ.2.2.2.1 ∧
  σ.2.2.2.2.1 ≤ stp (evOf coordTab 0) (calOf coordTab 0) Tt σ.2.2.1 σ.2.2.2.1 x ∧
  σ.2.2.2.2.2 < 2 ^ σ.2.2.2.2.1

/-- Every call of the single-epoch routine stops, on every table. -/
def Stops12 (K : ℕ) (Tt : ℕ → ℝ) : Prop :=
  ∀ (i : Fin K) (m : ℕ) (x : Slot K → ℝ),
    ∃ n, StopAt (evOf coordTab 0) (calOf coordTab 0) Tt i m n x

lemma stops12_of_tok {η : ℝ} (hη : 0 < η) {Tt : ℕ → ℝ} (hT : TOK η Tt) : Stops12 K Tt :=
  fun i m x => ⟨_, stp_spec' (evOf coordTab 0) (calOf coordTab 0) Tt hη hT i m x⟩

variable (F : Family K α) (ε : ℝ) {Tt : ℕ → ℝ}

lemma need12_localN (hstop : Stops12 K Tt) (x x' : Slot K → ℝ) (σ : Slot K)
    (hag : ∀ σ', key σ' < key σ → need12 F ε Tt x σ' → x σ' = x' σ')
    (hN : need12 F ε Tt x σ) : need12 F ε Tt x' σ := by
  obtain ⟨b, h, i, m, ℓ, t⟩ := σ
  obtain ⟨hh, hmM, hQ, hℓ, ht⟩ := hN
  dsimp only at hh hmM hQ hℓ ht
  subst hh
  refine ⟨rfl, hmM, ?_, ?_, ht⟩
  · refine queried_congr' F (l' := lo (evOf coordTab 0) (calOf coordTab 0) Tt x')
      (u' := hi (evOf coordTab 0) (calOf coordTab 0) Tt x') (fun m' hm' j hj => ?_) hQ
    have hQ' : Queried F ε (lo (evOf coordTab 0) (calOf coordTab 0) Tt x)
        (hi (evOf coordTab 0) (calOf coordTab 0) Tt x) j m' :=
      ⟨fun m'' hm'' => hQ.1 m'' (lt_trans hm'' hm'), hj⟩
    exact call_congr (hstop j m' x) fun b' ℓ' t' hℓ' ht' => hag _ (by
      rw [key_lt]
      exact Or.inr ⟨rfl, Or.inl hm'⟩) ⟨rfl, le_trans (le_of_lt hm') hmM, hQ', hℓ', ht'⟩
  · show ℓ ≤ stp (evOf coordTab 0) (calOf coordTab 0) Tt i m x'
    rw [le_stp_iff (hstop i m x')]
    intro ℓ' hℓ'
    rw [← stopAt_congr' (x := x) (x' := x') fun b' t' ht' => hag _ (by
      rw [key_lt]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hℓ'⟩⟩⟩)
      ⟨rfl, hmM, hQ, hℓ'.le.trans hℓ, ht'⟩]
    exact (le_stp_iff (hstop i m x) ℓ).1 hℓ ℓ' hℓ'

lemma need12_start (x : Slot K → ℝ) : need12 F ε Tt x slot0 := by
  refine ⟨rfl, Nat.zero_le _, ⟨fun m' hm' => absurd hm' (Nat.not_lt_zero _), ?_⟩,
    Nat.zero_le _, by norm_num [slot0]⟩
  show (0 : Fin K) ∈ (init : St K).A
  simp [init]

lemma need12_meas (σ : Slot K) : MeasurableSet {x : Slot K → ℝ | need12 F ε Tt x σ} := by
  obtain ⟨b, h, i, m, ℓ, t⟩ := σ
  have hlo : ∀ j m', Measurable fun x : Slot K → ℝ =>
      lo (evOf coordTab 0) (calOf coordTab 0) Tt x j m' := fun j m' =>
    measurable_lo (fun _ _ => measurable_coordTab _) (fun _ _ => measurable_coordTab _)
  have hhi : ∀ j m', Measurable fun x : Slot K → ℝ =>
      hi (evOf coordTab 0) (calOf coordTab 0) Tt x j m' := fun j m' =>
    measurable_hi (fun _ _ => measurable_coordTab _) (fun _ _ => measurable_coordTab _)
  have hQ : MeasurableSet (QSet F ε (lo (evOf (coordTab (K := K)) 0) (calOf coordTab 0) Tt)
      (hi (evOf coordTab 0) (calOf coordTab 0) Tt) i m) :=
    measurableSet_QSet F ε (n := m) (fun j m' _ => hlo j m') (fun j m' _ => hhi j m') i le_rfl
  have hS : MeasurableSet {x : Slot K → ℝ |
      ℓ ≤ stp (evOf coordTab 0) (calOf coordTab 0) Tt i m x} :=
    measurableSet_le measurable_const
      (measurable_stp (fun _ _ => measurable_coordTab _) (fun _ _ => measurable_coordTab _))
  exact (MeasurableSet.const (h = 0)).inter ((MeasurableSet.const (m ≤ Mc ε)).inter
    (hQ.inter (hS.inter (MeasurableSet.const (t < 2 ^ ℓ)))))

/-- The single-epoch policy requests finitely many slots, on every table. -/
lemma need12_finite (x : Slot K → ℝ) : {σ | need12 F ε Tt x σ}.Finite := by
  set L : ℕ := ((univ : Finset (Fin K)) ×ˢ range (Mc ε + 1)).sup
    (fun q => stp (evOf coordTab 0) (calOf coordTab 0) Tt q.1 q.2 x) with hL
  refine ((univ : Finset Bool) ×ˢ range 1 ×ˢ (univ : Finset (Fin K)) ×ˢ range (Mc ε + 1) ×ˢ
    range (L + 1) ×ˢ range (2 ^ L)).finite_toSet.subset ?_
  rintro ⟨b', h', i', m', ℓ', t'⟩ ⟨hh, hmM, -, hℓ, ht⟩
  dsimp only at hh hmM hℓ ht
  have hℓL : ℓ' ≤ L := hℓ.trans (Finset.le_sup (f := fun q : Fin K × ℕ =>
      stp (evOf coordTab 0) (calOf coordTab 0) Tt q.1 q.2 x)
    (b := (i', m')) (by simp; omega))
  have htL : t' < 2 ^ L := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) hℓL)
  simp only [coe_product, coe_univ, coe_range, Set.mem_prod, Set.mem_univ, Set.mem_Iio,
    true_and]
  omega

theorem need12_req (hstop : Stops12 K Tt) : Req (need12 F ε Tt) where
  localN := need12_localN F ε hstop
  fin x σ := (need12_finite F ε x).subset fun σ' h => h.2
  start := need12_start F ε
  meas := need12_meas F ε
  succ x b h i m ℓ t hN := ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, lt_trans (Nat.lt_succ_self t) hN.2.2.2.2⟩

open Classical in
/-- **The cost functional of `thm:c12-cost` is the number of requested slots.** -/
theorem need12_count {Ω : Type*} (Z : Slot K → Ω → ℝ) (ω : Ω) :
    ∑' σ : Slot K, (if need12 F ε Tt (fun σ => Z σ ω) σ then (1 : ℝ≥0∞) else 0) =
      ∑ i, ∑ m ∈ range (Mc ε + 1), Ncall F ε (evOf Z 0) (calOf Z 0) Tt i m ω := by
  have inner : ∀ (b : Bool) (h : ℕ) (i : Fin K) (m : ℕ),
      ∑' ℓ : ℕ, ∑' t : ℕ,
        (if need12 F ε Tt (fun σ => Z σ ω) (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0)
        = if (h = 0 ∧ m ≤ Mc ε ∧
            Queried F ε (lo (evOf Z 0) (calOf Z 0) Tt ω) (hi (evOf Z 0) (calOf Z 0) Tt ω) i m)
          then ((∑ ℓ ∈ range (stp (evOf Z 0) (calOf Z 0) Tt i m ω + 1), 2 ^ ℓ : ℕ) : ℝ≥0∞)
          else 0 := by
    intro b h i m
    by_cases hP : h = 0 ∧ m ≤ Mc ε ∧
        Queried F ε (lo (evOf Z 0) (calOf Z 0) Tt ω) (hi (evOf Z 0) (calOf Z 0) Tt ω) i m
    · rw [if_pos hP, ← tsum_stages]
      refine tsum_congr fun ℓ => tsum_congr fun t => ?_
      have e : need12 F ε Tt (fun σ => Z σ ω) (b, h, i, m, ℓ, t) ↔
          (ℓ ≤ stp (evOf Z 0) (calOf Z 0) Tt i m ω ∧ t < 2 ^ ℓ) :=
        ⟨fun hN => ⟨hN.2.2.2.1, hN.2.2.2.2⟩, fun hN => ⟨hP.1, hP.2.1, hP.2.2, hN.1, hN.2⟩⟩
      simp only [e]
    · have : ∀ ℓ t : ℕ,
          (if need12 F ε Tt (fun σ => Z σ ω) (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) = 0 :=
        fun ℓ t => if_neg fun hN => hP ⟨hN.1, hN.2.1, hN.2.2.1⟩
      rw [if_neg hP]
      simp [this]
  have step : ∀ (h : ℕ) (i : Fin K) (m : ℕ),
      ∑' b : Bool, ∑' ℓ : ℕ, ∑' t : ℕ,
        (if need12 F ε Tt (fun σ => Z σ ω) (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) =
      if h = 0 ∧ m ≤ Mc ε then Ncall F ε (evOf Z 0) (calOf Z 0) Tt i m ω else 0 := by
    intro h i m
    simp_rw [inner]
    rw [tsum_fintype, Fintype.sum_bool]
    by_cases hm : h = 0 ∧ m ≤ Mc ε
    · rw [if_pos hm]
      by_cases hQ : Queried F ε (lo (evOf Z 0) (calOf Z 0) Tt ω)
          (hi (evOf Z 0) (calOf Z 0) Tt ω) i m
      · have hω2 : ω ∈ QSet F ε (lo (evOf Z 0) (calOf Z 0) Tt) (hi (evOf Z 0) (calOf Z 0) Tt)
            i m := hQ
        rw [if_pos ⟨hm.1, hm.2, hQ⟩, Ncall, Set.indicator_of_mem hω2, obs]
        push_cast
        rw [← two_mul, mul_sum]
      · have hω2 : ω ∉ QSet F ε (lo (evOf Z 0) (calOf Z 0) Tt) (hi (evOf Z 0) (calOf Z 0) Tt)
            i m := hQ
        rw [if_neg (fun hc => hQ hc.2.2), Ncall, Set.indicator_of_notMem hω2, add_zero]
    · rw [if_neg hm, if_neg (fun hc => hm ⟨hc.1, hc.2.1⟩), add_zero]
  calc ∑' σ : Slot K, (if need12 F ε Tt (fun σ => Z σ ω) σ then (1 : ℝ≥0∞) else 0)
      = ∑' (b : Bool) (h : ℕ) (i : Fin K) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if need12 F ε Tt (fun σ => Z σ ω) (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) := by
        simp_rw [ENNReal.tsum_prod']
    _ = ∑' (h : ℕ) (b : Bool) (i : Fin K) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if need12 F ε Tt (fun σ => Z σ ω) (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        ENNReal.tsum_comm
    _ = ∑' (h : ℕ) (i : Fin K) (b : Bool) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if need12 F ε Tt (fun σ => Z σ ω) (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun h => ENNReal.tsum_comm
    _ = ∑' (h : ℕ) (i : Fin K) (m : ℕ) (b : Bool) (ℓ : ℕ) (t : ℕ),
          (if need12 F ε Tt (fun σ => Z σ ω) (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun h => tsum_congr fun i => ENNReal.tsum_comm
    _ = ∑' (h : ℕ), ∑ i, ∑' m : ℕ,
          (if h = 0 ∧ m ≤ Mc ε then Ncall F ε (evOf Z 0) (calOf Z 0) Tt i m ω else 0) := by
        refine tsum_congr fun h => ?_
        rw [tsum_fintype]
        refine sum_congr rfl fun i _ => ?_
        simp_rw [step]
    _ = ∑ i, ∑ m ∈ range (Mc ε + 1), Ncall F ε (evOf Z 0) (calOf Z 0) Tt i m ω := by
        rw [tsum_eq_single 0 (fun h hh => by
          have : ∀ (i : Fin K) (m : ℕ),
              (if h = 0 ∧ m ≤ Mc ε then Ncall F ε (evOf Z 0) (calOf Z 0) Tt i m ω else 0) = 0 :=
            fun i m => if_neg fun hc => hh hc.1
          simp [this])]
        refine sum_congr rfl fun i _ => ?_
        rw [tsum_eq_sum (s := range (Mc ε + 1))
          (fun m hm => if_neg (fun h' => hm (mem_range.2 (Nat.lt_succ_of_le h'.2))))]
        exact sum_congr rfl fun m hm => if_pos ⟨rfl, Nat.lt_succ_iff.1 (mem_range.1 hm)⟩

end rule12

section main12

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}
  {μ : Measure Ω} {θ s : Fin K → ℝ} {𝒢 : Filtration ℕ m0}

/-- **The conclusions of `thm:c12-safe`, `thm:c12-finite`, `thm:c12-cost` for the sequentially
executed single-epoch policy** in a sequential experiment `(I, Y)`; `X = seqTab` along the
policy's own schedule, `Yev = evOf X 0`, `Ycal = calOf X 0`:
1. `RunFacts`: schedule, faithfulness, injectivity, executed steps = steps before the return;
2. `δ`-safety (`thm:c12-safe`(3));
3. on every path the table policy returns by round `M` and the sequential run stops
   (`thm:c12-finite`);
4. on every path the number of sequential observations is the cost functional
   `∑_{i, m ≤ M} N_{i,m}`;
5. `eq:c12-cost` (first line) and 6. `eq:c12-order` for
   `N_init + E[number of sequential observations]`. -/
def SeqC12Result (μ : Measure Ω) (F : Family K α) (ε δ : ℝ) (θ s : Fin K → ℝ)
    (𝒢 : Filtration ℕ m0) (Tt : ℕ → ℝ) (Ninit : ℝ) (I : ℕ → Ω → Fin K)
    (Y : ℕ → Ω → ℝ) : Prop :=
  RunFacts (need12 F ε Tt) 𝒢 θ I Y ∧
  μ {ω | ∃ m, m ≤ Mc ε ∧
      NoRet F ε (lo (evOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0)
          (calOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0) Tt ω)
        (hi (evOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0)
          (calOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0) Tt ω) m ∧
      ∃ a, Passes F ε (dec ε
          (lo (evOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0)
            (calOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0) Tt ω)
          (hi (evOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0)
            (calOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0) Tt ω) m) a ∧
        ¬ Correct F ε θ a} ≤ ENNReal.ofReal δ ∧
  (∀ ω, (∃ m, m ≤ Mc ε ∧ Returns F ε (dec ε
          (lo (evOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0)
            (calOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0) Tt ω)
          (hi (evOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0)
            (calOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0) Tt ω) m)) ∧
    polSteps (need12 F ε Tt) θ Y ω ≠ ⊤) ∧
  (∀ ω, polSteps (need12 F ε Tt) θ Y ω = ∑ i, ∑ m ∈ range (Mc ε + 1),
    Ncall F ε (evOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0)
      (calOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0) Tt i m ω) ∧
  ∫⁻ ω, (ENNReal.ofReal Ninit + polSteps (need12 F ε Tt) θ Y ω) ∂μ ≤
    ENNReal.ofReal (Ninit + 2 * Cstar K δ ε *
      ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε))) ∧
  (2 ≤ K → δ < 1 / 2 →
    ∫⁻ ω, (ENNReal.ofReal Ninit + polSteps (need12 F ε Tt) θ Y ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 3 * 7312 * 32768 *
        ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
          (Real.log (K / δ) + Real.log (1 / ε))))

/-- **`thm:c12-safe`, `thm:c12-finite`, `thm:c12-cost` for the sequentially executed
single-epoch policy, in any sequential experiment driven by it** (`SeqExp`, `SeqVar`; the
coordinate of each step is the one asked for by the program counter of the policy, `hdrv`).
No schedule hypothesis.  Composition: the schedule `polTau` of the request rule `need12`
(`polTau_sched`, `polTau_faithful`, `need12_req`), the epoch-`0` contracts of
`FinalGap.seq_epochContract`/`seq_epochCostContract`, `CloseC12.c12_safe_concrete`,
`c12_finite_concrete`, `CloseGap.c12_cost`, `c12_cost_order`, and the cost identity
`need12_count`, `tsum_exec_eq_steps`. -/
theorem c12_sequential_driven [IsProbabilityMeasure μ] (F : Family K α) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K} {Y : ℕ → Ω → ℝ}
    (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y)
    {Tt : ℕ → ℝ} (hT : TOK (etaC K δ ε) Tt) {Ninit : ℝ} (hNi : 0 ≤ Ninit)
    (hdrv : ∀ n ω, I n ω = arm (need12 F ε Tt) (pad θ) (fun k => Y k ω) n) :
    SeqC12Result μ F ε δ θ s 𝒢 Tt Ninit I Y := by
  have hη : 0 < etaC K δ ε := etaC_pos K hδ hε
  have hN := need12_req F ε (stops12_of_tok (K := K) hη hT)
  have rf : RunFacts (need12 F ε Tt) 𝒢 θ I Y := runFacts hN hE.adapted hdrv
  have hC := (seq_epochContract hθ hE rf.sched).epoch 0
  have hK := (seq_epochCostContract hθ (fun i => (hs i).1) hE hV rf.sched).epoch 0
  have hfin : ∀ ω, fin (need12 F ε Tt) (pad θ) (fun k => Y k ω) =
      fun σ => seqTab θ Y (polTau (need12 F ε Tt) θ Y) σ ω := fun ω =>
    (funext fun σ => seqTab_polTau σ ω).symm
  have hcount : ∀ ω, polSteps (need12 F ε Tt) θ Y ω = ∑ i, ∑ m ∈ range (Mc ε + 1),
      Ncall F ε (evOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0)
        (calOf (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) 0) Tt i m ω := fun ω => by
    classical
    rw [← rf.count ω, ← need12_count F ε (seqTab θ Y (polTau (need12 F ε Tt) θ Y)) ω]
    refine tsum_congr fun σ => ?_
    by_cases h : polTau (need12 F ε Tt) θ Y σ ω ≠ ⊤
    · rw [if_pos h, if_pos ((rf.faithful ω σ).1 h)]
    · rw [if_neg h, if_neg (fun hN' => h ((rf.faithful ω σ).2 hN'))]
  refine ⟨rf, (c12_safe_concrete F hδ hδ1 hε hε1 hθ hC hT).2.2.1, fun ω => ⟨?_, ?_⟩, hcount,
    ?_, fun hK2 hδ2 => ?_⟩
  · exact (c12_finite_concrete F hε _ _ hη hT).1 ω
  · refine steps_ne_top_of_halts (halts_of_finite hN ?_)
    exact need12_finite F ε _
  · exact (lintegral_congr fun ω => by rw [hcount ω]).trans_le
      (CloseGap.c12_cost F hδ hδ1 hε hε1 hθ hs hC hK hT hNi).1
  · exact (lintegral_congr fun ω => by rw [hcount ω]).trans_le
      (CloseGap.c12_cost_order F hK2 hδ hδ2 hε hε1 hθ hs hC hK hT hNi)

/-- **`thm:c12` for the sequentially executed single-epoch policy on a potential-outcome
environment; no schedule hypothesis** (see `main_gap_exact_sequential` for the setting). -/
theorem c12_sequential [IsProbabilityMeasure μ] (F : Family K α) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {R : ℕ → Fin K → Ω → ℝ} (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ n i ω, R n i ω ∈ Set.Icc (0 : ℝ) 1)
    (hRmean : ∀ n i, μ[R n i | 𝒢 n] =ᵐ[μ] fun _ => θ i)
    (hRvar : ∀ n i, μ[fun ω => (R n i ω - θ i) ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => s i)
    {Tt : ℕ → ℝ} (hT : TOK (etaC K δ ε) Tt) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqExp μ θ 𝒢 (polI (need12 F ε Tt) θ R) (polY (need12 F ε Tt) θ R) ∧
    SeqVar μ θ s 𝒢 (polI (need12 F ε Tt) θ R) (polY (need12 F ε Tt) θ R) ∧
    SeqC12Result μ F ε δ θ s 𝒢 Tt Ninit (polI (need12 F ε Tt) θ R)
      (polY (need12 F ε Tt) θ R) := by
  obtain ⟨hE, hV, hdrv⟩ := pot_seq (need12_req F ε
    (stops12_of_tok (K := K) (etaC_pos K hδ hε) hT)) hθ hRm hRr hRmean hRvar
  exact ⟨hE, hV, c12_sequential_driven F hδ hδ1 hε hε1 hθ hs hE hV hT hNi hdrv⟩

/-- `thm:c12` for the sequentially executed single-epoch policy on the Bernoulli sequential
environment: the hypotheses of `c12_sequential` are jointly satisfiable. -/
theorem c12_sequential_bernoulli (F : Family K α) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {Tt : ℕ → ℝ} (hT : TOK (etaC K δ ε) Tt) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqC12Result (bernSpace θ) F ε δ θ (fun i => θ i * (1 - θ i)) bernG Tt Ninit
      (polI (need12 F ε Tt) θ bernR) (polY (need12 F ε Tt) θ bernR) := by
  have hRm : ∀ n (i : Fin K), Measurable[(bernG (K := K)) (n + 1)] (bernR n i) := fun n i =>
    measurable_sig bernObs (S := {σ : Slot K | σ.2.1 < n + 1}) (Nat.lt_succ_self n)
  have hN := need12_req F ε (stops12_of_tok (K := K) (etaC_pos K hδ hε) hT)
  obtain ⟨hE, hV⟩ := bern_seqExp hθ (I := polI (need12 F ε Tt) θ bernR) (polI_pred hN hRm)
  exact c12_sequential_driven F hδ hδ1 hε hε1 hθ (bern_var_range hθ) hE hV hT hNi
    (polI_eq bernR)

end main12

end

end JointRootCert.SeqSched
