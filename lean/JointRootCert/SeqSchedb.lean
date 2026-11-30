/-
Independent arm streams read sequentially ("the next unread entry of the arm's stream") as a
sequential experiment for the sequentially executed gap-exact policy.

`SeqSched` runs the policy of `thm:c12`/`thm:c13` as a program counter in any sequential
experiment `(I, Y)` whose coordinates are the ones the policy asks for.  Here the environment
is a family of independent streams `Z i k` (`k`-th observation of terminal `i`): a pull of
terminal `i` returns the next unread entry of its stream.  `stream_seqExp`, `stream_seqVar`:
with the natural filtration of the received responses this is a sequential experiment
(`FinalGap.SeqExp`, `SeqVar`); hence `main_gap_exact_streams_sequential`,
`c12_streams_sequential`.  (`FinalGap.main_gap_exact_streams` pre-assigns stream positions to
slots; here positions are assigned by the order of the pulls.)
-/
import JointRootCert.SeqSched

universe u

namespace JointRootCert.SeqSchedb

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewC12 JointRootCert.NewC10 JointRootCert.CloseC12 JointRootCert.FinalGap
open JointRootCert.SeqSched

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

/-! ## Pathwise: reading streams in the order of the pulls -/

section pathwise

variable {K : ℕ} [NeZero K] (N : (Slot K → ℝ) → Slot K → Prop) (p : Slot K → ℝ)

/-- Number of pulls of terminal `i` among the first `n` pulls of the sequence `a`. -/
def cntS (a : ℕ → Fin K) (n : ℕ) (i : Fin K) : ℕ := ((range n).filter fun j => a j = i).card

lemma cntS_congr {a a' : ℕ → Fin K} {n : ℕ} (h : ∀ j, j < n → a j = a' j) (i : Fin K) :
    cntS a n i = cntS a' n i := by
  unfold cntS
  congr 1
  exact filter_congr fun j hj => by rw [h j (mem_range.1 hj)]

lemma cntS_lt {a : ℕ → Fin K} {k n : ℕ} (hk : k < n) : cntS a k (a k) < cntS a n (a k) := by
  unfold cntS
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun j hj => by
    simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨lt_trans hj.1 hk, hj.2⟩)]
  exact ⟨k, by simp [hk], by simp⟩

/-- The first `n` responses, then zeros. -/
def trunc (n : ℕ) (y : ℕ → ℝ) : ℕ → ℝ := fun k => if k < n then y k else 0

variable {N p}

lemma arm_congr_y {y y' : ℕ → ℝ} {k : ℕ} (h : ∀ j, j < k → y j = y' j) :
    arm N p y k = arm N p y' k := by
  unfold arm pc
  rw [run_congr_y p k h]

lemma arm_trunc {y : ℕ → ℝ} {n k : ℕ} (hk : k ≤ n) : arm N p (trunc n y) k = arm N p y k :=
  arm_congr_y fun j hj => if_pos (lt_of_lt_of_le hj hk)

variable (N p)

/-- **The responses received when the policy reads the streams `z` sequentially**: at step `n`
the policy's coordinate `a` is queried and the response is the next unread entry `z a c` of
its stream, `c` being the number of earlier pulls of `a`. -/
def yS (z : Fin K → ℕ → ℝ) : ℕ → ℝ
  | n =>
    z (arm N p (fun k => if h : k < n then yS z k else 0) n)
      (cntS (fun j => arm N p (fun k => if h : k < n then yS z k else 0) j) n
        (arm N p (fun k => if h : k < n then yS z k else 0) n))

/-- The coordinate queried at step `n` when the streams `z` are read sequentially. -/
def armS (z : Fin K → ℕ → ℝ) (n : ℕ) : Fin K := arm N p (yS N p z) n

lemma yS_trunc (z : Fin K → ℕ → ℝ) (n : ℕ) :
    (fun k => if h : k < n then yS N p z k else 0) = trunc n (yS N p z) := by
  funext k
  simp [trunc]

/-- The response of step `n` is the next unread entry of the stream of the queried
coordinate. -/
lemma yS_eq (z : Fin K → ℕ → ℝ) (n : ℕ) :
    yS N p z n = z (armS N p z n) (cntS (armS N p z) n (armS N p z n)) := by
  conv_lhs => rw [yS]
  rw [yS_trunc, arm_trunc le_rfl,
    cntS_congr (a := fun j => arm N p (trunc n (yS N p z)) j) (a' := armS N p z)
      (fun j hj => arm_trunc hj.le)]
  rfl

variable {N p}

lemma yS_of_arms {z : Fin K → ℕ → ℝ} {a : ℕ → Fin K} {n : ℕ}
    (h : ∀ k, k ≤ n → armS N p z k = a k) :
    ∀ k, k ≤ n → yS N p z k = z (a k) (cntS a k (a k)) := by
  intro k hk
  rw [yS_eq, h k hk, cntS_congr (fun j hj => h j (hj.le.trans hk))]

/-- The entries read along the pull sequence `a` during the first `n` steps. -/
def wS (z : Fin K → ℕ → ℝ) (a : ℕ → Fin K) (n : ℕ) : ℕ → ℝ :=
  fun k => if k < n then z (a k) (cntS a k (a k)) else 0

lemma arm_wS_of_arms {z : Fin K → ℕ → ℝ} {a : ℕ → Fin K} {n : ℕ}
    (h : ∀ k, k ≤ n → armS N p z k = a k) : ∀ k, k ≤ n → arm N p (wS z a n) k = a k := by
  intro k hk
  rw [← h k hk]
  refine arm_congr_y fun j hj => ?_
  rw [yS_of_arms h j (hj.le.trans hk)]
  exact if_pos (lt_of_lt_of_le hj hk)

lemma arms_of_arm_wS {z : Fin K → ℕ → ℝ} {a : ℕ → Fin K} {n : ℕ}
    (h : ∀ k, k ≤ n → arm N p (wS z a n) k = a k) : ∀ k, k ≤ n → armS N p z k = a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [← h k hk]
    refine arm_congr_y fun j hj => ?_
    rw [yS_of_arms (n := j) (a := a) (fun i hi => ih i (lt_of_le_of_lt hi hj) (by omega)) j
      le_rfl]
    exact (if_pos (lt_of_lt_of_le hj hk)).symm

end pathwise

/-! ## The stream environment as a sequential experiment -/

section env

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K]
  {N : (Slot K → ℝ) → Slot K → Prop} {θ : Fin K → ℝ}

variable (N θ) in
/-- The response received at step `n` when the policy reads the streams `Z` sequentially. -/
def strY (Z : Fin K → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := yS N (pad θ) (fun i k => Z i k ω) n

variable (N θ) in
/-- The coordinate the policy queries at step `n`. -/
def strI (Z : Fin K → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin K :=
  armS N (pad θ) (fun i k => Z i k ω) n

lemma strI_eq (Z : Fin K → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    strI N θ Z n ω = arm N (pad θ) (fun k => strY N θ Z k ω) n := rfl

/-- The coordinate of step `n` is a measurable function of the sequence of responses. -/
lemma measurableSet_arm (hN : Req N) (θ : Fin K → ℝ) (n : ℕ) (i : Fin K) :
    MeasurableSet {y : ℕ → ℝ | arm N (pad θ) y n = i} := by
  let 𝒢c : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    ⟨fun _ => inferInstance, monotone_const, fun _ => le_rfl⟩
  exact arm_meas_of_measAt (𝒢 := 𝒢c) (Y := fun k y => y k)
    (measAt_all hN (fun n => measurable_pi_apply n) n) i

lemma measurable_trunc {n : ℕ} {Y : ℕ → Ω → ℝ} {m : MeasurableSpace Ω}
    (hY : ∀ j, j < n → Measurable[m] (Y j)) :
    Measurable[m] fun ω => trunc n (fun k => Y k ω) := by
  refine @measurable_pi_lambda _ _ _ m _ _ fun k => ?_
  by_cases h : k < n
  · simpa [trunc, h] using hY k h
  · simp [trunc, h]

lemma measurable_truncFun (n : ℕ) : Measurable (trunc n) :=
  measurable_trunc (Y := fun k (y : ℕ → ℝ) => y k) fun j _ => measurable_pi_apply j

lemma strI_preimage (Z : Fin K → ℕ → Ω → ℝ) (n : ℕ) (i : Fin K) :
    {ω | strI N θ Z n ω = i} =
      (fun ω => trunc n (fun k => strY N θ Z k ω)) ⁻¹' {y | arm N (pad θ) y n = i} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  rw [arm_trunc le_rfl]
  rfl

/-- Extension of a finite pull sequence. -/
def extA {n : ℕ} (a : Fin (n + 1) → Fin K) : ℕ → Fin K :=
  fun j => if h : j < n + 1 then a ⟨j, h⟩ else 0

lemma extA_val {n : ℕ} (a : Fin (n + 1) → Fin K) (k : Fin (n + 1)) : extA a k.val = a k := by
  unfold extA
  rw [dif_pos k.isLt]

variable (N θ) in
/-- The pull sequence of the first `n + 1` steps. -/
def pulls (Z : Fin K → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin (n + 1) → Fin K :=
  fun k => strI N θ Z k.val ω

lemma pulls_iff (Z : Fin K → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (a : Fin (n + 1) → Fin K) :
    pulls N θ Z n ω = a ↔ ∀ k, k ≤ n → armS N (pad θ) (fun i k => Z i k ω) k = extA a k := by
  constructor
  · rintro rfl k hk
    simp [extA, Nat.lt_succ_of_le hk, pulls, strI]
  · intro h
    funext k
    have := h k.val (Nat.lt_succ_iff.1 k.isLt)
    rw [extA_val] at this
    exact this

lemma measurable_strY (hN : Req N) {Z : Fin K → ℕ → Ω → ℝ} (hZ : ∀ i k, Measurable (Z i k)) :
    ∀ n, Measurable (strY N θ Z n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hI : ∀ k, k ≤ n → ∀ i, MeasurableSet {ω | strI N θ Z k ω = i} := fun k hk i => by
      rw [strI_preimage]
      exact measurable_trunc (fun j hj => ih j (lt_of_lt_of_le hj hk)) (measurableSet_arm hN θ k i)
    have hJ : ∀ a, MeasurableSet {ω | pulls N θ Z n ω = a} := fun a => by
      have e : {ω | pulls N θ Z n ω = a} =
          ⋂ k : Fin (n + 1), {ω | strI N θ Z k.val ω = a k} := by
        ext ω
        simp [pulls, funext_iff]
      rw [e]
      exact MeasurableSet.iInter fun k => hI k.val (Nat.lt_succ_iff.1 k.isLt) _
    have e : strY N θ Z n = fun ω =>
        (fun (a : Fin (n + 1) → Fin K) ω =>
          Z (extA a n) (cntS (extA a) n (extA a n)) ω) (pulls N θ Z n ω) ω := by
      funext ω
      exact yS_of_arms ((pulls_iff Z n ω _).1 rfl) n le_rfl
    rw [e]
    exact FinalC11.measurable_cells hJ (g := fun (a : Fin (n + 1) → Fin K) ω =>
      Z (extA a n) (cntS (extA a) n (extA a n)) ω) fun a => hZ _ _

variable (N θ) in
/-- **The history filtration of the sequential run on the streams**: `natF n` is generated by
the responses received before step `n`. -/
def natF (Z : Fin K → ℕ → Ω → ℝ) (hY : ∀ n, Measurable (strY N θ Z n)) : Filtration ℕ m0 where
  seq n := MeasurableSpace.comap (fun ω => trunc n (fun k => strY N θ Z k ω)) inferInstance
  mono' := monotone_nat_of_le_succ fun n => by
    have e : (fun ω => trunc n (fun k => strY N θ Z k ω)) =
        (trunc n) ∘ (fun ω => trunc (n + 1) (fun k => strY N θ Z k ω)) := by
      funext ω
      funext k
      by_cases h : k < n
      · simp [trunc, h, Nat.lt_succ_of_lt h]
      · simp [trunc, h]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_truncFun n).comap_le
  le' n := (measurable_trunc fun j _ => hY j).comap_le

lemma natF_resp (Z : Fin K → ℕ → Ω → ℝ) (hY : ∀ n, Measurable (strY N θ Z n)) {k n : ℕ}
    (hk : k < n) : Measurable[natF N θ Z hY n] (strY N θ Z k) := by
  have h := (measurable_pi_apply k).comp
    (comap_measurable (fun ω => trunc n (fun k => strY N θ Z k ω)))
  have e : (fun y : ℕ → ℝ => y k) ∘ (fun ω => trunc n (fun k => strY N θ Z k ω)) =
      strY N θ Z k := by
    funext ω
    simp [trunc, hk]
  rw [e] at h
  exact h

lemma natF_arm (hN : Req N) (Z : Fin K → ℕ → Ω → ℝ) (hY : ∀ n, Measurable (strY N θ Z n))
    (n : ℕ) (i : Fin K) : MeasurableSet[natF N θ Z hY n] {ω | strI N θ Z n ω = i} :=
  ⟨_, measurableSet_arm hN θ n i, (strI_preimage Z n i).symm⟩

/-- Independence: an entry outside `S` has constant conditional expectation given the entries
in `S`. -/
lemma condExp_sigQ {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hI : iIndepFun X μ) (hX : ∀ q, Measurable (X q)) {q0 : ι} {S : Set ι}
    (hq0 : q0 ∉ S) {g : ℝ → ℝ} (hg : Measurable g) :
    μ[fun ω => g (X q0 ω) | ⨆ q ∈ S, MeasurableSpace.comap (X q) inferInstance] =ᵐ[μ]
      fun _ => ∫ ω, g (X q0 ω) ∂μ := by
  have hind : iIndep (fun q => MeasurableSpace.comap (X q) inferInstance) μ :=
    (iIndepFun_iff_iIndep _ _ _).1 hI
  have h1 := indep_iSup_of_disjoint (fun q => (hX q).comap_le) hind
    (S := {q0}) (T := S) (Set.disjoint_singleton_left.2 hq0)
  rw [_root_.iSup_singleton] at h1
  exact condExp_indep_eq (hX q0).comap_le (iSup₂_le fun q _ => (hX q).comap_le)
    ((hg.comp (comap_measurable (X q0))).stronglyMeasurable) h1

variable {μ : Measure Ω}

/-- **On the event that the first `n + 1` pulls are `a`, the response of step `n` is an entry
of the streams that is independent of the history before step `n`**: the set integral over a
history event of any function of the response is that of its unconditional mean. -/
lemma cell_integral [IsProbabilityMeasure μ] (hN : Req N) {Z : Fin K → ℕ → Ω → ℝ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hInd : iIndepFun (fun q : Fin K × ℕ => Z q.1 q.2) μ) (hY : ∀ n, Measurable (strY N θ Z n))
    {n : ℕ} (a : Fin (n + 1) → Fin K) {B : Set Ω} (hB : MeasurableSet[natF N θ Z hY n] B)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hint : ∀ i k, Integrable (fun ω => g (Z i k ω)) μ) :
    ∫ ω in B ∩ {ω | pulls N θ Z n ω = a}, g (strY N θ Z n ω) ∂μ =
      ∫ _ω in B ∩ {ω | pulls N θ Z n ω = a},
        (∫ ω', g (Z (extA a n) (cntS (extA a) n (extA a n)) ω') ∂μ) ∂μ := by
  classical
  set S : Set (Fin K × ℕ) := {q | ∃ k, k < n ∧ q = (extA a k, cntS (extA a) k (extA a k))}
    with hS
  set sg : MeasurableSpace Ω :=
    ⨆ q ∈ S, MeasurableSpace.comap (Z q.1 q.2) inferInstance with hsg
  have hsg_le : sg ≤ m0 := iSup₂_le fun q _ => (hZ q.1 q.2).comap_le
  have hq : ((extA a n, cntS (extA a) n (extA a n)) : Fin K × ℕ) ∉ S := by
    rintro ⟨k, hk, he⟩
    have h1 : extA a n = extA a k := (Prod.ext_iff.1 he).1
    have h2 : cntS (extA a) n (extA a n) = cntS (extA a) k (extA a k) := (Prod.ext_iff.1 he).2
    have h3 := cntS_lt (a := extA a) hk
    rw [h1] at h2
    omega
  -- the cell is decided by the entries in `S`
  have hcell : MeasurableSet[sg] (B ∩ {ω | pulls N θ Z n ω = a}) := by
    obtain ⟨D, hD, rfl⟩ := hB
    have hW : Measurable[sg] fun ω => wS (fun i k => Z i k ω) (extA a) n := by
      refine @measurable_pi_lambda _ _ _ sg _ _ fun k => ?_
      by_cases h : k < n
      · have hmem : ((extA a k, cntS (extA a) k (extA a k)) : Fin K × ℕ) ∈ S := ⟨k, h, rfl⟩
        have := (comap_measurable (Z (extA a k) (cntS (extA a) k (extA a k)))).mono
          (le_biSup (fun q : Fin K × ℕ => MeasurableSpace.comap (Z q.1 q.2) inferInstance) hmem)
          le_rfl
        simpa [wS, h] using this
      · simp [wS, h]
    have hA : MeasurableSet (D ∩ ⋂ k : Fin (n + 1), {y : ℕ → ℝ | arm N (pad θ) y k = a k}) :=
      hD.inter (MeasurableSet.iInter fun k => measurableSet_arm hN θ k (a k))
    have e : (fun ω => trunc n (fun k => strY N θ Z k ω)) ⁻¹' D ∩
        {ω | pulls N θ Z n ω = a} =
        (fun ω => wS (fun i k => Z i k ω) (extA a) n) ⁻¹'
          (D ∩ ⋂ k : Fin (n + 1), {y : ℕ → ℝ | arm N (pad θ) y k = a k}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iInter]
      have key1 : (∀ k, k ≤ n → armS N (pad θ) (fun i k => Z i k ω) k = extA a k) →
          trunc n (fun k => strY N θ Z k ω) = wS (fun i k => Z i k ω) (extA a) n := by
        intro h
        funext k
        by_cases hk : k < n
        · simp only [trunc, wS, hk, if_true]
          exact yS_of_arms h k hk.le
        · simp [trunc, wS, hk]
      have key2 : (∀ k : Fin (n + 1), arm N (pad θ) (wS (fun i k => Z i k ω) (extA a) n) k
          = a k) ↔ ∀ k, k ≤ n → arm N (pad θ) (wS (fun i k => Z i k ω) (extA a) n) k
            = extA a k := by
        constructor
        · intro h k hk
          have := h ⟨k, Nat.lt_succ_of_le hk⟩
          simpa [extA, Nat.lt_succ_of_le hk] using this
        · intro h k
          have := h k.val (Nat.lt_succ_iff.1 k.isLt)
          rw [extA_val] at this
          exact this
      constructor
      · rintro ⟨hD', hJ⟩
        have harm := (pulls_iff Z n ω a).1 hJ
        rw [key1 harm] at hD'
        exact ⟨hD', key2.2 (arm_wS_of_arms harm)⟩
      · rintro ⟨hD', hA'⟩
        have harm := arms_of_arm_wS (key2.1 hA')
        rw [← key1 harm] at hD'
        exact ⟨hD', (pulls_iff Z n ω a).2 harm⟩
    rw [e]
    exact hW hA
  have hcell0 : @MeasurableSet Ω m0 (B ∩ {ω | pulls N θ Z n ω = a}) := hsg_le _ hcell
  have hce := condExp_sigQ (X := fun q : Fin K × ℕ => Z q.1 q.2) hInd (fun q => hZ q.1 q.2)
    hq hg
  calc ∫ ω in B ∩ {ω | pulls N θ Z n ω = a}, g (strY N θ Z n ω) ∂μ
      = ∫ ω in B ∩ {ω | pulls N θ Z n ω = a},
          g (Z (extA a n) (cntS (extA a) n (extA a n)) ω) ∂μ := by
        refine setIntegral_congr_fun hcell0 fun ω hω => ?_
        show g (strY N θ Z n ω) = g (Z (extA a n) (cntS (extA a) n (extA a n)) ω)
        rw [show strY N θ Z n ω = Z (extA a n) (cntS (extA a) n (extA a n)) ω from
          yS_of_arms ((pulls_iff Z n ω a).1 hω.2) n le_rfl]
    _ = ∫ ω in B ∩ {ω | pulls N θ Z n ω = a},
          (μ[fun ω => g (Z (extA a n) (cntS (extA a) n (extA a n)) ω) | sg]) ω ∂μ :=
        (setIntegral_condExp hsg_le (hint _ _) hcell).symm
    _ = ∫ _ω in B ∩ {ω | pulls N θ Z n ω = a},
          (∫ ω', g (Z (extA a n) (cntS (extA a) n (extA a n)) ω') ∂μ) ∂μ :=
        integral_congr_ae (ae_restrict_of_ae hce)

lemma setIntegral_cells_le {κ : Type*} [Fintype κ] {J : Ω → κ}
    (hJ : ∀ a, MeasurableSet {ω | J ω = a}) {B : Set Ω} (hB : MeasurableSet B) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ a, ∫ ω in B ∩ {ω | J ω = a}, f ω ∂μ ≤ ∫ ω in B ∩ {ω | J ω = a}, g ω ∂μ) :
    ∫ ω in B, f ω ∂μ ≤ ∫ ω in B, g ω ∂μ := by
  have hU : (⋃ a, B ∩ {ω | J ω = a}) = B := by
    ext ω; simp
  have hd : Pairwise (Function.onFun Disjoint fun a => B ∩ {ω | J ω = a}) := fun a b hab =>
    Set.disjoint_left.2 fun ω h1 h2 => hab (h1.2.symm.trans h2.2)
  have e : ∀ {f : Ω → ℝ}, Integrable f μ →
      ∫ ω in B, f ω ∂μ = ∑ a, ∫ ω in B ∩ {ω | J ω = a}, f ω ∂μ := fun {f} hf => by
    rw [← integral_iUnion_fintype (fun a => hB.inter (hJ a)) hd (fun a => hf.integrableOn), hU]
  rw [e hf, e hg]
  exact sum_le_sum fun a _ => h a

/-- A conditional expectation is a.e. at most a function measurable in the σ-field if all set
integrals over the σ-field are. -/
lemma condExp_le_of_setIntegral [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hgm : StronglyMeasurable[m] g)
    (h : ∀ A, MeasurableSet[m] A → ∫ ω in A, f ω ∂μ ≤ ∫ ω in A, g ω ∂μ) :
    μ[f | m] ≤ᵐ[μ] g := by
  have hcm : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have h1 := ae_le_of_forall_setIntegral_le (μ := μ.trim hm) (f := μ[f | m]) (g := g)
    (integrable_condExp.trim hm hcm) (hg.trim hm hgm) (fun A hA _ => by
      rw [← setIntegral_trim hm hcm hA, ← setIntegral_trim hm hgm hA,
        setIntegral_condExp hm hf hA]
      exact h A hA)
  exact ae_le_of_ae_le_trim h1

section thm

variable [IsProbabilityMeasure μ] {s : Fin K → ℝ} {Z : Fin K → ℕ → Ω → ℝ}

lemma integrable_bdd {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  CloseC10.integrable_of_abs_le hf h

lemma pulls_meas (hN : Req N) (hY : ∀ n, Measurable (strY N θ Z n)) (n : ℕ)
    (a : Fin (n + 1) → Fin K) : MeasurableSet {ω | pulls N θ Z n ω = a} := by
  have e : {ω | pulls N θ Z n ω = a} =
      ⋂ k : Fin (n + 1), {ω | strI N θ Z k.val ω = a k} := by
    ext ω
    simp [pulls, funext_iff]
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  rw [strI_preimage]
  exact measurable_trunc (fun j _ => hY j) (measurableSet_arm hN θ k (a k))

/-- **Independent streams read sequentially by the policy form a sequential experiment.**
`Z i k` is the `k`-th entry of the stream of terminal `i`: the entries are independent, lie in
`[0,1]` and those of terminal `i` have mean `θ_i`.  At each step the policy (the program
counter of a request rule `N`) queries a coordinate and receives the next unread entry of its
stream.  With the history filtration `natF` (generated by the responses received so far), the
run `(strI, strY)` satisfies `FinalGap.SeqExp`. -/
theorem stream_seqExp (hN : Req N) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hZ : ∀ i k, Measurable (Z i k)) (hZr : ∀ i k ω, Z i k ω ∈ Set.Icc (0 : ℝ) 1)
    (hInd : iIndepFun (fun q : Fin K × ℕ => Z q.1 q.2) μ)
    (hmean : ∀ i k, ∫ ω, Z i k ω ∂μ = θ i) :
    SeqExp μ θ (natF N θ Z (measurable_strY hN hZ)) (strI N θ Z) (strY N θ Z) := by
  have hY := measurable_strY (θ := θ) hN hZ
  have hrange : ∀ n ω, strY N θ Z n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ω => by
    show yS N (pad θ) (fun i k => Z i k ω) n ∈ _
    rw [yS_eq]
    exact hZr _ _ ω
  refine ⟨natF_arm hN Z hY, fun n => natF_resp Z hY (Nat.lt_succ_self n), hrange, fun n => ?_⟩
  have hIm : Measurable[natF N θ Z hY n] (strI N θ Z n) :=
    @measurable_to_countable' _ _ _ _ (natF N θ Z hY n) _ fun i => natF_arm hN Z hY n i
  have hgm : StronglyMeasurable[natF N θ Z hY n] fun ω => θ (strI N θ Z n ω) :=
    ((measurable_of_finite θ).comp hIm).stronglyMeasurable
  have hYi : Integrable (strY N θ Z n) μ := integrable_bdd (C := 1) (hY n) fun ω => by
    rw [abs_le]; constructor <;> linarith [(hrange n ω).1, (hrange n ω).2]
  have hgi : Integrable (fun ω => θ (strI N θ Z n ω)) μ :=
    integrable_bdd (C := 1) (hgm.measurable.mono ((natF N θ Z hY).le n) le_rfl) fun ω => by
      rw [abs_le]; constructor <;> linarith [(hθ (strI N θ Z n ω)).1, (hθ (strI N θ Z n ω)).2]
  have hZi : ∀ i k, Integrable (fun ω => id (Z i k ω)) μ := fun i k =>
    integrable_bdd (C := 1) (hZ i k) fun ω => by
      show |Z i k ω| ≤ 1
      rw [abs_le]; constructor <;> linarith [(hZr i k ω).1, (hZr i k ω).2]
  have hcellEq : ∀ (B : Set Ω), MeasurableSet[natF N θ Z hY n] B → ∀ a,
      ∫ ω in B ∩ {ω | pulls N θ Z n ω = a}, strY N θ Z n ω ∂μ =
        ∫ ω in B ∩ {ω | pulls N θ Z n ω = a}, θ (strI N θ Z n ω) ∂μ := by
    intro B hB a
    have h1 := cell_integral hN hZ hInd hY a hB (g := id) measurable_id hZi
    simp only [id] at h1
    rw [h1, hmean]
    refine setIntegral_congr_fun (((natF N θ Z hY).le n _ hB).inter (pulls_meas hN hY n a))
      fun ω hω => ?_
    have := (pulls_iff Z n ω a).1 hω.2 n le_rfl
    show θ (extA a n) = θ (strI N θ Z n ω)
    rw [← this]; rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((natF N θ Z hY).le n) hYi
    (fun B _ _ => hgi.integrableOn) (fun B hB _ => ?_) hgm.aestronglyMeasurable).symm
  have hBm := (natF N θ Z hY).le n _ hB
  exact le_antisymm
    (setIntegral_cells_le (pulls_meas hN hY n) hBm hgi hYi fun a => (hcellEq B hB a).ge)
    (setIntegral_cells_le (pulls_meas hN hY n) hBm hYi hgi fun a => (hcellEq B hB a).le)

/-- **Variance bounds for independent streams read sequentially** (`FinalGap.SeqVar`): if the
entries of terminal `i` have variance at most `s_i` around `θ_i`. -/
theorem stream_seqVar (hN : Req N) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i)
    (hZ : ∀ i k, Measurable (Z i k)) (hZr : ∀ i k ω, Z i k ω ∈ Set.Icc (0 : ℝ) 1)
    (hInd : iIndepFun (fun q : Fin K × ℕ => Z q.1 q.2) μ)
    (hvar : ∀ i k, ∫ ω, (Z i k ω - θ i) ^ 2 ∂μ ≤ s i) :
    SeqVar μ θ s (natF N θ Z (measurable_strY hN hZ)) (strI N θ Z) (strY N θ Z) := by
  have hY := measurable_strY (θ := θ) hN hZ
  intro n
  have hrange : ∀ ω, strY N θ Z n ω ∈ Set.Icc (0 : ℝ) 1 := fun ω => by
    show yS N (pad θ) (fun i k => Z i k ω) n ∈ _
    rw [yS_eq]
    exact hZr _ _ ω
  have hIm : Measurable[natF N θ Z hY n] (strI N θ Z n) :=
    @measurable_to_countable' _ _ _ _ (natF N θ Z hY n) _ fun i => natF_arm hN Z hY n i
  have hIm0 : Measurable (strI N θ Z n) := hIm.mono ((natF N θ Z hY).le n) le_rfl
  have hgm : StronglyMeasurable[natF N θ Z hY n] fun ω => s (strI N θ Z n ω) :=
    ((measurable_of_finite s).comp hIm).stronglyMeasurable
  have sq_le : ∀ x t : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      |(x - t) ^ 2| ≤ 1 := fun x t hx ht => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : |x - t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
    calc (x - t) ^ 2 = |x - t| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 1 := one_pow 2
  have hfi : Integrable (fun ω => (strY N θ Z n ω - θ (strI N θ Z n ω)) ^ 2) μ :=
    integrable_bdd (C := 1)
      (((hY n).sub ((measurable_of_finite θ).comp hIm0)).pow_const 2)
      fun ω => sq_le _ _ (hrange ω) ⟨(hθ _).1, (hθ _).2⟩
  obtain ⟨Cs, hCs⟩ : ∃ C : ℝ, ∀ i, |s i| ≤ C :=
    ⟨∑ i, |s i|, fun i => single_le_sum (f := fun i => |s i|) (fun _ _ => abs_nonneg _)
      (mem_univ i)⟩
  have hgi : Integrable (fun ω => s (strI N θ Z n ω)) μ :=
    integrable_bdd (C := Cs) ((measurable_of_finite s).comp hIm0) fun ω => hCs _
  refine condExp_le_of_setIntegral ((natF N θ Z hY).le n) hfi hgi hgm fun B hB => ?_
  have hBm := (natF N θ Z hY).le n _ hB
  refine setIntegral_cells_le (pulls_meas hN hY n) hBm hfi hgi fun a => ?_
  have hcm := hBm.inter (pulls_meas hN hY n a)
  have h1 := cell_integral hN hZ hInd hY a hB (g := fun x => (x - θ (extA a n)) ^ 2)
    ((measurable_id.sub_const _).pow_const 2) (fun i k =>
      integrable_bdd (C := 1) (((hZ i k).sub_const _).pow_const 2) fun ω =>
        sq_le _ _ (hZr i k ω) ⟨(hθ _).1, (hθ _).2⟩)
  have harm : ∀ ω ∈ B ∩ {ω | pulls N θ Z n ω = a}, strI N θ Z n ω = extA a n := fun ω hω =>
    (pulls_iff Z n ω a).1 hω.2 n le_rfl
  calc ∫ ω in B ∩ {ω | pulls N θ Z n ω = a}, (strY N θ Z n ω - θ (strI N θ Z n ω)) ^ 2 ∂μ
      = ∫ ω in B ∩ {ω | pulls N θ Z n ω = a}, (strY N θ Z n ω - θ (extA a n)) ^ 2 ∂μ :=
        setIntegral_congr_fun hcm fun ω hω => by
          show (strY N θ Z n ω - θ (strI N θ Z n ω)) ^ 2 = (strY N θ Z n ω - θ (extA a n)) ^ 2
          rw [harm ω hω]
    _ = ∫ _ω in B ∩ {ω | pulls N θ Z n ω = a},
          (∫ ω', (Z (extA a n) (cntS (extA a) n (extA a n)) ω' - θ (extA a n)) ^ 2 ∂μ) ∂μ := h1
    _ ≤ ∫ _ω in B ∩ {ω | pulls N θ Z n ω = a}, s (extA a n) ∂μ :=
        integral_mono (integrable_const _) (integrable_const _) fun _ => hvar _ _
    _ = ∫ ω in B ∩ {ω | pulls N θ Z n ω = a}, s (strI N θ Z n ω) ∂μ :=
        setIntegral_congr_fun hcm fun ω hω => by
          show s (extA a n) = s (strI N θ Z n ω)
          rw [harm ω hω]

end thm

end env

/-! ## The gap-exact theorems for independent streams read sequentially -/

section main

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}
  {μ : Measure Ω} {θ s : Fin K → ℝ} {Z : Fin K → ℕ → Ω → ℝ}

/-- **`thm:main-gap-exact` for independent arms, each an i.i.d.-type stream read sequentially.**
`Z i k` is the `k`-th entry of the stream of terminal `i`: independent, in `[0,1]`, mean `θ_i`,
variance at most `s_i` (no identical distribution needed).  The restarted precision policy is
run sequentially; each pull of terminal `i` returns the next unread entry of its stream.  Then
all clauses of `thm:main-gap-exact` hold with the cost `N_init +` the number of pulls
(`SeqSched.SeqGapResult`: the policy's request times are a faithful schedule, injective on
executed slots, the executed steps are exactly the steps before the return).  No schedule
hypothesis.  Composition: `stream_seqExp`, `stream_seqVar`, `SeqSched.main_gap_exact_driven`. -/
theorem main_gap_exact_streams_sequential [IsProbabilityMeasure μ] (F : Family K α)
    (hK2 : 2 ≤ K) {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hZ : ∀ i k, Measurable (Z i k)) (hZr : ∀ i k ω, Z i k ω ∈ Set.Icc (0 : ℝ) 1)
    (hInd : iIndepFun (fun q : Fin K × ℕ => Z q.1 q.2) μ)
    (hmean : ∀ i k, ∫ ω, Z i k ω ∂μ = θ i)
    (hvar : ∀ i k, ∫ ω, (Z i k ω - θ i) ^ 2 ∂μ ≤ s i)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqGapResult μ F ε δ θ s
      (natF (need13 F ε T) θ Z (measurable_strY (need13_req F ε (stops_of_tok hδ hT)) hZ))
      T Ninit (strI (need13 F ε T) θ Z) (strY (need13 F ε T) θ Z) := by
  have hN := need13_req F ε (stops_of_tok hδ hT)
  exact main_gap_exact_driven F hK2 hε hε4 hδ hδ2 hθ hs
    (stream_seqExp hN hθ hZ hZr hInd hmean)
    (stream_seqVar hN hθ (fun i => (hs i).1) hZ hZr hInd hvar) hT hNi (fun n ω => rfl)

/-- **`thm:c12-safe`, `thm:c12-finite`, `thm:c12-cost` for independent streams read
sequentially by the single-epoch policy** (`SeqSched.SeqC12Result`). -/
theorem c12_streams_sequential [IsProbabilityMeasure μ] (F : Family K α) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hZ : ∀ i k, Measurable (Z i k)) (hZr : ∀ i k ω, Z i k ω ∈ Set.Icc (0 : ℝ) 1)
    (hInd : iIndepFun (fun q : Fin K × ℕ => Z q.1 q.2) μ)
    (hmean : ∀ i k, ∫ ω, Z i k ω ∂μ = θ i)
    (hvar : ∀ i k, ∫ ω, (Z i k ω - θ i) ^ 2 ∂μ ≤ s i)
    {Tt : ℕ → ℝ} (hT : TOK (etaC K δ ε) Tt) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqC12Result μ F ε δ θ s
      (natF (need12 F ε Tt) θ Z (measurable_strY
        (need12_req F ε (stops12_of_tok (K := K) (etaC_pos K hδ hε) hT)) hZ))
      Tt Ninit (strI (need12 F ε Tt) θ Z) (strY (need12 F ε Tt) θ Z) := by
  have hN := need12_req F ε (stops12_of_tok (K := K) (etaC_pos K hδ hε) hT)
  exact c12_sequential_driven F hδ hδ1 hε hε1 hθ hs
    (stream_seqExp hN hθ hZ hZr hInd hmean)
    (stream_seqVar hN hθ (fun i => (hs i).1) hZ hZr hInd hvar) hT hNi (fun n ω => rfl)

end main

/-! ## Joint satisfiability: Bernoulli streams -/

section bern

variable {K : ℕ} [NeZero K] {α : Type*}

/-- Independent Bernoulli streams on `bernSpace θ`: the `k`-th entry of the stream of terminal
`i`. -/
def bernZ (i : Fin K) (k : ℕ) : (Slot K → ℝ) → ℝ := bernObs (false, k, i, 0, 0, 0)

/-- **`thm:main-gap-exact` for Bernoulli streams read sequentially**: no hypothesis beyond the
parameters, so the hypotheses of `main_gap_exact_streams_sequential` are jointly satisfiable. -/
theorem main_gap_exact_streams_sequential_bernoulli (F : Family K α) (hK2 : 2 ≤ K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    SeqGapResult (bernSpace θ) F ε δ θ (fun i => θ i * (1 - θ i))
      (natF (need13 F ε T) θ bernZ (measurable_strY (need13_req F ε (stops_of_tok hδ hT))
        fun i k => measurable_bernObs _))
      T Ninit (strI (need13 F ε T) θ bernZ) (strY (need13 F ε T) θ bernZ) :=
  main_gap_exact_streams_sequential F hK2 hε hε4 hδ hδ2 hθ (bern_var_range hθ)
    (fun i k => measurable_bernObs _) (fun i k ω => bernObs_range _ ω)
    ((iIndepFun_bernObs θ).precomp
      (g := fun q : Fin K × ℕ => ((false, q.2, q.1, 0, 0, 0) : Slot K)) (fun q q' h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.2.1 h.2.1))
    (fun i k => bernObs_mean hθ false k i 0 0 0) (fun i k => bernObs_var hθ false k i 0 0 0)
    hT hNi

end bern

end

end JointRootCert.SeqSchedb
