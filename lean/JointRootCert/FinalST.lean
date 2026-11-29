/-
Audit round 3, final pass: `thm:observable-completeness-v12` (a)(iii) and (b) as run-level
statements on a finite implicit DAG, and `prop:structural-intersection-risk` (1) for every
cell.

* `GrowRun`, `GrowWrapper`, `grow_wrapper_terminates_valid`, `grow_wrapper_delta_correct`:
  the information-floor wrapper of `thm:observable-completeness-v12` (a) run on a sequence of
  `NewGrow.Prefix`es of a finite `NewGrow.Implicit` graph.  The hypothesis `SoundAt` of
  `CloseST.InfoFloorRun.certified_valid` is derived (prefix cover, leader, soundness of the
  node bounds `U_B`, `U_E`, `U_F`), and "finitely many expansions" is derived from the
  finite graph.  `demo_*` is a compiled non-trivial run.
* `ReserveRun`, `ReserveRun.Rule`, `v12_reserve_procedure`: part (b) as one procedure.
* `commuting_exchange_intersection_all`: `prop:structural-intersection-risk` (1) for every
  cell (root move in the cell, wrong variant in the cell, site absent).
-/
import Mathlib
import JointRootCert.CloseST
import JointRootCert.CloseGrow

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Classical

namespace JointRootCert.FinalST

open JointRootCert.NewST JointRootCert.NewGrow JointRootCert.CloseST

/-! ## `prop:structural-intersection-risk` (1) for every cell -/

section StructInter

variable {M Site K n : Type*} [Fintype K] [DecidableEq M] [DecidableEq Site] [Fintype n]
  [Fintype M] [Fintype Site]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω}

/-- A cell that already contains the root move `a` has no excluded completion: for `ε ≥ 0`
its failure event is empty. -/
theorem cell_with_root_empty (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ)
    (g : M → n → ℝ) (θ : Ω → n → ℝ) (a : M) (P : Finset M) (haP : a ∈ P)
    (hLa : (retained site c Bcap D a).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    {ω | ∃ Z, Legal site c Bcap D Z ∧ P ⊆ Z ∧
        ε < feat g Z ⬝ᵥ θ ω -
          (retained site c Bcap D a).sup' hLa (fun Y => feat g Y ⬝ᵥ θ ω)} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro ω ⟨Z, hZ, hPZ, hgap⟩
  have := Finset.le_sup' (fun Y => feat g Y ⬝ᵥ θ ω) (mem_retained.mpr ⟨hPZ haP, hZ⟩)
  linarith

/-- **`prop:structural-intersection-risk` (1), wrong-variant cell.**  The cell `P` already
contains a wrong variant `b` on the site of the root move `a` (`site b = site a`, `b ≠ a`).
Every legal completion of `P` then contains `b` and no other move on that site, so the only
exchange is the swap `Z ↦ (Z \ {b}) ∪ {a}`.  If the swap passes the capacity test for a
validated envelope `Uw` of the cell (case (ii) of `CloseST.UE`), the cell fails with
probability at most `P((g_b - g_a)ᵀθ > ε)`; otherwise the cell is charged the total mass.
This is the term `p_wrong(P)` of the proposition for such a cell. -/
theorem commuting_wrong_variant_cell (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ)
    (D : ℕ) (g : M → n → ℝ) (θ : Ω → n → ℝ) (a : M) (P : Finset M)
    (hLa : (retained site c Bcap D a).Nonempty) (Uw : K → ℝ)
    (hUw : ValidEnv site c Bcap D P (unusedSites site P) Uw) {b : M} (hbP : b ∈ P)
    (hbs : site b = site a) (hba : b ≠ a) (ε : ℝ) :
    ν {ω | ∃ Z, Legal site c Bcap D Z ∧ P ⊆ Z ∧
        ε < feat g Z ⬝ᵥ θ ω -
          (retained site c Bcap D a).sup' hLa (fun Y => feat g Y ⬝ᵥ θ ω)} ≤
      if ∀ k, Uw k + c a k - c b k ≤ Bcap k then ν {ω | ε < (g b - g a) ⬝ᵥ θ ω}
        else ν Set.univ := by
  split_ifs with hok
  · refine measure_mono ?_
    rintro ω ⟨Z, hZ, hPZ, hgap⟩
    have hbZ := hPZ hbP
    have haZ : a ∉ Z := fun haZ =>
      hba (hZ.2.1 (Finset.mem_coe.mpr hbZ) (Finset.mem_coe.mpr haZ) hbs)
    obtain ⟨hmem, hcon⟩ := swap_retained g hZ haZ hbZ
      (fun m hm hmb hms => hmb (hZ.2.1 (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hbZ)
        (hms.trans hbs.symm)))
      (hUw Z hZ hPZ fun m hm => site_mem_unused hZ hPZ hm) hok
    have hy := Finset.le_sup' (fun y => feat g y ⬝ᵥ θ ω) hmem
    have hΔ : (g b - g a) ⬝ᵥ θ ω =
        feat g Z ⬝ᵥ θ ω - feat g (insert a (Z.erase b)) ⬝ᵥ θ ω := by
      rw [← hcon, sub_dotProduct]
    show ε < (g b - g a) ⬝ᵥ θ ω
    rw [hΔ]
    linarith
  · exact measure_mono (Set.subset_univ _)

/-- **`prop:structural-intersection-risk` (1) for every cell of the commuting-DAG model.**
No assumption on the cell `P` (`CloseST.commuting_exchange_intersection` required the site
of `a` to be absent from `P`).  The wrong-variant term is
`p_wrong(P) = ∑_{b ∈ P wrong variant} [swap test with Uw ? P((g_b - g_a)ᵀθ > ε) : 1]
  + ∑_{β future wrong variant} [swap test with Uβ ? P((g_β - g_a)ᵀθ > ε) : 1]`,
and for every subset `S` of the exchange rows
`P(cell fails) ≤ p_wrong(P) + min{q_QP(G_S, ε), P(G_S θ > ε 1)}`.
Three cases: `a ∈ P` (no excluded completion, `cell_with_root_empty`); a wrong variant of
the site of `a` in `P` (`commuting_wrong_variant_cell`; the first sum, which is then the
whole bound); site absent (`CloseST.commuting_exchange_intersection`; the first sum is
empty). -/
theorem commuting_exchange_intersection_all (site : M → Site) (c : M → K → ℝ)
    (Bcap : K → ℝ) (D : ℕ) (g : M → n → ℝ) (hc : ∀ m k, 0 ≤ c m k) (θ : Ω → n → ℝ) (a : M)
    (P : Finset M) (hLa : (retained site c Bcap D a).Nonempty) (Uw : K → ℝ)
    (hUw : ValidEnv site c Bcap D P (unusedSites site P) Uw) (Uabs : K → ℝ)
    (hUabs : ValidEnv site c Bcap D P ((unusedSites site P).erase (site a)) Uabs)
    (Uβ : M → K → ℝ)
    (hUβ : ∀ β, site β = site a →
      ValidEnv site c Bcap D (insert β P) ((unusedSites site P).erase (site a)) (Uβ β))
    {ε : ℝ} (hε : 0 ≤ ε) (S : Finset {b // b ∈ eligible c Bcap a P Uabs}) :
    ν {ω | ∃ Z, Legal site c Bcap D Z ∧ P ⊆ Z ∧
        ε < feat g Z ⬝ᵥ θ ω -
          (retained site c Bcap D a).sup' hLa (fun Y => feat g Y ⬝ᵥ θ ω)} ≤
      (∑ b ∈ P.filter (fun b => site b = site a ∧ b ≠ a),
          (if ∀ k, Uw k + c a k - c b k ≤ Bcap k then ν {ω | ε < (g b - g a) ⬝ᵥ θ ω}
            else ν Set.univ) +
        ∑ β ∈ wrongVariants site c Bcap D a P,
          (if ∀ k, Uβ β k + c a k - c β k ≤ Bcap k then ν {ω | ε < (g β - g a) ⬝ᵥ θ ω}
            else ν Set.univ)) +
        min (NewV13e.qQP ν S (fun j ω => (g j.1 - g a) ⬝ᵥ θ ω) ε)
          (ν {ω | ∀ j ∈ S, ε < (g j.1 - g a) ⬝ᵥ θ ω}) := by
  by_cases haP : a ∈ P
  · rw [cell_with_root_empty site c Bcap D g θ a P haP hLa hε, measure_empty]
    exact zero_le
  by_cases hw : ∃ b ∈ P, site b = site a ∧ b ≠ a
  · obtain ⟨b, hbP, hbs, hba⟩ := hw
    refine (commuting_wrong_variant_cell site c Bcap D g θ a P hLa Uw hUw hbP hbs hba ε).trans ?_
    calc (if ∀ k, Uw k + c a k - c b k ≤ Bcap k then ν {ω | ε < (g b - g a) ⬝ᵥ θ ω}
            else ν Set.univ)
        ≤ ∑ b ∈ P.filter (fun b => site b = site a ∧ b ≠ a),
          (if ∀ k, Uw k + c a k - c b k ≤ Bcap k then ν {ω | ε < (g b - g a) ⬝ᵥ θ ω}
            else ν Set.univ) :=
          Finset.single_le_sum
            (f := fun b => if ∀ k, Uw k + c a k - c b k ≤ Bcap k then
              ν {ω | ε < (g b - g a) ⬝ᵥ θ ω} else ν Set.univ)
            (fun _ _ => zero_le) (Finset.mem_filter.mpr ⟨hbP, hbs, hba⟩)
      _ ≤ _ := le_add_right (le_add_right le_rfl)
  · have hPs : ∀ b ∈ P, site b ≠ site a := by
      intro b hbP hbs
      by_cases hba : b = a
      · exact haP (hba ▸ hbP)
      · exact hw ⟨b, hbP, hbs, hba⟩
    refine (commuting_exchange_intersection site c Bcap D g hc θ a P hPs hLa Uabs hUabs Uβ hUβ
      hε S).trans ?_
    gcongr
    exact le_add_self

end StructInter

/-! ## Growing runs on a finite implicit DAG -/

section Grow

variable {V A : Type*} [Fintype V] {G : Implicit V A}

/-- The number of unexpanded non-terminal vertices of `G^*` (the potential of the proof of
`thm:observable-completeness-v12`: "each expansion shrinks the finite set `V^* \ I_t`"). -/
noncomputable def pot (P : Prefix G) : ℕ := (univ.filter fun v => v ∉ G.term ∧ v ∉ P.X).card

/-- An expansion strictly decreases the potential. -/
lemma pot_expand (P : Prefix G) {v : V} (hv : P.sink v) (hnt : v ∉ G.term) :
    pot (P.expand v hv hnt) < pot P := by
  unfold pot
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨v, ?_, ?_⟩)
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact ⟨hu.1, fun h => hu.2 (Or.inr h)⟩
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨hnt, hv.2⟩
  · simp only [mem_filter, mem_univ, true_and, not_and, not_not]
    exact fun _ => Or.inl rfl

/-- The terminals of `G^*`, as a type (the index set `X` of `CloseST.InfoFloorRun`). -/
abbrev TermT (G : Implicit V A) : Type _ := {z : V // z ∈ G.term}

/-- Features restricted to terminals. -/
abbrev tφ (G : Implicit V A) {n : Type*} (φ : V → n → ℝ) : TermT G → n → ℝ := fun z => φ z.1

/-- `S^*(a)` as a set of terminals. -/
noncomputable def Sx (G : Implicit V A) (a : A) : Finset (TermT G) :=
  univ.filter fun z => z.1 ∈ G.Sstar a

lemma Sx_nonempty (hS : ∀ a, (G.Sstar a).Nonempty) (a : A) : (Sx G a).Nonempty := by
  obtain ⟨z, hz⟩ := hS a
  have hz' : z ∈ G.term ∧ G.Reach (G.act a) z := by
    simpa [Implicit.Sstar, Implicit.Zof] using hz
  exact ⟨⟨z, hz'.1⟩, mem_filter.mpr ⟨mem_univ _, hz⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The regret of `CloseST.InfoFloorRun` on the terminal type dominates
`NewGrow.trueRegret` on the implicit graph (they are equal; only this direction is used). -/
lemma trueRegret_le_regret (φ : V → n → ℝ) (θ : n → ℝ) (a : A) (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar a).Nonempty) [Nonempty (TermT G)] (hS' : ∀ a, (Sx G a).Nonempty) :
    trueRegret G (fun z => φ z ⬝ᵥ θ) a hZ hS ≤
      InfoFloorRun.regret (tφ G φ) θ (Sx G) hS' a := by
  unfold trueRegret InfoFloorRun.regret
  have h1 : G.Zall.sup' hZ (fun z => φ z ⬝ᵥ θ) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun z : TermT G => tφ G φ z ⬝ᵥ θ) :=
    sup'_le _ _ fun z hz =>
      le_sup' (fun z : TermT G => tφ G φ z ⬝ᵥ θ)
        (mem_univ (⟨z, by simpa [Implicit.Zall] using hz⟩ : TermT G))
  have h2 : (Sx G a).sup' (hS' a) (fun z : TermT G => tφ G φ z ⬝ᵥ θ) ≤
      (G.Sstar a).sup' hS (fun z => φ z ⬝ᵥ θ) :=
    sup'_le _ _ fun y hy => le_sup' (fun z => φ z ⬝ᵥ θ) (mem_filter.mp hy).2
  linarith

variable {M Site K : Type*} [Fintype K] [DecidableEq M] [DecidableEq Site] [Fintype M]
  [Fintype Site]

/-- **An optional symbolic exchange certificate for a materialised outside terminal `z`**
(`prop:v12-composition` with `thm:ev9-ev12-symbolic` (b)).  The implicit graph carries a
commuting-upgrade interpretation: every terminal `z'` is a legal completion `mv z'` with
additive feature `φ(z') = ∑_{m ∈ mv z'} g_m`, every legal completion is a terminal, and a
completion containing the root move `rm a'` lies in `S^*(a')`.  The terminal `z` is excluded
(`rm a ∉ mv z`), and `u` is the value `CloseST.UE` of a cell `P ⊆ mv z` computed with
validated capacity envelopes, a mixture `w` on the eligible swaps, the support function `h`
of the confidence set and zero residual penalties. -/
def ExchCert (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ) (g : M → n → ℝ)
    (mv : TermT G → Finset M) (rm : A → M) (φ : V → n → ℝ) (h : (n → ℝ) → ℝ) (a : A)
    (z : TermT G) (u : EReal) : Prop :=
  (∀ m k, 0 ≤ c m k) ∧ (∀ z', Legal site c Bcap D (mv z')) ∧
  (∀ z' : TermT G, φ z'.1 = ∑ m ∈ mv z', g m) ∧
  (∀ a' (z' : TermT G), rm a' ∈ mv z' → z'.1 ∈ G.Sstar a') ∧
  (∀ Y, Legal site c Bcap D Y → ∃ z', mv z' = Y) ∧ rm a ∉ mv z ∧
  ∃ (P : Finset M) (Uw Uabs : K → ℝ) (Uβ : M → K → ℝ) (w : M → ℝ), P ⊆ mv z ∧
    ValidEnv site c Bcap D P (unusedSites site P) Uw ∧
    ValidEnv site c Bcap D P ((unusedSites site P).erase (site (rm a))) Uabs ∧
    (∀ β, site β = site (rm a) →
      ValidEnv site c Bcap D (insert β P) ((unusedSites site P).erase (site (rm a))) (Uβ β)) ∧
    ((eligible c Bcap (rm a) P Uabs).Nonempty →
      (∀ b ∈ eligible c Bcap (rm a) P Uabs, 0 ≤ w b) ∧
        ∑ b ∈ eligible c Bcap (rm a) P Uabs, w b = 1) ∧
    u = CloseST.UE site c Bcap D g h (fun _ => 0) (rm a) P Uw Uabs Uβ w

/-- **A run of the information-floor wrapper on a growing prefix of a finite implicit DAG.**
At checkpoint `t`: the canonical prefix-DAG `Pfx t`, the stored precision matrix `Vm t`,
the estimate `m t`, the radius `β t`, the candidate root action `act t`, the empirical
leader `y t`, for every outside sink `v` a dual mixture `p t v` over `T_t(a_t)`, the
optional symbolic bound `UE t z` of a materialised outside terminal (`⊤` when unused), the
bound `UF t v` of an outside frontier node, the active challenger, the measurement proposal
and the rate maximiser. -/
structure GrowRun (G : Implicit V A) (n : Type*) where
  /-- prefix-DAG -/
  Pfx : ℕ → Prefix G
  /-- stored precision matrix -/
  Vm : ℕ → Matrix n n ℝ
  /-- estimate -/
  m : ℕ → n → ℝ
  /-- confidence radius -/
  β : ℕ → ℝ
  /-- candidate root action -/
  act : ℕ → A
  /-- empirical-best materialised terminal -/
  y : ℕ → TermT G
  /-- dual mixture of an outside sink over `T_t(a_t)` -/
  p : ℕ → V → V → ℝ
  /-- optional symbolic bound of a materialised outside terminal -/
  UE : ℕ → TermT G → EReal
  /-- bound of an outside frontier node -/
  UF : ℕ → V → EReal
  /-- active challenger -/
  ch : ℕ → TermT G ⊕ V
  /-- post-override measurement proposal -/
  xprop : ℕ → TermT G
  /-- rate maximiser -/
  xmax : ℕ → TermT G

namespace GrowRun

variable (R : GrowRun G n) (φ : V → n → ℝ)

/-- The inside mixture feature `φ_p = ∑_{y ∈ T_t(a_t)} p_y φ_y` of the outside sink `v`. -/
noncomputable def q (t : ℕ) (v : V) : n → ℝ :=
  ∑ y ∈ (R.Pfx t).Ta (R.act t), R.p t v y • φ y

/-- The weak-dual conic value `(x - φ_p)ᵀm_t + β_t ‖x - φ_p‖_{V_t⁻¹}` of a feature `x` at the
outside sink `v` (`eq:growing-split-socp` with `ξ̄ = 0`). -/
noncomputable def conic (t : ℕ) (v : V) (x : n → ℝ) : ℝ :=
  (x - R.q φ t v) ⬝ᵥ R.m t + R.β t * Real.sqrt (qinv (R.Vm t) (x - R.q φ t v))

/-- The `CloseST.InfoFloorRun` of a growing run: `T_t` are the terminal sinks of the prefix,
the active outside nodes are all outside sinks `(T_t \ T_t(a_t)) ∪ (F_t \ F_t(a_t))`, the
certificate bound of an outside terminal `z` is its conic value `D̂_t(z, T_t(a_t))`, and the
potential is the number of unexpanded non-terminal vertices. -/
noncomputable def toRun : InfoFloorRun n (TermT G) V A where
  V := R.Vm
  m := R.m
  β := R.β
  T := fun t => univ.filter fun z => z.1 ∈ (R.Pfx t).T
  act := R.act
  y := R.y
  OT := fun t => univ.filter fun z => z.1 ∈ (R.Pfx t).O (R.act t)
  OF := fun t => ((R.Pfx t).O (R.act t)).filter fun v => v ∉ G.term
  UB := fun t z => R.conic φ t z.1 (φ z.1)
  UE := R.UE
  UF := R.UF
  ch := R.ch
  xprop := R.xprop
  xmax := R.xmax
  pot := fun t => pot (R.Pfx t)

lemma mem_toRun_T {t : ℕ} {z : TermT G} : z ∈ (R.toRun φ).T t ↔ z.1 ∈ (R.Pfx t).T := by
  simp [toRun]

lemma mem_toRun_OT {t : ℕ} {z : TermT G} :
    z ∈ (R.toRun φ).OT t ↔ z.1 ∈ (R.Pfx t).O (R.act t) := by
  simp [toRun]

lemma mem_toRun_OF {t : ℕ} {v : V} :
    v ∈ (R.toRun φ).OF t ↔ v ∈ (R.Pfx t).O (R.act t) ∧ v ∉ G.term := by
  simp [toRun]

/-- The checkpoint is certified (every outside sink has bound at most `ε`). -/
def Cert (ε : ℝ) (t : ℕ) : Prop := (R.toRun φ).Certified (tφ G φ) ε t

/-- **Weak duality at one outside sink, on the coverage event.**  For any probability
vector `p` on `T_t(a_t)` and any feature `x`,
`xᵀθ^* - max_{y ∈ S^*(a_t)} φ_yᵀθ^* ≤ (x - φ_p)ᵀm_t + β_t ‖x - φ_p‖_{V_t⁻¹}`.
This is the per-node inequality behind `NewGrow.certificate_sound` (with
`NewGrow.Prefix.Ta_subset_Sstar` for the inside mixture). -/
lemma conic_sound {θ : n → ℝ} {t : ℕ} (hcov : (R.toRun φ).Cover θ t) {v : V}
    (hp0 : ∀ y, 0 ≤ R.p t v y) (hp1 : ∑ y ∈ (R.Pfx t).Ta (R.act t), R.p t v y = 1)
    (hS : ∀ a, (Sx G a).Nonempty) (x : n → ℝ) :
    x ⬝ᵥ θ - (Sx G (R.act t)).sup' (hS _) (fun y => tφ G φ y ⬝ᵥ θ) ≤ R.conic φ t v x := by
  have hq : R.q φ t v ⬝ᵥ θ ≤ (Sx G (R.act t)).sup' (hS _) (fun y => tφ G φ y ⬝ᵥ θ) := by
    unfold q
    rw [sum_dotProduct]
    calc ∑ y ∈ (R.Pfx t).Ta (R.act t), (R.p t v y • φ y) ⬝ᵥ θ
        ≤ ∑ y ∈ (R.Pfx t).Ta (R.act t),
            R.p t v y * (Sx G (R.act t)).sup' (hS _) (fun y => tφ G φ y ⬝ᵥ θ) := by
          refine sum_le_sum fun y hy => ?_
          rw [smul_dotProduct, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (hp0 y)
          have hyt : y ∈ G.term := by
            have : (R.Pfx t).sink y ∧ y ∈ G.term ∧ (R.Pfx t).reach (R.act t) y := by
              simpa [Prefix.Ta] using hy
            exact this.2.1
          exact le_sup' (fun y : TermT G => tφ G φ y ⬝ᵥ θ)
            (mem_filter.mpr ⟨mem_univ (⟨y, hyt⟩ : TermT G),
              (R.Pfx t).Ta_subset_Sstar (R.act t) hy⟩)
      _ = _ := by rw [← sum_mul, hp1, one_mul]
  have hc : (x - R.q φ t v) ⬝ᵥ (θ - R.m t) ≤
      R.β t * Real.sqrt (qinv (R.Vm t) (x - R.q φ t v)) := hcov _
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct] at hc
  unfold conic
  rw [sub_dotProduct]
  linarith

end GrowRun

/-- **The information-floor wrapper of `thm:observable-completeness-v12` (a) on a growing
prefix-DAG.**  Checkpoint data (all checkpoints; a stopped run is frozen):
* `leader`: `y_t ∈ T_t(a_t)` is an empirical-best materialised terminal;
* `dual`: each outside sink carries a probability vector on `T_t(a_t)`;
* `UF_dom`: the bound of an outside frontier node dominates the conic value over its
  envelope `Φ̂(v)` (a computed upper bound of `sup_{x ∈ Φ̂(v)}`; no statement about `θ^*`);
* `UE_spec`: the optional symbolic bound is either unused (`⊤`) or an exchange certificate.
Control flow at an uncertified checkpoint, as in `CloseST.InfoFloorRun.Wrapper`: measure
the proposal if it passes the floor test, else the rate maximiser if it passes, else expand
the active challenger; a measurement leaves the prefix unchanged, an expansion of `v`
replaces it by `Prefix.expand v` and leaves `V_t` unchanged. -/
structure GrowWrapper (R : GrowRun G n) (φ : V → n → ℝ) (Φ : V → Set (n → ℝ))
    (cost : TermT G → ℝ) (ϑ cmax ε : ℝ) (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ)
    (D : ℕ) (g : M → n → ℝ) (mv : TermT G → Finset M) (rm : A → M) : Prop where
  leader : ∀ t, (R.y t).1 ∈ (R.Pfx t).Ta (R.act t) ∧
    ∀ z ∈ (R.toRun φ).T t, φ z.1 ⬝ᵥ R.m t ≤ φ (R.y t).1 ⬝ᵥ R.m t
  dual : ∀ t, ∀ v ∈ (R.Pfx t).O (R.act t),
    (∀ y, 0 ≤ R.p t v y) ∧ ∑ y ∈ (R.Pfx t).Ta (R.act t), R.p t v y = 1
  UF_dom : ∀ t, ∀ v ∈ (R.Pfx t).O (R.act t), v ∉ G.term → ∀ x ∈ Φ v,
    ((R.conic φ t v x : ℝ) : EReal) ≤ R.UF t v
  UE_spec : ∀ t, ∀ z : TermT G, z.1 ∈ (R.Pfx t).O (R.act t) →
    R.UE t z = ⊤ ∨ ExchCert site c Bcap D g mv rm φ
      (fun v => v ⬝ᵥ R.m t + R.β t * Real.sqrt (qinv (R.Vm t) v)) (R.act t) z (R.UE t z)
  challenger : ∀ t, ¬ R.Cert φ ε t →
    Sum.elim (fun z => z ∈ (R.toRun φ).OT t ∧ (ε : EReal) < (R.toRun φ).Utilde (tφ G φ) t z)
      (fun v => v ∈ (R.toRun φ).OF t ∧ (ε : EReal) < R.UF t v) (R.ch t)
  prop_mem : ∀ t, ¬ R.Cert φ ε t → R.xprop t ∈ (R.toRun φ).T t
  xmax_spec : ∀ t, ¬ R.Cert φ ε t → R.xmax t ∈ (R.toRun φ).T t ∧
    ∀ x ∈ (R.toRun φ).T t,
      (R.toRun φ).J (tφ G φ) cost t x ≤ (R.toRun φ).J (tφ G φ) cost t (R.xmax t)
  step : ∀ t, ¬ R.Cert φ ε t →
    ((R.toRun φ).tau ϑ cmax ε t ≤ (R.toRun φ).J (tφ G φ) cost t (R.xprop t) ∧
      R.Vm (t + 1) = R.Vm t + vecMulVec (φ (R.xprop t).1) (φ (R.xprop t).1) ∧
      R.Pfx (t + 1) = R.Pfx t) ∨
    ((R.toRun φ).J (tφ G φ) cost t (R.xprop t) < (R.toRun φ).tau ϑ cmax ε t ∧
      (R.toRun φ).tau ϑ cmax ε t ≤ (R.toRun φ).J (tφ G φ) cost t (R.xmax t) ∧
      R.Vm (t + 1) = R.Vm t + vecMulVec (φ (R.xmax t).1) (φ (R.xmax t).1) ∧
      R.Pfx (t + 1) = R.Pfx t) ∨
    ((R.toRun φ).J (tφ G φ) cost t (R.xprop t) < (R.toRun φ).tau ϑ cmax ε t ∧
      (R.toRun φ).J (tφ G φ) cost t (R.xmax t) < (R.toRun φ).tau ϑ cmax ε t ∧
      ∀ v (hv : (R.Pfx t).sink v) (hnt : v ∉ G.term), R.ch t = Sum.inr v →
        R.Vm (t + 1) = R.Vm t ∧ R.Pfx (t + 1) = (R.Pfx t).expand v hv hnt)

namespace GrowWrapper

variable {R : GrowRun G n} {φ : V → n → ℝ} {Φ : V → Set (n → ℝ)} {cost : TermT G → ℝ}
  {ϑ cmax ε : ℝ} {site : M → Site} {c : M → K → ℝ} {Bcap : K → ℝ} {D : ℕ} {g : M → n → ℝ}
  {mv : TermT G → Finset M} {rm : A → M}

/-- A growing wrapper is a `CloseST.InfoFloorRun.Wrapper`: the potential (number of
unexpanded non-terminal vertices) is unchanged by a measurement and strictly decreased by
an expansion (`pot_expand`), so "finitely many expansions" is derived from the finite
graph. -/
theorem toWrapper (W : GrowWrapper R φ Φ cost ϑ cmax ε site c Bcap D g mv rm) :
    (R.toRun φ).Wrapper (tφ G φ) cost ϑ cmax ε where
  outside_sub := by
    intro t z hz
    have hz' := (R.mem_toRun_OT φ).mp hz
    refine (R.mem_toRun_T φ).mpr ?_
    simp only [Prefix.O, Prefix.T, mem_filter, mem_univ, true_and] at hz' ⊢
    exact ⟨hz'.1, z.2⟩
  leader := fun t _ => by
    obtain ⟨hy, hbest⟩ := W.leader t
    refine ⟨(R.mem_toRun_T φ).mpr ?_, hbest⟩
    simp only [Prefix.Ta, Prefix.T, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy.1, hy.2.1⟩
  challenger := W.challenger
  prop_mem := W.prop_mem
  xmax_spec := W.xmax_spec
  step := fun t h => by
    rcases W.step t h with ⟨h1, hV, hP⟩ | ⟨h1, h2, hV, hP⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, hV, le_of_eq (congrArg pot hP)⟩
    · exact Or.inr (Or.inl ⟨h1, h2, hV, le_of_eq (congrArg pot hP)⟩)
    · refine Or.inr (Or.inr ⟨h1, h2, fun v hv => ?_⟩)
      have hv' : R.ch t = Sum.inr v := hv
      have hc := W.challenger t h
      rw [hv'] at hc
      obtain ⟨hvO, hnt⟩ := (R.mem_toRun_OF φ).mp hc.1
      have hs : (R.Pfx t).sink v := by
        have : (R.Pfx t).sink v ∧ ¬ (R.Pfx t).reach (R.act t) v := by
          simpa [Prefix.O] using hvO
        exact this.1
      obtain ⟨hV, hP⟩ := h3 v hs hnt hv
      refine ⟨hV, ?_⟩
      show pot (R.Pfx (t + 1)) < pot (R.Pfx t)
      rw [hP]
      exact pot_expand _ hs hnt

/-- **The hypothesis `SoundAt` of `CloseST.InfoFloorRun.certified_valid`, derived.**  On
the coverage event at checkpoint `t`, for a graph whose terminals are reachable from the
root actions (`hroot`) and are leaves (`hleaf`), with sound frontier envelopes (`hΦ`):
* the prefix cover is `NewGrow.Prefix.inside_or_outside`;
* the leader lies in `S^*(a_t)` by `NewGrow.Prefix.Ta_subset_Sstar`;
* `U_B` and `U_F` are sound by weak duality (`GrowRun.conic_sound`);
* `U_E` is sound by `CloseST.UE_sound` (or is `⊤`). -/
theorem soundAt (W : GrowWrapper R φ Φ cost ϑ cmax ε site c Bcap D g mv rm)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u)
    (hΦ : ∀ v, v ∉ G.term → ∀ z ∈ G.Zof v, φ z ∈ Φ v) (hS : ∀ a, (Sx G a).Nonempty)
    {θ : n → ℝ} {t : ℕ} (hcov : (R.toRun φ).Cover θ t) :
    (R.toRun φ).SoundAt (tφ G φ) θ (Sx G) hS (fun v => {z : TermT G | z.1 ∈ G.Zof v}) t where
  cover := by
    intro z
    rcases (R.Pfx t).inside_or_outside hroot (R.act t) z.2 with h | ⟨v, hv, hzv⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
    · by_cases hvt : v ∈ G.term
      · have hzv' : z.1 ∈ G.term ∧ G.Reach v z.1 := by simpa [Implicit.Zof] using hzv
        have hvz : v = z.1 := by
          rcases Relation.ReflTransGen.cases_head hzv'.2 with h | ⟨u, hu, -⟩
          · exact h
          · exact absurd hu (hleaf v hvt u)
        subst hvz
        exact Or.inr (Or.inl ((R.mem_toRun_OT φ).mpr hv))
      · exact Or.inr (Or.inr ⟨v, (R.mem_toRun_OF φ).mpr ⟨hv, hvt⟩, hzv⟩)
  leader_in := mem_filter.mpr ⟨mem_univ _, (R.Pfx t).Ta_subset_Sstar _ (W.leader t).1⟩
  UB_sound := fun z hz => by
    obtain ⟨hp0, hp1⟩ := W.dual t z.1 ((R.mem_toRun_OT φ).mp hz)
    exact R.conic_sound φ hcov hp0 hp1 hS (φ z.1)
  UE_sound := fun z hz => by
    rcases W.UE_spec t z ((R.mem_toRun_OT φ).mp hz) with h |
      ⟨hc, hleg, hφ, hrm, hsurj, hnot, P, Uw, Uabs, Uβ, w, hPz, hUw, hUabs, hUβ, hw, hu⟩
    · show _ ≤ R.UE t z
      rw [h]
      exact le_top
    · show _ ≤ R.UE t z
      rw [hu]
      have hh : ∀ v : n → ℝ, v ⬝ᵥ θ ≤ v ⬝ᵥ R.m t + R.β t * Real.sqrt (qinv (R.Vm t) v) := by
        intro v
        have h1 : v ⬝ᵥ (θ - R.m t) ≤ R.β t * Real.sqrt (qinv (R.Vm t) v) := hcov v
        rw [dotProduct_sub] at h1
        linarith
      have hV : ∀ Y, rm (R.act t) ∈ Y → Legal site c Bcap D Y →
          (∑ m ∈ Y, g m) ⬝ᵥ θ + 0 ≤
            (Sx G (R.act t)).sup' (hS _) (fun y => tφ G φ y ⬝ᵥ θ) := by
        intro Y haY hY
        obtain ⟨y, rfl⟩ := hsurj Y hY
        rw [← hφ y, add_zero]
        exact le_sup' (fun y : TermT G => tφ G φ y ⬝ᵥ θ)
          (mem_filter.mpr ⟨mem_univ _, hrm _ y haY⟩)
      have key := CloseST.UE_sound site c Bcap D g
        (fun v => v ⬝ᵥ R.m t + R.β t * Real.sqrt (qinv (R.Vm t) v)) (fun _ => 0)
        (rm (R.act t)) P Uw Uabs Uβ w hc θ hh (fun _ => 0) (fun _ _ _ _ _ => by simp)
        ((Sx G (R.act t)).sup' (hS _) (fun y => tφ G φ y ⬝ᵥ θ)) hV hUw hUabs hUβ hw (mv z)
        (hleg z) hPz hnot
      have e : tφ G φ z ⬝ᵥ θ - (Sx G (R.act t)).sup' (hS _) (fun y => tφ G φ y ⬝ᵥ θ) =
          (∑ m ∈ mv z, g m) ⬝ᵥ θ + 0 -
            (Sx G (R.act t)).sup' (hS _) (fun y => tφ G φ y ⬝ᵥ θ) := by
        rw [← hφ z, add_zero]
      exact (EReal.coe_le_coe_iff.mpr (le_of_eq e)).trans key
  UF_sound := fun v hv z hz => by
    obtain ⟨hvO, hnt⟩ := (R.mem_toRun_OF φ).mp hv
    obtain ⟨hp0, hp1⟩ := W.dual t v hvO
    exact (EReal.coe_le_coe_iff.mpr (R.conic_sound φ hcov hp0 hp1 hS (φ z.1))).trans
      (W.UF_dom t v hvO hnt _ (hΦ v hnt z.1 hz))

end GrowWrapper

/-- The confidence ellipsoid `‖m_t - θ^*‖_{V_t} ≤ β_t` implies the support form of the
coverage event used by `CloseST.InfoFloorRun.Cover` (`NewGrow.width_le`). -/
lemma GrowRun.cover_of_ellipsoid (R : GrowRun G n) (φ : V → n → ℝ) {lam : ℝ} {t : ℕ}
    (hV : Coercive (R.Vm t) lam) (hlam : 0 < lam) {θ : n → ℝ}
    (h : Real.sqrt ((R.m t - θ) ⬝ᵥ R.Vm t *ᵥ (R.m t - θ)) ≤ R.β t) :
    (R.toRun φ).Cover θ t := by
  intro g
  have h1 := NewGrow.width_le hV hlam h g
  have e : g ⬝ᵥ (θ - R.m t) = -(g ⬝ᵥ (R.m t - θ)) := by
    rw [dotProduct_sub, dotProduct_sub]
    ring
  show g ⬝ᵥ (θ - R.m t) ≤ R.β t * Real.sqrt (qinv (R.Vm t) g)
  rw [e]
  linarith [(abs_le.mp h1).1]

section Main

variable {R : GrowRun G n} {φ : V → n → ℝ} {Φ : V → Set (n → ℝ)} {cost : TermT G → ℝ}
  {ϑ cmax ε : ℝ} {site : M → Site} {c : M → K → ℝ} {Bcap : K → ℝ} {D : ℕ} {g : M → n → ℝ}
  {mv : TermT G → Finset M} {rm : A → M}

/-- **`thm:observable-completeness-v12` (a)(iii) on a finite implicit DAG, pathwise.**
`G^*` is a finite implicit search DAG whose terminals are leaves reachable from the root
actions, with zero-residual linear terminals `μ^*(z) = φ_zᵀθ^*`, sound frontier envelopes,
costs in `[c_min, c_max]`, `ϑ ∈ (0, 1]`, `ε > 0`, `β_t² ≤ C_β log(t + 2)`.  Every run of the
information-floor wrapper on growing prefixes of `G^*` reaches a first certified checkpoint
`t`, and if `θ^*` lies in the confidence set at `t` (support form), the returned action is
`ε`-optimal on the full implicit DAG: `r^*(a_t) ≤ ε`.  No soundness hypothesis remains:
`CloseST.InfoFloorRun.terminates_valid` with `GrowWrapper.toWrapper` (finitely many
expansions) and `GrowWrapper.soundAt` (the hypothesis `SoundAt`). -/
theorem grow_wrapper_terminates_valid [Nonempty n]
    (W : GrowWrapper R φ Φ cost ϑ cmax ε site c Bcap D g mv rm)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u)
    (hΦ : ∀ v, v ∉ G.term → ∀ z ∈ G.Zof v, φ z ∈ Φ v)
    (hZ : G.Zall.Nonempty) (hS : ∀ a, (G.Sstar a).Nonempty)
    {lam : ℝ} (hV0 : Coercive (R.Vm 0) lam) (hlam : 0 < lam) {cmin Cβ : ℝ} (hcmin : 0 < cmin)
    (hcost : ∀ x, cmin ≤ cost x) (hcmax : ∀ x, cost x ≤ cmax) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hε : 0 < ε) (hCβ : 0 < Cβ) (hβ0 : ∀ t, 0 < R.β t)
    (hβ : ∀ t : ℕ, R.β t ^ 2 ≤ Cβ * Real.log ((t : ℝ) + 2)) (θ : n → ℝ) :
    ∃ t, R.Cert φ ε t ∧ (∀ s < t, ¬ R.Cert φ ε s) ∧ Coercive (R.Vm t) lam ∧
      ((∀ g : n → ℝ, g ⬝ᵥ (θ - R.m t) ≤ R.β t * Real.sqrt (qinv (R.Vm t) g)) →
        trueRegret G (fun z => φ z ⬝ᵥ θ) (R.act t) hZ (hS _) ≤ ε) := by
  have : Nonempty (TermT G) := by
    obtain ⟨z, hz⟩ := hZ
    exact ⟨⟨z, by simpa [Implicit.Zall] using hz⟩⟩
  obtain ⟨t, hc, hfirst, hval⟩ := InfoFloorRun.terminates_valid W.toWrapper hV0 hlam hcmin
    hcost hcmax hϑ hϑ1 hε hCβ hβ0 hβ θ (Sx G) (Sx_nonempty hS)
    (fun v => {z : TermT G | z.1 ∈ G.Zof v})
  have hc0 : ∀ x, 0 < cost x := fun x => hcmin.trans_le (hcost x)
  refine ⟨t, hc, hfirst, InfoFloorRun.coercive_of_uncertified W.toWrapper hV0 hlam hc0 hcmax
    hβ0 hε hϑ1 t hfirst, fun hcov => ?_⟩
  exact (trueRegret_le_regret φ θ (R.act t) hZ (hS _) (Sx_nonempty hS)).trans
    (hval hcov (W.soundAt hroot hleaf hΦ (Sx_nonempty hS) hcov))

/-- **`thm:observable-completeness-v12` (a)(iii) on a finite implicit DAG: termination and
`(ε, δ)`-correctness.**  For a random run of the wrapper on growing prefixes of a finite
implicit DAG (`ω` carries the measurement noise), under the assumptions of the theorem
(`grow_wrapper_terminates_valid`) and the confidence-coverage contract
`P(∃ t, θ^* ∉ Θ_t) ≤ δ`, `Θ_t = {θ : ‖m_t - θ‖_{V_t} ≤ β_t}`: with probability at least
`1 - δ` the run stops at a finite checkpoint and returns an `ε`-optimal root action of the
full implicit DAG.  The only probabilistic hypothesis is the coverage contract. -/
theorem grow_wrapper_delta_correct [Nonempty n] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → GrowRun G n)
    (W : ∀ ω, GrowWrapper (R ω) φ Φ cost ϑ cmax ε site c Bcap D g mv rm)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u)
    (hΦ : ∀ v, v ∉ G.term → ∀ z ∈ G.Zof v, φ z ∈ Φ v)
    (hZ : G.Zall.Nonempty) (hS : ∀ a, (G.Sstar a).Nonempty)
    {lam : ℝ} (hV0 : ∀ ω, Coercive ((R ω).Vm 0) lam) (hlam : 0 < lam) {cmin Cβ : ℝ}
    (hcmin : 0 < cmin) (hcost : ∀ x, cmin ≤ cost x) (hcmax : ∀ x, cost x ≤ cmax)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hε : 0 < ε) (hCβ : 0 < Cβ) (hβ0 : ∀ ω t, 0 < (R ω).β t)
    (hβ : ∀ ω (t : ℕ), (R ω).β t ^ 2 ≤ Cβ * Real.log ((t : ℝ) + 2)) (θ : n → ℝ) {δ : ℝ}
    (hcov : P {ω | ∃ t, (R ω).β t <
        Real.sqrt (((R ω).m t - θ) ⬝ᵥ (R ω).Vm t *ᵥ ((R ω).m t - θ))} ≤ ENNReal.ofReal δ) :
    P {ω | ¬ ∃ t, (R ω).Cert φ ε t ∧ (∀ s < t, ¬ (R ω).Cert φ ε s) ∧
        trueRegret G (fun z => φ z ⬝ᵥ θ) ((R ω).act t) hZ (hS _) ≤ ε} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans hcov
  intro ω hω
  by_contra hall
  obtain ⟨t, hc, hfirst, hVt, hval⟩ := grow_wrapper_terminates_valid (W ω) hroot hleaf hΦ hZ hS
    (hV0 ω) hlam hcmin hcost hcmax hϑ hϑ1 hε hCβ (hβ0 ω) (hβ ω) θ
  exact hω ⟨t, hc, hfirst,
    hval ((R ω).cover_of_ellipsoid φ hVt hlam (not_lt.mp fun h => hall ⟨t, h⟩))⟩

end Main

/-! ## `thm:observable-completeness-v12` (b): the reserve rule as one procedure -/

/-- A run of the finite-precision reserve procedure of `thm:observable-completeness-v12`
(b) on growing prefixes of a finite implicit DAG.  At checkpoint `t`: prefix, stored
precision matrix, estimate, radius, the approximate leader `y t`, the validated upper
enclosure `Uhi t z` of the capped singleton bound, the validated lower rate `Jlo t x`, the
active challenger, the accepted terminal `xsel t` (when one is accepted) and the stopping
flag (certified checkpoint). -/
structure ReserveRun (G : Implicit V A) (n : Type*) where
  /-- prefix-DAG -/
  Pfx : ℕ → Prefix G
  /-- stored precision matrix -/
  Vm : ℕ → Matrix n n ℝ
  /-- estimate -/
  m : ℕ → n → ℝ
  /-- confidence radius -/
  β : ℕ → ℝ
  /-- approximate empirical leader -/
  y : ℕ → TermT G
  /-- validated upper enclosure of the capped upper bound -/
  Uhi : ℕ → TermT G → ℝ
  /-- validated lower enclosure of the information rate -/
  Jlo : ℕ → TermT G → ℝ
  /-- active challenger -/
  ch : ℕ → TermT G ⊕ V
  /-- accepted terminal -/
  xsel : ℕ → TermT G
  /-- the checkpoint is certified -/
  stop : ℕ → Prop

namespace ReserveRun

variable (R : ReserveRun G n) (φ : V → n → ℝ) (cost : TermT G → ℝ) (cmax ε : ℝ)

/-- The stored-update information rate `J_t(x)`. -/
noncomputable def J (t : ℕ) (x : TermT G) : ℝ :=
  (1 / cost x) * Real.log (1 + qinv (R.Vm t) (φ x.1))

/-- The rational reserve floor `T_t`. -/
noncomputable def Tt (t : ℕ) : ℝ := reserveT cmax ε (R.β t)

/-- **The reserve-rule procedure of `thm:observable-completeness-v12` (b).**  At every
uncertified checkpoint:
* `enclosure`: the validated lower rates satisfy `J_t(x) - T_t/8 ≤ Jlo_t(x) ≤ J_t(x)` on
  the materialised terminals;
* `leader`: the approximate leader `y_t`, selected from width-`ε/8` mean intervals, has
  `m_z - m_y ≤ ε/8` for every materialised terminal `z`;
* `challenger`: the active challenger is a frontier node, or a materialised terminal whose
  validated capped bound exceeds `ε` and has excess at most `ε/8` over the singleton bound;
* `step`: a terminal is accepted iff its validated lower rate is at least `T_t/2`; if one
  is accepted it is measured (`V_{t+1} = V_t + φφᵀ`, prefix unchanged); otherwise the active
  frontier challenger is expanded (`V_t` unchanged). -/
structure Rule : Prop where
  enclosure : ∀ t, ¬ R.stop t → ∀ x : TermT G, x.1 ∈ (R.Pfx t).T →
    R.J φ cost t x - R.Tt cmax ε t / 8 ≤ R.Jlo t x ∧ R.Jlo t x ≤ R.J φ cost t x
  leader : ∀ t, ¬ R.stop t → (R.y t).1 ∈ (R.Pfx t).T ∧
    ∀ z : TermT G, z.1 ∈ (R.Pfx t).T → φ z.1 ⬝ᵥ R.m t - φ (R.y t).1 ⬝ᵥ R.m t ≤ ε / 8
  challenger : ∀ t, ¬ R.stop t →
    Sum.elim (fun z : TermT G => z.1 ∈ (R.Pfx t).T ∧ ε < R.Uhi t z ∧
        R.Uhi t z ≤ (φ z.1 - φ (R.y t).1) ⬝ᵥ R.m t +
          R.β t * Real.sqrt (qinv (R.Vm t) (φ z.1 - φ (R.y t).1)) + ε / 8)
      (fun v => (R.Pfx t).sink v ∧ v ∉ G.term) (R.ch t)
  step : ∀ t, ¬ R.stop t →
    ((R.xsel t).1 ∈ (R.Pfx t).T ∧ R.Tt cmax ε t / 2 ≤ R.Jlo t (R.xsel t) ∧
      R.Vm (t + 1) = R.Vm t + vecMulVec (φ (R.xsel t).1) (φ (R.xsel t).1) ∧
      R.Pfx (t + 1) = R.Pfx t) ∨
    ((∀ x : TermT G, x.1 ∈ (R.Pfx t).T → R.Jlo t x < R.Tt cmax ε t / 2) ∧
      ∀ v (hv : (R.Pfx t).sink v) (hnt : v ∉ G.term), R.ch t = Sum.inr v →
        R.Vm (t + 1) = R.Vm t ∧ R.Pfx (t + 1) = (R.Pfx t).expand v hv hnt)

variable {R φ cost cmax ε}

/-- Active-terminal feasibility (`NewST.v12_reserve` inside the procedure): if the active
challenger is a materialised terminal, some materialised terminal has `J_t > T_t` and
validated lower rate `> (7/8) T_t > T_t/2`. -/
theorem Rule.feasible (W : R.Rule φ cost cmax ε) {lam : ℝ} {t : ℕ}
    (hV : Coercive (R.Vm t) lam) (hlam : 0 < lam) (hc0 : ∀ x, 0 < cost x)
    (hcmax : ∀ x, cost x ≤ cmax) (hε : 0 < ε) (hns : ¬ R.stop t) {z : TermT G}
    (hch : R.ch t = Sum.inl z) :
    ∃ x : TermT G, x.1 ∈ (R.Pfx t).T ∧ R.Tt cmax ε t < R.J φ cost t x ∧
      7 / 8 * R.Tt cmax ε t < R.Jlo t x ∧ R.Tt cmax ε t / 2 < R.Jlo t x := by
  have hc := W.challenger t hns
  rw [hch] at hc
  obtain ⟨hzT, hact, hcap⟩ : z.1 ∈ (R.Pfx t).T ∧ ε < R.Uhi t z ∧
      R.Uhi t z ≤ (φ z.1 - φ (R.y t).1) ⬝ᵥ R.m t +
        R.β t * Real.sqrt (qinv (R.Vm t) (φ z.1 - φ (R.y t).1)) + ε / 8 := hc
  obtain ⟨hy, hlead⟩ := W.leader t hns
  have hmem : ∀ x : TermT G, x ∈ (univ.filter fun x : TermT G => x.1 ∈ (R.Pfx t).T) ↔
      x.1 ∈ (R.Pfx t).T := fun x => by simp
  obtain ⟨x, hxT, h1, h2, h3⟩ := v12_reserve hV hlam
    (univ.filter fun x : TermT G => x.1 ∈ (R.Pfx t).T) (tφ G φ) (R.m t) cost
    (fun x _ => hc0 x) (fun x _ => hcmax x) hε (y := R.y t) (z := z) ((hmem _).mpr hy)
    ((hmem _).mpr hzT) (hlead z hzT) hcap hact (R.Jlo t)
    (fun x hx => (W.enclosure t hns x ((hmem _).mp hx)).1)
  exact ⟨x, (hmem _).mp hxT, h1, h2, h3⟩

/-- One step of the reserve procedure: an accepted measurement, or (no terminal accepted)
the expansion of the active challenger, which is then necessarily a frontier node. -/
lemma Rule.step_cases (W : R.Rule φ cost cmax ε) {lam : ℝ} {t : ℕ}
    (hV : Coercive (R.Vm t) lam) (hlam : 0 < lam) (hc0 : ∀ x, 0 < cost x)
    (hcmax : ∀ x, cost x ≤ cmax) (hε : 0 < ε) (hns : ¬ R.stop t) :
    ((R.xsel t).1 ∈ (R.Pfx t).T ∧ R.Tt cmax ε t / 2 ≤ R.Jlo t (R.xsel t) ∧
      R.Vm (t + 1) = R.Vm t + vecMulVec (φ (R.xsel t).1) (φ (R.xsel t).1) ∧
      R.Pfx (t + 1) = R.Pfx t) ∨
    ((∀ x : TermT G, x.1 ∈ (R.Pfx t).T → R.Jlo t x < R.Tt cmax ε t / 2) ∧
      ∃ v, ∃ (hv : (R.Pfx t).sink v) (hnt : v ∉ G.term), R.ch t = Sum.inr v ∧
        R.Vm (t + 1) = R.Vm t ∧ R.Pfx (t + 1) = (R.Pfx t).expand v hv hnt) := by
  rcases W.step t hns with h | ⟨hall, hexp⟩
  · exact Or.inl h
  · refine Or.inr ⟨hall, ?_⟩
    rcases hch : R.ch t with z | v
    · exfalso
      obtain ⟨x, hxT, -, -, h3⟩ := W.feasible hV hlam hc0 hcmax hε hns hch
      exact absurd h3 (not_lt.mpr (hall x hxT).le)
    · have hc := W.challenger t hns
      rw [hch] at hc
      obtain ⟨hv, hnt⟩ : (R.Pfx t).sink v ∧ v ∉ G.term := hc
      obtain ⟨h1, h2⟩ := hexp v hv hnt hch
      exact ⟨v, hv, hnt, rfl, h1, h2⟩

/-- The stored precision matrix stays coercive along the uncertified part of a run. -/
lemma Rule.coercive (W : R.Rule φ cost cmax ε) {lam : ℝ} (hV0 : Coercive (R.Vm 0) lam)
    (hlam : 0 < lam) (hc0 : ∀ x, 0 < cost x) (hcmax : ∀ x, cost x ≤ cmax) (hε : 0 < ε) :
    ∀ t, (∀ s < t, ¬ R.stop s) → Coercive (R.Vm t) lam := by
  intro t
  induction t with
  | zero => exact fun _ => hV0
  | succ t ih =>
    intro hns
    have hVt := ih fun s hs => hns s (Nat.lt_succ_of_lt hs)
    rcases W.step_cases hVt hlam hc0 hcmax hε (hns t (Nat.lt_succ_self t)) with
      ⟨_, _, hVs, _⟩ | ⟨_, v, hv, hnt, _, hVs, _⟩
    · rw [hVs]
      exact hVt.rank_one _
    · rw [hVs]
      exact hVt

end ReserveRun

/-- **`thm:observable-completeness-v12` (b) as one procedure.**  For the reserve-rule
procedure (`ReserveRun.Rule`) on growing prefixes of a finite implicit DAG, with costs in
`[c_min, c_max]`, `c_min > 0`, `ε > 0` and `β_t² ≤ C_β log(t + 2)`:
1. *finite termination*: the run reaches a first certified checkpoint;
2. *guaranteed active-terminal feasibility*: at every uncertified checkpoint whose active
   challenger is a materialised terminal, some materialised terminal has `J_t(x) > T_t` and
   validated lower rate `Jlo_t(x) > (7/8) T_t > T_t/2`, so the acceptance test is passed
   strictly (no boundary-equality tie);
3. *each step is well defined*: either an accepted terminal is measured, with exact
   determinant gain `log det V_{t+1} - log det V_t ≥ c_min T_t / 2`, or no terminal is
   accepted and the active challenger is a frontier node, which is expanded.
Combines `NewST.v12_reserve` (2), `CloseST.reserve_test_implies_floor` and
`CloseST.v12_reserve_terminates` (1), `NewST.info_floor_logdet` (3); "finitely many
expansions" is derived from the finite graph (`pot_expand`). -/
theorem v12_reserve_procedure [Nonempty n] {R : ReserveRun G n} {φ : V → n → ℝ}
    {cost : TermT G → ℝ} {cmax ε : ℝ} (W : R.Rule φ cost cmax ε) {lam : ℝ}
    (hV0 : Coercive (R.Vm 0) lam) (hlam : 0 < lam) {cmin Cβ : ℝ} (hcmin : 0 < cmin)
    (hcost : ∀ x, cmin ≤ cost x) (hcmax : ∀ x, cost x ≤ cmax) (hε : 0 < ε) (hCβ : 0 < Cβ)
    (hβ : ∀ t : ℕ, R.β t ^ 2 ≤ Cβ * Real.log ((t : ℝ) + 2)) :
    (∃ t, R.stop t ∧ ∀ s < t, ¬ R.stop s) ∧
    ∀ t, (∀ s ≤ t, ¬ R.stop s) →
      (∀ z, R.ch t = Sum.inl z → ∃ x : TermT G, x.1 ∈ (R.Pfx t).T ∧
        R.Tt cmax ε t < R.J φ cost t x ∧ 7 / 8 * R.Tt cmax ε t < R.Jlo t x ∧
        R.Tt cmax ε t / 2 < R.Jlo t x) ∧
      (((R.xsel t).1 ∈ (R.Pfx t).T ∧ R.Tt cmax ε t / 2 ≤ R.Jlo t (R.xsel t) ∧
          R.Vm (t + 1) = R.Vm t + vecMulVec (φ (R.xsel t).1) (φ (R.xsel t).1) ∧
          R.Pfx (t + 1) = R.Pfx t ∧
          cmin * (R.Tt cmax ε t / 2) ≤
            Real.log (R.Vm (t + 1)).det - Real.log (R.Vm t).det) ∨
        ((∀ x : TermT G, x.1 ∈ (R.Pfx t).T → R.Jlo t x < R.Tt cmax ε t / 2) ∧
          ∃ v, ∃ (hv : (R.Pfx t).sink v) (hnt : v ∉ G.term), R.ch t = Sum.inr v ∧
            R.Vm (t + 1) = R.Vm t ∧ R.Pfx (t + 1) = (R.Pfx t).expand v hv hnt)) := by
  have hc0 : ∀ x, 0 < cost x := fun x => hcmin.trans_le (hcost x)
  have hcmax0 : 0 < cmax := (hc0 (R.xsel 0)).trans_le (hcmax _)
  have hT0 : ∀ t, 0 ≤ R.Tt cmax ε t := fun t => by
    unfold ReserveRun.Tt reserveT
    positivity
  have hterm : ∃ t, R.stop t := by
    by_contra hno
    push Not at hno
    have hVc : ∀ t, Coercive (R.Vm t) lam := fun t =>
      W.coercive hV0 hlam hc0 hcmax hε t fun s _ => hno s
    have hstep := fun t => W.step_cases (hVc t) hlam hc0 hcmax hε (hno t)
    have hfin : ∃ T0, ∀ t, T0 ≤ t →
        ((R.xsel t).1 ∈ (R.Pfx t).T ∧ R.Tt cmax ε t / 2 ≤ R.Jlo t (R.xsel t)) := by
      refine eventually_meas (fun t => pot (R.Pfx t))
        (fun t => (R.xsel t).1 ∈ (R.Pfx t).T ∧ R.Tt cmax ε t / 2 ≤ R.Jlo t (R.xsel t))
        (fun t => ?_) (fun t hnm => ?_)
      · rcases hstep t with ⟨_, _, _, hP⟩ | ⟨_, v, hv, hnt, _, _, hP⟩
        · exact le_of_eq (congrArg pot hP)
        · show pot (R.Pfx (t + 1)) ≤ pot (R.Pfx t)
          rw [hP]
          exact (pot_expand _ hv hnt).le
      · rcases hstep t with ⟨h1, h2, _, _⟩ | ⟨_, v, hv, hnt, _, _, hP⟩
        · exact absurd ⟨h1, h2⟩ hnm
        · show pot (R.Pfx (t + 1)) < pot (R.Pfx t)
          rw [hP]
          exact pot_expand _ hv hnt
    have hL : ∀ t, φ (R.xsel t).1 ⬝ᵥ φ (R.xsel t).1 ≤
        Real.sqrt (∑ x : TermT G, φ x.1 ⬝ᵥ φ x.1) ^ 2 := by
      intro t
      have hnn : ∀ x : TermT G, 0 ≤ φ x.1 ⬝ᵥ φ x.1 := fun x =>
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => hnn x)]
      exact Finset.single_le_sum (f := fun x : TermT G => φ x.1 ⬝ᵥ φ x.1) (fun x _ => hnn x)
        (Finset.mem_univ _)
    exact v12_reserve_terminates hV0 hlam (fun t => φ (R.xsel t).1)
      (fun t => (R.xsel t).1 ∈ (R.Pfx t).T ∧ R.Tt cmax ε t / 2 ≤ R.Jlo t (R.xsel t))
      (fun t hm => by
        rcases hstep t with ⟨_, _, hVs, _⟩ | ⟨hall, _⟩
        · exact hVs
        · exact absurd hm.2 (not_le.mpr (hall _ hm.1)))
      hfin
      (fun t hnm => by
        rcases hstep t with ⟨h1, h2, _, _⟩ | ⟨_, v, hv, hnt, _, hVs, _⟩
        · exact absurd ⟨h1, h2⟩ hnm
        · exact hVs)
      hL hcmin hcmax0 hε hCβ R.β hβ (fun t => cost (R.xsel t)) (fun t => hcost _)
      (fun t => min (R.Jlo t (R.xsel t)) (R.J φ cost t (R.xsel t))) (fun t => min_le_right _ _)
      (fun t hm => le_min hm.2 (hm.2.trans (W.enclosure t (hno t) _ hm.1).2))
  refine ⟨⟨Nat.find hterm, Nat.find_spec hterm, fun s hs => Nat.find_min hterm hs⟩,
    fun t hns => ?_⟩
  have hVt : Coercive (R.Vm t) lam :=
    W.coercive hV0 hlam hc0 hcmax hε t fun s hs => hns s hs.le
  refine ⟨fun z hch => W.feasible hVt hlam hc0 hcmax hε (hns t le_rfl) hch, ?_⟩
  rcases W.step_cases hVt hlam hc0 hcmax hε (hns t le_rfl) with ⟨h1, h2, hVs, hP⟩ | h
  · refine Or.inl ⟨h1, h2, hVs, hP, ?_⟩
    rw [hVs]
    exact (info_floor_logdet hVt hlam (φ (R.xsel t).1) (hc0 (R.xsel t)) (hcost (R.xsel t))
      (by linarith [hT0 t]) (h2.trans (W.enclosure t (hns t le_rfl) _ h1).2)).2
  · exact Or.inr h

end Grow

/-! ## A compiled non-trivial run of the wrapper -/

section Demo

/-- Three vertices: `0` (root action `0`, non-terminal), `1` (root action `1`, a terminal)
and `2` (terminal child of `0`). -/
def demoG : Implicit (Fin 3) (Fin 2) where
  edge := fun u v => u = 0 ∧ v = 2
  act := fun a => if a = 0 then 0 else 1
  term := {1, 2}

/-- Features in dimension one: `φ(2) = 1`, `φ(1) = 0`. -/
def demoφ : Fin 3 → Fin 1 → ℝ := fun v _ => if v = 2 then 1 else 0

lemma demo_act0 : demoG.act 0 = 0 := by simp [demoG]
lemma demo_act1 : demoG.act 1 = 1 := by simp [demoG]
lemma demo_nt0 : (0 : Fin 3) ∉ demoG.term := by simp [demoG]
lemma demo_t1 : (1 : Fin 3) ∈ demoG.term := by simp [demoG]
lemma demo_t2 : (2 : Fin 3) ∈ demoG.term := by simp [demoG]

/-- The initial prefix: the two root vertices, nothing expanded. -/
def demoP0 : Prefix demoG where
  Vt := {0, 1}
  X := ∅
  X_sub := fun v hv => by simp at hv
  X_nonterm := fun v hv => by simp at hv
  act_mem := fun a => by fin_cases a <;> simp [demoG]
  expose := fun v hv => by simp at hv

lemma demoP0_sink {v : Fin 3} : demoP0.sink v ↔ v = 0 ∨ v = 1 := by
  simp [Prefix.sink, demoP0]

/-- The prefix after expanding vertex `0`. -/
def demoP1 : Prefix demoG := demoP0.expand 0 (demoP0_sink.mpr (Or.inl rfl)) demo_nt0

lemma demoP1_sink {v : Fin 3} : demoP1.sink v ↔ v = 1 ∨ v = 2 := by
  fin_cases v <;> simp [Prefix.sink, demoP1, Prefix.expand, demoP0, demoG]

lemma demoP0_reach {a : Fin 2} {v : Fin 3} : demoP0.reach a v ↔ v = demoG.act a := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hbc _ => exact absurd hbc.1 (by simp [demoP0])
  · rintro rfl
    exact Relation.ReflTransGen.refl

lemma demoP1_Et {u v : Fin 3} : demoP1.Et u v ↔ u = 0 ∧ v = 2 := by
  simp [Prefix.Et, demoP1, Prefix.expand, demoP0, demoG]

lemma demoP1_reach0 {v : Fin 3} : demoP1.reach 0 v ↔ v = 0 ∨ v = 2 := by
  unfold Prefix.reach
  rw [demo_act0]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc _ => exact Or.inr (demoP1_Et.mp hbc).2
  · rintro (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (demoP1_Et.mpr ⟨rfl, rfl⟩)

lemma demo_mem_T0 {v : Fin 3} : v ∈ demoP0.T ↔ v = 1 := by
  simp only [Prefix.T, mem_filter, mem_univ, true_and, demoP0_sink]
  fin_cases v <;> simp [demoG]

lemma demo_mem_Ta0 {v : Fin 3} : v ∈ demoP0.Ta 1 ↔ v = 1 := by
  simp only [Prefix.Ta, mem_filter, mem_univ, true_and, demoP0_sink, demoP0_reach, demo_act1]
  fin_cases v <;> simp [demoG]

lemma demo_mem_O0 {v : Fin 3} : v ∈ demoP0.O 1 ↔ v = 0 := by
  simp only [Prefix.O, mem_filter, mem_univ, true_and, demoP0_sink, demoP0_reach, demo_act1]
  fin_cases v <;> simp

lemma demo_mem_T1 {v : Fin 3} : v ∈ demoP1.T ↔ v = 1 ∨ v = 2 := by
  simp only [Prefix.T, mem_filter, mem_univ, true_and, demoP1_sink]
  fin_cases v <;> simp [demoG]

lemma demo_mem_Ta1 {v : Fin 3} : v ∈ demoP1.Ta 0 ↔ v = 2 := by
  simp only [Prefix.Ta, mem_filter, mem_univ, true_and, demoP1_sink, demoP1_reach0]
  fin_cases v <;> simp [demoG]

lemma demo_mem_O1 {v : Fin 3} : v ∈ demoP1.O 0 ↔ v = 1 := by
  simp only [Prefix.O, mem_filter, mem_univ, true_and, demoP1_sink, demoP1_reach0]
  fin_cases v <;> simp

lemma demo_Ta0_eq : demoP0.Ta 1 = {1} := by
  ext v
  rw [demo_mem_Ta0, mem_singleton]

lemma demo_Ta1_eq : demoP1.Ta 0 = {2} := by
  ext v
  rw [demo_mem_Ta1, mem_singleton]

/-- The terminal `1`. -/
def demoR1 : TermT demoG := ⟨1, demo_t1⟩

/-- The terminal `2`. -/
def demoT0 : TermT demoG := ⟨2, demo_t2⟩

/-- **A non-trivial run.**  `λ = 1`, `β_t = 1`, `ε = 1/2`, unit costs, `ϑ = 1`.
* `t = 0`: prefix `{0, 1}`, `T_0 = {1}`, leader `1`, candidate action `1`; the outside sink
  is the frontier node `0` with point envelope `{φ(2)}` and bound `1 > ε`.  No materialised
  terminal carries information (`J_0 = 0 < τ_0`), so the wrapper expands `0`.
* `t = 1`: prefix `{0, 1, 2}`, leader `2`, candidate action `0`; the outside terminal `1`
  has bound `1 > ε`; the proposal `2` passes the floor test (`J_1(2) = log 2 ≥ τ_1`) and is
  measured: `V_2 = 1 + φ(2)φ(2)ᵀ`.
* `t ≥ 2`: estimate `1/2`; the bound of the outside terminal `1` is
  `-1/2 + ‖φ(1) - φ(2)‖_{V_2⁻¹} ≤ 1/2`: certified, the run is frozen. -/
noncomputable def demoRun : GrowRun demoG (Fin 1) where
  Pfx := fun t => match t with
    | 0 => demoP0
    | _ + 1 => demoP1
  Vm := fun t => match t with
    | 0 => 1
    | 1 => 1
    | _ + 2 => 1 + vecMulVec (demoφ 2) (demoφ 2)
  m := fun t => match t with
    | 0 => 0
    | 1 => 0
    | _ + 2 => fun _ => 1 / 2
  β := fun _ => 1
  act := fun t => match t with
    | 0 => 1
    | _ + 1 => 0
  y := fun t => match t with
    | 0 => demoR1
    | _ + 1 => demoT0
  p := fun t _ y => match t with
    | 0 => if y = 1 then 1 else 0
    | _ + 1 => if y = 2 then 1 else 0
  UE := fun _ _ => ⊤
  UF := fun _ _ => ((1 : ℝ) : EReal)
  ch := fun t => match t with
    | 0 => Sum.inr 0
    | _ + 1 => Sum.inl demoR1
  xprop := fun t => match t with
    | 0 => demoR1
    | _ + 1 => demoT0
  xmax := fun t => match t with
    | 0 => demoR1
    | _ + 1 => demoT0

lemma qinv_one_fin1' (w : Fin 1 → ℝ) :
    qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) w = w 0 * w 0 := by
  simp [qinv, dotProduct]

lemma demo_q0 (v : Fin 3) : demoRun.q demoφ 0 v = demoφ 1 := by
  show ∑ y ∈ demoP0.Ta 1, (if y = 1 then (1 : ℝ) else 0) • demoφ y = demoφ 1
  rw [demo_Ta0_eq, sum_singleton]
  simp

lemma demo_q1 (t : ℕ) (v : Fin 3) : demoRun.q demoφ (t + 1) v = demoφ 2 := by
  show ∑ y ∈ demoP1.Ta 0, (if y = 2 then (1 : ℝ) else 0) • demoφ y = demoφ 2
  rw [demo_Ta1_eq, sum_singleton]
  simp

lemma demo_val12 : (demoφ 1 - demoφ 2) ⬝ᵥ (0 : Fin 1 → ℝ) +
    1 * Real.sqrt (qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (demoφ 1 - demoφ 2)) = 1 := by
  rw [qinv_one_fin1']
  simp [demoφ]

lemma demo_val21 : (demoφ 2 - demoφ 1) ⬝ᵥ (0 : Fin 1 → ℝ) +
    1 * Real.sqrt (qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (demoφ 2 - demoφ 1)) = 1 := by
  rw [qinv_one_fin1']
  simp [demoφ]

lemma demo_coercive1 : Coercive (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  have h := coercive_smul_one (n := Fin 1) (lam := 1)
  rwa [one_smul] at h

/-- Checkpoint `0` is not certified. -/
lemma demo_not_cert0 : ¬ demoRun.Cert demoφ (1 / 2) 0 := by
  intro h
  have h1 := h.2 0 ((demoRun.mem_toRun_OF demoφ).mpr ⟨demo_mem_O0.mpr rfl, demo_nt0⟩)
  have h2 : ((1 : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal) := h1
  rw [EReal.coe_le_coe_iff] at h2
  norm_num at h2

lemma demo_Utilde1 : (((1 / 2 : ℝ) : ℝ) : EReal) <
    (demoRun.toRun demoφ).Utilde (tφ demoG demoφ) 1 demoR1 := by
  unfold InfoFloorRun.Utilde
  refine lt_min (EReal.coe_lt_coe_iff.mpr (lt_min ?_ ?_)) (EReal.coe_lt_top _)
  · have e : (demoRun.toRun demoφ).UB 1 demoR1 = 1 := by
      show demoRun.conic demoφ (0 + 1) 1 (demoφ 1) = 1
      unfold GrowRun.conic
      rw [demo_q1]
      exact demo_val12
    rw [e]
    norm_num
  · have e : (demoRun.toRun demoφ).sing (tφ demoG demoφ) 1 demoR1 = 1 := demo_val12
    rw [e]
    norm_num

/-- Checkpoint `1` is not certified. -/
lemma demo_not_cert1 : ¬ demoRun.Cert demoφ (1 / 2) 1 := by
  intro h
  have h1 := h.1 demoR1 ((demoRun.mem_toRun_OT demoφ).mpr (demo_mem_O1.mpr rfl))
  exact absurd demo_Utilde1 (not_lt.mpr h1)

/-- Every checkpoint `t ≥ 2` is certified. -/
lemma demo_cert2 (t : ℕ) : demoRun.Cert demoφ (1 / 2) (t + 2) := by
  refine ⟨fun z hz => ?_, fun v hv => ?_⟩
  · have hz1 : z.1 = 1 := demo_mem_O1.mp ((demoRun.mem_toRun_OT demoφ).mp hz)
    have hV2 : Coercive (1 + vecMulVec (demoφ 2) (demoφ 2) : Matrix (Fin 1) (Fin 1) ℝ) 1 :=
      demo_coercive1.rank_one _
    have hq : Real.sqrt (qinv (1 + vecMulVec (demoφ 2) (demoφ 2) : Matrix (Fin 1) (Fin 1) ℝ)
        (demoφ 1 - demoφ 2)) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_ |>.trans le_rfl
      refine (hV2.qinv_le one_pos _).trans ?_
      simp [demoφ, dotProduct]
    have hUB : (demoRun.toRun demoφ).UB (t + 2) z ≤ 1 / 2 := by
      show demoRun.conic demoφ (t + 1 + 1) z.1 (demoφ z.1) ≤ 1 / 2
      unfold GrowRun.conic
      rw [demo_q1, hz1]
      show (demoφ 1 - demoφ 2) ⬝ᵥ (fun _ : Fin 1 => (1 / 2 : ℝ)) + 1 * Real.sqrt (qinv
        (1 + vecMulVec (demoφ 2) (demoφ 2) : Matrix (Fin 1) (Fin 1) ℝ) (demoφ 1 - demoφ 2)) ≤
        1 / 2
      have e : (demoφ 1 - demoφ 2) ⬝ᵥ (fun _ : Fin 1 => (1 / 2 : ℝ)) = -(1 / 2) := by
        simp [demoφ, dotProduct]
      rw [e]
      linarith
    exact (min_le_left _ _).trans (EReal.coe_le_coe_iff.mpr ((min_le_left _ _).trans hUB))
  · obtain ⟨hvO, hnt⟩ := (demoRun.mem_toRun_OF demoφ).mp hv
    have hv1 : v = 1 := demo_mem_O1.mp hvO
    exact absurd (hv1 ▸ demo_t1) hnt

lemma demo_J_R1_0 : (demoRun.toRun demoφ).J (tφ demoG demoφ) (fun _ => 1) 0 demoR1 = 0 := by
  show (1 / (1 : ℝ)) * Real.log (1 + qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (demoφ 1)) = 0
  rw [qinv_one_fin1']
  simp [demoφ]

lemma demo_J_R1_1 : (demoRun.toRun demoφ).J (tφ demoG demoφ) (fun _ => 1) 1 demoR1 = 0 := by
  show (1 / (1 : ℝ)) * Real.log (1 + qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (demoφ 1)) = 0
  rw [qinv_one_fin1']
  simp [demoφ]

lemma demo_J_T0_1 :
    (demoRun.toRun demoφ).J (tφ demoG demoφ) (fun _ => 1) 1 demoT0 = Real.log 2 := by
  show (1 / (1 : ℝ)) * Real.log (1 + qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (demoφ 2)) = _
  rw [qinv_one_fin1']
  simp [demoφ]
  norm_num

lemma demo_tau (t : ℕ) : (demoRun.toRun demoφ).tau 1 1 (1 / 2) t = Real.log (17 / 16) := by
  show (1 : ℝ) / 1 * Real.log (1 + (1 / 2) ^ 2 / (4 * (1 : ℝ) ^ 2)) = _
  norm_num

lemma demo_tau_pos : 0 < Real.log (17 / 16 : ℝ) := Real.log_pos (by norm_num)

/-- **The run `demoRun` is a run of the wrapper** (`GrowWrapper`), with the optional
symbolic bound unused (`U_E = ⊤`; the exchange data are dummies). -/
theorem demo_wrapper : GrowWrapper demoRun demoφ (fun _ => {demoφ 2}) (fun _ => 1) 1 1 (1 / 2)
    (id : Unit → Unit) (fun _ _ => (0 : ℝ)) (fun _ : Unit => (0 : ℝ)) 0 (fun _ => 0)
    (fun _ => ∅) (fun _ => ()) where
  leader := by
    intro t
    match t with
    | 0 =>
      refine ⟨demo_mem_Ta0.mpr rfl, fun z _ => ?_⟩
      show demoφ z.1 ⬝ᵥ (0 : Fin 1 → ℝ) ≤ demoφ 1 ⬝ᵥ (0 : Fin 1 → ℝ)
      simp
    | 1 =>
      refine ⟨demo_mem_Ta1.mpr rfl, fun z _ => ?_⟩
      show demoφ z.1 ⬝ᵥ (0 : Fin 1 → ℝ) ≤ demoφ 2 ⬝ᵥ (0 : Fin 1 → ℝ)
      simp
    | t + 2 =>
      refine ⟨demo_mem_Ta1.mpr rfl, fun z _ => ?_⟩
      show demoφ z.1 ⬝ᵥ (fun _ : Fin 1 => (1 / 2 : ℝ)) ≤
        demoφ 2 ⬝ᵥ (fun _ : Fin 1 => (1 / 2 : ℝ))
      simp only [demoφ, dotProduct, Finset.univ_unique, Finset.sum_singleton]
      split_ifs <;> norm_num
  dual := by
    intro t
    match t with
    | 0 =>
      intro v _
      refine ⟨fun y => ?_, ?_⟩
      · show (0 : ℝ) ≤ if y = 1 then 1 else 0
        split_ifs <;> norm_num
      · show ∑ y ∈ demoP0.Ta 1, (if y = 1 then (1 : ℝ) else 0) = 1
        rw [demo_Ta0_eq]
        simp
    | t + 1 =>
      intro v _
      refine ⟨fun y => ?_, ?_⟩
      · show (0 : ℝ) ≤ if y = 2 then 1 else 0
        split_ifs <;> norm_num
      · show ∑ y ∈ demoP1.Ta 0, (if y = 2 then (1 : ℝ) else 0) = 1
        rw [demo_Ta1_eq]
        simp
  UF_dom := by
    intro t
    match t with
    | 0 =>
      intro v hv _ x hx
      have hv0 : v = 0 := demo_mem_O0.mp hv
      have hx2 : x = demoφ 2 := hx
      subst hv0 hx2
      refine EReal.coe_le_coe_iff.mpr (le_of_eq ?_)
      unfold GrowRun.conic
      rw [demo_q0]
      exact demo_val21
    | t + 1 =>
      intro v hv hnt
      have hv1 : v = 1 := demo_mem_O1.mp hv
      exact absurd (hv1 ▸ demo_t1) hnt
  UE_spec := fun _ _ _ => Or.inl rfl
  challenger := by
    intro t h
    match t with
    | 0 =>
      show (0 : Fin 3) ∈ (demoRun.toRun demoφ).OF 0 ∧
        (((1 / 2 : ℝ) : ℝ) : EReal) < ((1 : ℝ) : EReal)
      exact ⟨(demoRun.mem_toRun_OF demoφ).mpr ⟨demo_mem_O0.mpr rfl, demo_nt0⟩,
        EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
    | 1 =>
      show demoR1 ∈ (demoRun.toRun demoφ).OT 1 ∧ (((1 / 2 : ℝ) : ℝ) : EReal) <
        (demoRun.toRun demoφ).Utilde (tφ demoG demoφ) 1 demoR1
      exact ⟨(demoRun.mem_toRun_OT demoφ).mpr (demo_mem_O1.mpr rfl), demo_Utilde1⟩
    | t + 2 => exact absurd (demo_cert2 t) h
  prop_mem := by
    intro t h
    match t with
    | 0 => exact (demoRun.mem_toRun_T demoφ).mpr (demo_mem_T0.mpr rfl)
    | 1 => exact (demoRun.mem_toRun_T demoφ).mpr (demo_mem_T1.mpr (Or.inr rfl))
    | t + 2 => exact absurd (demo_cert2 t) h
  xmax_spec := by
    intro t h
    match t with
    | 0 =>
      refine ⟨(demoRun.mem_toRun_T demoφ).mpr (demo_mem_T0.mpr rfl), fun x hx => ?_⟩
      have hx1 : x = demoR1 := Subtype.ext (demo_mem_T0.mp ((demoRun.mem_toRun_T demoφ).mp hx))
      rw [hx1]
      exact le_rfl
    | 1 =>
      refine ⟨(demoRun.mem_toRun_T demoφ).mpr (demo_mem_T1.mpr (Or.inr rfl)), fun x hx => ?_⟩
      show _ ≤ (demoRun.toRun demoφ).J (tφ demoG demoφ) (fun _ => 1) 1 demoT0
      rcases demo_mem_T1.mp ((demoRun.mem_toRun_T demoφ).mp hx) with h1 | h2
      · have hx1 : x = demoR1 := Subtype.ext h1
        rw [hx1, demo_J_R1_1, demo_J_T0_1]
        exact Real.log_nonneg (by norm_num)
      · have hx2 : x = demoT0 := Subtype.ext h2
        rw [hx2]
    | t + 2 => exact absurd (demo_cert2 t) h
  step := by
    intro t h
    match t with
    | 0 =>
      refine Or.inr (Or.inr ⟨?_, ?_, fun v hv hnt hch => ?_⟩)
      · show (demoRun.toRun demoφ).J (tφ demoG demoφ) (fun _ => 1) 0 demoR1 < _
        rw [demo_J_R1_0, demo_tau]
        exact demo_tau_pos
      · show (demoRun.toRun demoφ).J (tφ demoG demoφ) (fun _ => 1) 0 demoR1 < _
        rw [demo_J_R1_0, demo_tau]
        exact demo_tau_pos
      · have hv0 : (0 : Fin 3) = v := Sum.inr.inj hch
        subst hv0
        exact ⟨rfl, rfl⟩
    | 1 =>
      refine Or.inl ⟨?_, rfl, rfl⟩
      show _ ≤ (demoRun.toRun demoφ).J (tφ demoG demoφ) (fun _ => 1) 1 demoT0
      rw [demo_J_T0_1, demo_tau]
      exact Real.log_le_log (by norm_num) (by norm_num)
    | t + 2 => exact absurd (demo_cert2 t) h

lemma demo_reach0 {z : Fin 3} (h : demoG.Reach 0 z) : z = 0 ∨ z = 2 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc _ => exact Or.inr hbc.2

lemma demo_hroot : ∀ z ∈ demoG.term, ∃ a, demoG.Reach (demoG.act a) z := by
  intro z hz
  rcases hz with rfl | rfl
  · exact ⟨1, by rw [demo_act1]; exact Relation.ReflTransGen.refl⟩
  · exact ⟨0, by rw [demo_act0]; exact Relation.ReflTransGen.single ⟨rfl, rfl⟩⟩

lemma demo_hleaf : ∀ z ∈ demoG.term, ∀ u, ¬ demoG.edge z u := by
  intro z hz u hu
  have hz0 : z = 0 := hu.1
  exact demo_nt0 (hz0 ▸ hz)

lemma demo_hΦ : ∀ v, v ∉ demoG.term → ∀ z ∈ demoG.Zof v,
    demoφ z ∈ (fun _ : Fin 3 => ({demoφ 2} : Set (Fin 1 → ℝ))) v := by
  intro v hv z hz
  have hz' : z ∈ demoG.term ∧ demoG.Reach v z := by simpa [Implicit.Zof] using hz
  have hv0 : v = 0 := by
    fin_cases v
    · rfl
    · exact absurd demo_t1 hv
    · exact absurd demo_t2 hv
  subst hv0
  rcases demo_reach0 hz'.2 with rfl | rfl
  · exact absurd hz'.1 demo_nt0
  · rfl

lemma demo_hZ : demoG.Zall.Nonempty :=
  ⟨1, by simp [Implicit.Zall, demoG]⟩

lemma demo_hS : ∀ a, (demoG.Sstar a).Nonempty := by
  intro a
  fin_cases a
  · refine ⟨2, ?_⟩
    simp only [Implicit.Sstar, Implicit.Zof, mem_filter, mem_univ, true_and]
    exact ⟨demo_t2, by
      show demoG.Reach (demoG.act 0) 2
      rw [demo_act0]
      exact Relation.ReflTransGen.single ⟨rfl, rfl⟩⟩
  · refine ⟨1, ?_⟩
    simp only [Implicit.Sstar, Implicit.Zof, mem_filter, mem_univ, true_and]
    exact ⟨demo_t1, by
      show demoG.Reach (demoG.act 1) 1
      rw [demo_act1]
      exact Relation.ReflTransGen.refl⟩

/-- **The demo run is non-trivial**: checkpoints `0` and `1` are uncertified, checkpoint `2`
is certified; step `0` is an expansion (of the frontier node `0`, `V` unchanged) and step
`1` is a measurement (of the terminal `2`, prefix unchanged). -/
theorem demo_run_nontrivial :
    ¬ demoRun.Cert demoφ (1 / 2) 0 ∧ ¬ demoRun.Cert demoφ (1 / 2) 1 ∧
    demoRun.Cert demoφ (1 / 2) 2 ∧
    (demoRun.Pfx 1 = (demoRun.Pfx 0).expand 0 (demoP0_sink.mpr (Or.inl rfl)) demo_nt0 ∧
      demoRun.Vm 1 = demoRun.Vm 0) ∧
    (demoRun.Vm 2 = demoRun.Vm 1 + vecMulVec (demoφ 2) (demoφ 2) ∧
      demoRun.Pfx 2 = demoRun.Pfx 1) :=
  ⟨demo_not_cert0, demo_not_cert1, demo_cert2 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **Joint satisfiability of the hypotheses of `grow_wrapper_terminates_valid`**: the
theorem applies to the demo run, whose first certified checkpoint is `2`; on the coverage
event at that checkpoint the returned action is `1/2`-optimal on the full graph. -/
theorem demo_valid (θ : Fin 1 → ℝ)
    (hcov : ∀ g : Fin 1 → ℝ, g ⬝ᵥ (θ - demoRun.m 2) ≤
      demoRun.β 2 * Real.sqrt (qinv (demoRun.Vm 2) g)) :
    trueRegret demoG (fun z => demoφ z ⬝ᵥ θ) (demoRun.act 2) demo_hZ (demo_hS _) ≤ 1 / 2 := by
  have hlog : ∀ t : ℕ, (1 : ℝ) ^ 2 ≤ 2 * Real.log ((t : ℝ) + 2) := by
    intro t
    have h1 : Real.log 2 ≤ Real.log ((t : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    have h2 := Real.log_two_gt_d9
    norm_num
    linarith
  obtain ⟨t, hc, hfirst, -, hval⟩ := grow_wrapper_terminates_valid demo_wrapper demo_hroot
    demo_hleaf demo_hΦ demo_hZ demo_hS (lam := 1) demo_coercive1 one_pos (cmin := 1) (Cβ := 2)
    one_pos (fun _ => le_rfl) (fun _ => le_rfl) one_pos le_rfl (by norm_num) (by norm_num)
    (fun _ => one_pos) hlog θ
  have ht : t = 2 := by
    rcases Nat.lt_trichotomy t 2 with h | h | h
    · interval_cases t
      · exact absurd hc demo_not_cert0
      · exact absurd hc demo_not_cert1
    · exact h
    · exact absurd (demo_cert2 0) (hfirst 2 h)
  subst ht
  exact hval hcov

end Demo

end JointRootCert.FinalST
