/-
Closing pass (audit round 3) for the growing-DAG section `app:growing-dags` and the main-text
subsection `sec:main-growing`.  Builds on `JointRootCert.NewGrow`.

Items closed here (labels of the manuscript):

* `prop:main-frontier-soundness` — the main-text certificate `growRegretMain` (an empty outside
  boundary gives `0`), `main_frontier_sound`, `main_frontier_mono`, and the exact comparison
  with the appendix definition `growRegretMain_eq_iff`, `growRegretMain_corner`.
* `thm:joint-cost-complexity` — `multi_challenger_argmax_counterexample` (the active challenger
  is the strict argmax of `D̂`), `multi_challenger_tie_counterexample` (deficits 100/100).
* `thm:discovery-lower-bound`(b), `thm:main-growing`(b) — the policy `certAlg` run inside the
  oracle model: `certAlg_schedule`, `certAlg_no_hidden_expansion`, `planted_policy_whp`,
  `planted_root_certification`, `planted_budget`, with the concrete instance
  `starGraph` / `planted_root_certification_star`.
* `thm:joint-lower-bound` — `Ldelta_convexOn`; `sharp_policy` (the factor `1 - 2δ` is attained);
  the interleaved address-box policy `abAlg`: `abAlg_schedule`, `address_box_interleaved`,
  `address_budget`, and `addressBox_family` (the family satisfies the hypotheses of
  `NewGrow.address_box_discovery_first`).
* `thm:growing-separation`, `thm:growing-finite-sample` — the transition system `GStep` of
  Algorithm Growing CD-Joint (data `GData`, guards `GData.Rule1`, `GData.Rule2`,
  `GData.MeasConfig`), `GStep.meas_invariant`, the derived per-step conditions
  `GData.MeasConfig.hD`, `.hcase`, `.hdict` (and the fields `.query_mem`, `.query_max`),
  `growingCDJoint_cost`, `growingCDJoint_anytime_sound`, `growingCDJoint_rule2_pruning`,
  `growingCDJoint_prune_gap`, `GData.certified_iff_Rhat`, and existence of the dual table
  `GData.exists_dualTable`.  No instance of a run with a measurement step is constructed.
-/
import JointRootCert.NewGrow
import JointRootCert.BernoulliLimit

namespace JointRootCert.CloseGrow

open Finset JointRootCert.NewGrow
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

lemma ifp {α : Sort*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

lemma ifn {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

lemma difp {α : Sort*} {c : Prop} [Decidable c] (h : c) {a : c → α} {b : ¬ c → α} :
    dite c a b = a h := by simp [h]

lemma difn {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) {a : c → α} {b : ¬ c → α} :
    dite c a b = b h := by simp [h]

/-! ## `prop:main-frontier-soundness`: the main-text certificate -/

section MainFrontier

variable {V A : Type*} [Fintype V] {G : Implicit V A} {E Θp : Type*}

/-- The growing certificate `R_t^grow(a)` of the MAIN TEXT (`eq:main-growing` and the sentence
after it): "an empty outside boundary gives zero; otherwise an empty retained witness set
gives `+∞`".  The appendix definition `NewGrow.growRegret` (`eq:growing-regret`) instead puts
`+∞` whenever `T_t(a) = ∅`. -/
def growRegretMain (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E) (Φ : V → Set E)
    (ξ : V → ℝ) (a : A) : EReal :=
  if P.O a = ∅ then 0 else growRegret P ev Θ φ Φ ξ a

lemma growRegret_nonneg (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E)
    (Φ : V → Set E) (ξ : V → ℝ) (a : A) : 0 ≤ growRegret P ev Θ φ Φ ξ a := by
  unfold growRegret
  split_ifs
  · exact le_max_left _ _
  · exact le_top

/-- The main-text certificate never exceeds the appendix one. -/
theorem growRegretMain_le (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E)
    (Φ : V → Set E) (ξ : V → ℝ) (a : A) :
    growRegretMain P ev Θ φ Φ ξ a ≤ growRegret P ev Θ φ Φ ξ a := by
  unfold growRegretMain
  split_ifs
  · exact growRegret_nonneg P ev Θ φ Φ ξ a
  · exact le_rfl

/-- **How the two definitions differ (the corner case).**  When the outside boundary is empty
and no terminal of `a` has been discovered, the main text gives `0` and the appendix `+∞`. -/
theorem growRegretMain_corner (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E)
    (Φ : V → Set E) (ξ : V → ℝ) (a : A) (hO : P.O a = ∅) (hT : P.Ta a = ∅) :
    growRegretMain P ev Θ φ Φ ξ a = 0 ∧ growRegret P ev Θ φ Φ ξ a = ⊤ := by
  refine ⟨by simp [growRegretMain, hO], ?_⟩
  exact growRegret_neg P ev Θ φ Φ ξ a (by simp [hT])

/-- **How the two definitions differ (exact statement).**  The main-text and the appendix
certificates coincide except exactly in the corner "no discovered terminal for the action and
empty outside boundary". -/
theorem growRegretMain_eq_iff (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E)
    (Φ : V → Set E) (ξ : V → ℝ) (a : A) :
    growRegretMain P ev Θ φ Φ ξ a = growRegret P ev Θ φ Φ ξ a ↔
      ¬ (P.O a = ∅ ∧ P.Ta a = ∅) := by
  constructor
  · rintro h ⟨hO, hT⟩
    obtain ⟨h1, h2⟩ := growRegretMain_corner P ev Θ φ Φ ξ a hO hT
    rw [h1, h2] at h
    exact EReal.zero_ne_top h
  · intro h
    by_cases hO : P.O a = ∅
    · have hT : (P.Ta a).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        exact fun hT => h ⟨hO, hT⟩
      rw [growRegret_pos P ev Θ φ Φ ξ a hT]
      simp [growRegretMain, hO]
    · simp [growRegretMain, hO]

/-- **Proposition `prop:main-frontier-soundness`, soundness, for the main-text definition.**
Under complete local expansion and canonical reachability (`P : Prefix G`, `hroot`), sound
envelopes (`hsound`) and coverage (`hθ`), `r*(a) ≤ R_t^grow(a)` with the main-text convention.
Outside the corner this is `NewGrow.growing_cancellation_sound`; in the corner (empty outside
boundary) every terminal of `G*` lies in `S*(a)`, so the regret is `≤ 0`. -/
theorem main_frontier_sound (P : Prefix G) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E) (Φ : V → Set E) (ξ : V → ℝ)
    (θs : Θp) (hθ : θs ∈ Θ) (δs μ : V → ℝ) (hμ : ∀ z, μ z = ev θs (φ z) + δs z)
    (hsound : ∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    (a : A) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) :
    (trueRegret G μ a hZ hS : EReal) ≤ growRegretMain P ev Θ φ Φ ξ a := by
  by_cases hO : P.O a = ∅
  · have h0 : trueRegret G μ a hZ hS ≤ 0 := by
      unfold trueRegret
      rw [sub_nonpos]
      refine sup'_le _ _ (fun z hz => ?_)
      have hzt : z ∈ G.term := by simpa [Implicit.Zall] using hz
      rcases P.inside_or_outside hroot a hzt with h | ⟨v, hv, -⟩
      · exact le_sup' (s := G.Sstar a) μ h
      · rw [hO] at hv
        exact absurd hv (Finset.notMem_empty v)
    simp only [growRegretMain, hO, ↓reduceIte]
    exact_mod_cast h0
  · simp only [growRegretMain, hO, ↓reduceIte]
    exact growing_cancellation_sound P hroot ev Θ φ Φ ξ θs hθ δs μ hμ hsound a hZ hS

/-- **Proposition `prop:main-frontier-soundness`, monotonicity, for the main-text
definition.**  For fixed `Θ_t`, a canonical expansion with nested upper envelopes does not
increase the main-text certificate (retained witnesses are preserved by `Prefix.expand`). -/
theorem main_frontier_mono (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E)
    (Φ : V → Set E) (ξ : V → ℝ) {v : V} (hv : P.sink v) (hnt : v ∉ G.term)
    (hnest : ∀ u, G.edge v u → u ∉ P.Vt → Φ u ⊆ Φ v ∧ ξ u ≤ ξ v) (a : A) :
    growRegretMain (P.expand v hv hnt) ev Θ φ Φ ξ a ≤ growRegretMain P ev Θ φ Φ ξ a := by
  by_cases hO : P.O a = ∅
  · have hO' : (P.expand v hv hnt).O a = ∅ := by
      refine Finset.eq_empty_of_forall_notMem (fun w hw => ?_)
      rcases P.O_expand hv hnt a hw with h | ⟨-, -, h⟩
      · rw [hO] at h
        exact absurd h (Finset.notMem_empty w)
      · rw [hO] at h
        exact absurd h (Finset.notMem_empty v)
    simp [growRegretMain, hO, hO']
  · calc growRegretMain (P.expand v hv hnt) ev Θ φ Φ ξ a
        ≤ growRegret (P.expand v hv hnt) ev Θ φ Φ ξ a := growRegretMain_le _ ev Θ φ Φ ξ a
      _ ≤ growRegret P ev Θ φ Φ ξ a := growing_cancellation_mono P ev Θ φ Φ ξ hv hnt hnest a
      _ = growRegretMain P ev Θ φ Φ ξ a := by simp [growRegretMain, hO]

end MainFrontier

/-! ## `thm:joint-cost-complexity`: the multi-challenger counterexample, faithfully -/

section JointCost

open Matrix

/-- The certificate value `D̂ = gᵀm + β‖g‖_{V⁻¹} + ξ̄ + s_opt` of a challenger with dual
contrast `g`, residual term `ξ̄` and structural slack `s_opt` (`eq:growing-split-socp`). -/
def DhatVal {n : Type*} [Fintype n] [DecidableEq n] (Vm : Matrix n n ℝ) (β : ℝ)
    (m g : n → ℝ) (ξv s : ℝ) : ℝ :=
  g ⬝ᵥ m + β * Real.sqrt (qinv Vm g) + ξv + s

lemma qinv_one_fin1 (c : ℝ) :
    qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => c) = c * c := by
  simp [qinv, dotProduct]

lemma cross_one_fin1 (c : ℝ) :
    (fun _ : Fin 1 => c) ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ (fun _ => (1 : ℝ)) = c := by
  simp [dotProduct]

/-- **Proposition `thm:joint-cost-complexity`, limitation, with the active challenger the
argmax of `D̂`.**  Dimension one, `V = 1`, `β = 1`, `m = 0.9`, `ε = 0`, `φ_x = 1`, unit costs,
`ρ_pred = 1`, no residuals.  Challenger 1 (a frontier node): dual contrast `0`, slack
`s_opt = 1`, so `D̂₁ = 1` and `w_stat = 0`.  Challenger 2 (a terminal): dual contrast `-9`,
slack `0`, so `D̂₂ = -8.1 + 9 = 0.9`.  Both are unresolved (`D̂ > ε`), challenger 1 is the
*strict* argmax of `D̂`, i.e. the active challenger, with deficits `d = (D̂ - ε)₊ = (1, 0.9)`.
Measurement beats expanding the active challenger (`α^meas ≥ α^exp`), and yet
`s_opt = 1 > 0 = c_{e,max} w_stat / (ρ c_{m,min})`.  This replaces
`NewGrow.multi_challenger_counterexample`, where the "active" challenger was not the
maximiser of `D̂`. -/
theorem multi_challenger_argmax_counterexample :
    DhatVal (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0.9) (fun _ => 0) 0 1 = 1 ∧
    DhatVal (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0.9) (fun _ => -9) 0 0 = 0.9 ∧
    ¬ (alphaMeas (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (univ : Finset (Fin 2))
        ![max (DhatVal (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0.9) (fun _ => 0) 0 1 - 0) 0,
          max (DhatVal (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0.9) (fun _ => -9) 0 0 - 0) 0]
        ![fun _ => 0, fun _ => -9] 1 (fun _ => 1) <
      alphaExp
        (max (DhatVal (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0.9) (fun _ => 0) 0 1 - 0) 0)
        1 1 0 1) ∧
    ¬ ((1 : ℝ) ≤ 1 * (1 * Real.sqrt (qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 0))) /
        (1 * 1)) := by
  have s81 : Real.sqrt ((-9 : ℝ) * -9) = 9 := by
    rw [show ((-9 : ℝ) * -9) = 9 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have D1 : DhatVal (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0.9) (fun _ => 0) 0 1 = 1 := by
    simp [DhatVal, qinv_one_fin1, dotProduct]
  have D2 : DhatVal (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0.9) (fun _ => -9) 0 0 = 0.9 := by
    simp only [DhatVal, qinv_one_fin1, s81]
    simp [dotProduct]
    norm_num
  have h43 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  have hsq : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) h43
    norm_num at this
    exact this
  have hs : (9 : ℝ) / Real.sqrt 2 ≤ 27 / 4 := by
    rw [div_eq_mul_inv]
    linarith
  refine ⟨D1, D2, ?_, ?_⟩
  · rw [not_lt, D1, D2]
    simp only [alphaMeas, alphaExp, dW, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, qinv_one_fin1, cross_one_fin1, s81]
    norm_num
    linarith
  · rw [qinv_one_fin1]
    norm_num

/-- The same limitation with a tie (the numbers suggested in review): deficits `100` and
`100`, the active challenger with contrast `0` and slack `1`, the second with contrast `10`.
The measurement score is `100 (10 - √50) ≥ 100`, the expansion score of the active challenger
is `100`, and `s_opt = 1 > 0 = w_stat`. -/
theorem multi_challenger_tie_counterexample :
    ¬ (alphaMeas (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (univ : Finset (Fin 2)) ![100, 100]
        ![fun _ => 0, fun _ => 10] 1 (fun _ => 1) < alphaExp 100 1 1 0 1) ∧
    ¬ ((1 : ℝ) ≤ 1 * (1 * Real.sqrt (qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 0))) /
        (1 * 1)) := by
  have s100 : Real.sqrt ((10 : ℝ) * 10) = 10 := by
    rw [show ((10 : ℝ) * 10) = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hs : Real.sqrt 50 ≤ 9 := by
    rw [show (9 : ℝ) = Real.sqrt (9 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [not_lt]
    simp only [alphaMeas, alphaExp, dW, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, qinv_one_fin1, cross_one_fin1, s100]
    norm_num
    linarith
  · rw [qinv_one_fin1]
    norm_num

end JointCost

/-! ## Transcripts of the interaction model -/

section Transcript

variable {Q R : Type*}

lemma run_length (O : List Q → Q → R) (alg : List R → Q) (m : ℕ) :
    (run O alg m).2.length = m ∧ (run O alg m).1.length = m := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    have e2 : (run O alg (m + 1)).2 =
        O (run O alg m).1 (alg (run O alg m).2) :: (run O alg m).2 := rfl
    have e1 : (run O alg (m + 1)).1 = alg (run O alg m).2 :: (run O alg m).1 := rfl
    rw [e1, e2, List.length_cons, List.length_cons, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- The reply of round `t` sits at position `m - 1 - t` of the reply list after `m` rounds. -/
lemma run_reply (O : List Q → Q → R) (alg : List R → Q) {m t : ℕ} (ht : t < m) :
    (run O alg m).2[m - 1 - t]? = some (O (run O alg t).1 (queryAt O alg t)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have e2 : (run O alg (m + 1)).2 =
        O (run O alg m).1 (alg (run O alg m).2) :: (run O alg m).2 := rfl
    rw [e2]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
    · have e : m + 1 - 1 - t = (m - 1 - t) + 1 := by omega
      rw [e, List.getElem?_cons_succ]
      exact ih h
    · have e : t + 1 - 1 - t = 0 := by omega
      rw [e, List.getElem?_cons_zero]
      rfl

/-- The average of the decoded replies of rounds `start, …, start + n - 1`, read off the
reply list (most recent first). -/
def avgAt (val : R → ℝ) (n : ℕ) (rs : List R) (start : ℕ) : ℝ :=
  (∑ i ∈ range n, (rs[rs.length - 1 - (start + i)]?).elim 0 val) / n

lemma avgAt_run (O : List Q → Q → R) (alg : List R → Q) (val : R → ℝ) {m n start : ℕ}
    (h : start + n ≤ m) :
    avgAt val n (run O alg m).2 start =
      (∑ i ∈ range n, val (O (run O alg (start + i)).1 (queryAt O alg (start + i)))) / n := by
  unfold avgAt
  congr 1
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : start + i < m := by
    have := mem_range.mp hi
    omega
  rw [(run_length O alg m).1, run_reply O alg hi']
  rfl

end Transcript

/-! ## `thm:discovery-lower-bound`(b): the certification policy inside the oracle model -/

section PlantedPolicy

open MeasureTheory ProbabilityTheory

variable {N : ℕ} {Node R : Type*}

/-- **The root-certification policy** for the planted family, as an algorithm of the
interaction model `NewGrow.run` (next query from the replies so far).  Round `0`: expand
`a₁`; round `1`: expand `a₂`; rounds `2, …, n+1`: measure the private terminal `z_in`; rounds
`n+2, …, 2n+1`: measure `z_out`; round `2n+2`: form `ub = Ȳ_out + r`, `lb = Ȳ_in - r` and
stop.  The stop query `stop z_in` is the output "certify the root action `a₁`" (the action
owning the private terminal `z_in`); `stop z_out` is the output "no certificate" (the
query type of the model has no other stop symbol).  It never expands a node of `P_D`. -/
def certAlg (a1 a2 : Node) (val : R → ℝ) (n : ℕ) (r ε : ℝ) (rs : List R) :
    Query Node (PTerm N) :=
  if rs.length = 0 then Query.expand a1
  else if rs.length = 1 then Query.expand a2
  else if rs.length < 2 + n then Query.measure PTerm.zin
  else if rs.length < 2 + 2 * n then Query.measure PTerm.zout
  else if (avgAt val n rs (2 + n) + r) - (avgAt val n rs 2 - r) ≤ ε then Query.stop PTerm.zin
  else Query.stop PTerm.zout

lemma certAlg_eq (a1 a2 : Node) (val : R → ℝ) (n : ℕ) (r ε : ℝ) (rs : List R) :
    (certAlg a1 a2 val n r ε rs : Query Node (PTerm N)) =
      if rs.length = 0 then Query.expand a1
      else if rs.length = 1 then Query.expand a2
      else if rs.length < 2 + n then Query.measure PTerm.zin
      else if rs.length < 2 + 2 * n then Query.measure PTerm.zout
      else if (avgAt val n rs (2 + n) + r) - (avgAt val n rs 2 - r) ≤ ε then
        Query.stop PTerm.zin
      else Query.stop PTerm.zout := rfl

variable (O : List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
  (a1 a2 : Node) (val : R → ℝ) (n : ℕ) (r ε : ℝ)

lemma certAlg_query (k : ℕ) :
    queryAt O (certAlg a1 a2 val n r ε) k =
      certAlg a1 a2 val n r ε (run O (certAlg a1 a2 val n r ε) k).2 := rfl

/-- **The schedule of the policy** (every sample point, every oracle): two expansions (of the
root actions), then `2n` measurements of the private terminals, then a stop at round `2n+2`.
So it makes exactly `2` expansions and `2n` measurements. -/
theorem certAlg_schedule :
    queryAt O (certAlg a1 a2 val n r ε) 0 = Query.expand a1 ∧
    queryAt O (certAlg a1 a2 val n r ε) 1 = Query.expand a2 ∧
    (∀ k, 2 ≤ k → k < 2 + n →
      queryAt O (certAlg a1 a2 val n r ε) k = Query.measure PTerm.zin) ∧
    (∀ k, 2 + n ≤ k → k < 2 + 2 * n →
      queryAt O (certAlg a1 a2 val n r ε) k = Query.measure PTerm.zout) ∧
    (∀ k < 2 + 2 * n, ¬ Query.isStop (queryAt O (certAlg a1 a2 val n r ε) k)) ∧
    Query.isStop (queryAt O (certAlg a1 a2 val n r ε) (2 + 2 * n)) := by
  have hq : ∀ k, queryAt O (certAlg a1 a2 val n r ε) k =
      certAlg a1 a2 val n r ε (run O (certAlg a1 a2 val n r ε) k).2 := fun _ => rfl
  have hl := fun k => (run_length O (certAlg a1 a2 val n r ε) k).1
  have hin : ∀ k, 2 ≤ k → k < 2 + n →
      queryAt O (certAlg a1 a2 val n r ε) k = Query.measure PTerm.zin := by
    intro k h1 h2
    rw [hq, certAlg_eq]
    rw [hl k, ifn (by omega), ifn (by omega), ifp h2]
  have hout : ∀ k, 2 + n ≤ k → k < 2 + 2 * n →
      queryAt O (certAlg a1 a2 val n r ε) k = Query.measure PTerm.zout := by
    intro k h1 h2
    rw [hq, certAlg_eq]
    rw [hl k, ifn (by omega), ifn (by omega), ifn (by omega), ifp h2]
  have h0 : queryAt O (certAlg a1 a2 val n r ε) 0 = Query.expand a1 := by
    rw [hq, certAlg_eq]
    rw [hl 0, ifp rfl]
  have h1 : queryAt O (certAlg a1 a2 val n r ε) 1 = Query.expand a2 := by
    rw [hq, certAlg_eq]
    rw [hl 1, ifn (by omega), ifp rfl]
  refine ⟨h0, h1, hin, hout, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · rw [h0]
        exact id
      · rw [h1]
        exact id
    · rcases Nat.lt_or_ge k (2 + n) with h' | h'
      · rw [hin k h h']
        exact id
      · rw [hout k h' hk]
        exact id
  · rw [hq, certAlg_eq]
    rw [hl, ifn (by omega), ifn (by omega), ifn (by omega), ifn (by omega)]
    split_ifs <;> exact trivial

/-- The decision of the policy at its stopping round. -/
lemma certAlg_stop_zin
    (h : (avgAt val n (run O (certAlg a1 a2 val n r ε) (2 + 2 * n)).2 (2 + n) + r) -
      (avgAt val n (run O (certAlg a1 a2 val n r ε) (2 + 2 * n)).2 2 - r) ≤ ε) :
    Issued Query.isStop O (certAlg a1 a2 val n r ε) (Query.stop PTerm.zin) := by
  refine ⟨2 + 2 * n, ?_, (certAlg_schedule O a1 a2 val n r ε).2.2.2.2.1⟩
  rw [certAlg_query, certAlg_eq]
  rw [(run_length O _ _).1, ifn (by omega), ifn (by omega), ifn (by omega),
    ifn (by omega), ifp h]

/-- **No discovery inside `P_D`.**  The only queries the policy ever issues are the two root
expansions, measurements of the two private terminals, and a stop; in particular it never
expands the parent of a hidden leaf (nor any other node of `P_D`) and never measures a hidden
leaf. -/
theorem certAlg_no_hidden_expansion (k : ℕ) :
    queryAt O (certAlg a1 a2 val n r ε) k = Query.expand a1 ∨
    queryAt O (certAlg a1 a2 val n r ε) k = Query.expand a2 ∨
    queryAt O (certAlg a1 a2 val n r ε) k = Query.measure PTerm.zin ∨
    queryAt O (certAlg a1 a2 val n r ε) k = Query.measure PTerm.zout ∨
    queryAt O (certAlg a1 a2 val n r ε) k = Query.stop PTerm.zin ∨
    queryAt O (certAlg a1 a2 val n r ε) k = Query.stop PTerm.zout := by
  rw [certAlg_query, certAlg_eq]
  split_ifs <;> simp

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The upper bound `ub = Ȳ_out + r` computed by the policy (in terms of the noise). -/
def plantedUB (ξ : ℕ → Ω → ℝ) (μ : PTerm N → ℝ) (n : ℕ) (r : ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, (μ PTerm.zout + ξ (2 + n + i) ω)) / n + r

/-- The lower bound `lb = Ȳ_in - r` computed by the policy. -/
def plantedLB (ξ : ℕ → Ω → ℝ) (μ : PTerm N → ℝ) (n : ℕ) (r : ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, (μ PTerm.zin + ξ (2 + i) ω)) / n - r

/-- On the planted oracle with additive noise `ξ_k` at round `k`, the averages read by the
policy are the sample means of the two private terminals. -/
lemma certAlg_avgs (parent : Fin N → Node)
    (base : List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : List (Query Node (PTerm N)) → PTerm N → ℝ → R) (μ : PTerm N → ℝ) (ξ : ℕ → ℝ)
    (hval : ∀ past z m, val (meas past z m) = m + ξ past.length) :
    avgAt val n (run (plantedOracle parent base meas μ) (certAlg a1 a2 val n r ε)
        (2 + 2 * n)).2 (2 + n) = (∑ i ∈ range n, (μ PTerm.zout + ξ (2 + n + i))) / n ∧
    avgAt val n (run (plantedOracle parent base meas μ) (certAlg a1 a2 val n r ε)
        (2 + 2 * n)).2 2 = (∑ i ∈ range n, (μ PTerm.zin + ξ (2 + i))) / n := by
  obtain ⟨-, -, hin, hout, -, -⟩ :=
    certAlg_schedule (plantedOracle parent base meas μ) a1 a2 val n r ε
  constructor
  · rw [avgAt_run _ _ _ (by omega)]
    congr 1
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [hout (2 + n + i) (by omega) (by omega)]
    simp only [plantedOracle, legal, ↓reduceIte]
    rw [hval, (run_length _ _ _).2]
  · rw [avgAt_run _ _ _ (by omega)]
    congr 1
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [hin (2 + i) (by omega) (by omega)]
    simp only [plantedOracle, legal, ↓reduceIte]
    rw [hval, (run_length _ _ _).2]

/-- **Theorem `thm:discovery-lower-bound`(b) / `thm:main-growing`(b): the policy, run inside
the oracle model, returns a valid `ε`-certificate with probability `≥ 1 - δ`.**
The oracle is `NewGrow.plantedOracle` of an instance with means `μ` (`μ(z_in) = 0.80`,
`μ(z_out) = 0.10`: every instance `I₀, …, I_N`), whose reply to a legal measurement at round
`k` decodes to `μ(z) + ξ_k` with `ξ_k` i.i.d. `N(0, v)` (`v = σ²`).  With radius `r = 7/40`
and `n ≥ max(1, (3200/49) σ² log(4/δ))` observations per private terminal, with probability at
least `1 - δ` the policy stops with output `stop z_in` (certify `a₁`) and its bounds are valid
and separated: `μ(z_out) ≤ ub`, `lb ≤ μ(z_in)`, `ub - lb ≤ ε`.  This runs
`NewGrow.planted_two_arm` and `planted_sample_size` on the transcript of `NewGrow.run`. -/
theorem planted_policy_whp (P : Measure Ω) [IsProbabilityMeasure P] (parent : Fin N → Node)
    (a1 a2 : Node) (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R) (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ) {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P)
    (hval : ∀ ω past z m, val (meas ω past z m) = m + ξ past.length ω)
    {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hsize : 3200 / 49 * (v : ℝ) * Real.log (4 / δ) ≤ n)
    (μ : PTerm N → ℝ) (hin : μ PTerm.zin = 0.80) (hout : μ PTerm.zout = 0.10) :
    P.real {ω | ¬ (Issued Query.isStop (plantedOracle parent (base ω) (meas ω) μ)
          (certAlg a1 a2 val n (7 / 40) ε) (Query.stop PTerm.zin) ∧
        μ PTerm.zout ≤ plantedUB ξ μ n (7 / 40) ω ∧ plantedLB ξ μ n (7 / 40) ω ≤ μ PTerm.zin ∧
        plantedUB ξ μ n (7 / 40) ω - plantedLB ξ μ n (7 / 40) ω ≤ ε)} ≤ δ := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hδ' : 4 * Real.exp (-(n * (7 / 40 : ℝ) ^ 2 / (2 * v))) ≤ δ := by
    refine planted_sample_size hvpos (by norm_num) hδ ?_
    have e : 2 * (v : ℝ) * Real.log (4 / δ) / (7 / 40 : ℝ) ^ 2 =
        3200 / 49 * (v : ℝ) * Real.log (4 / δ) := by
      field_simp
      ring
    rw [e]
    exact hsize
  have hindI : iIndepFun (fun i ω => μ PTerm.zin + ξ (2 + i) ω) P :=
    (hind.precomp (g := fun i : ℕ => 2 + i) (fun a b h => by simpa using h)).comp
      (fun _ x => μ PTerm.zin + x) (fun _ => measurable_const_add _)
  have hindO : iIndepFun (fun i ω => μ PTerm.zout + ξ (2 + n + i) ω) P :=
    (hind.precomp (g := fun i : ℕ => 2 + n + i) (fun a b h => by simpa using h)).comp
      (fun _ x => μ PTerm.zout + x) (fun _ => measurable_const_add _)
  have hlawI : ∀ i, HasLaw (fun ω => μ PTerm.zin + ξ (2 + i) ω)
      (gaussianReal (μ PTerm.zin) v) P := by
    intro i
    have h := gaussianReal_const_add (hlaw (2 + i)) (μ PTerm.zin)
    rwa [zero_add] at h
  have hlawO : ∀ i, HasLaw (fun ω => μ PTerm.zout + ξ (2 + n + i) ω)
      (gaussianReal (μ PTerm.zout) v) P := by
    intro i
    have h := gaussianReal_const_add (hlaw (2 + n + i)) (μ PTerm.zout)
    rwa [zero_add] at h
  have hgap : μ PTerm.zout + 4 * (7 / 40 : ℝ) ≤ μ PTerm.zin + ε := by
    rw [hin, hout]
    norm_num
    linarith
  have key := planted_two_arm (P := P) hv hindI hlawI hindO hlawO hn
    (by norm_num : (0 : ℝ) ≤ 7 / 40) hgap hδ'
  refine (measureReal_mono (fun ω hω => ?_)).trans key
  intro hgood
  refine hω ⟨?_, hgood.1, hgood.2.1, hgood.2.2⟩
  refine certAlg_stop_zin _ a1 a2 val n (7 / 40) ε ?_
  obtain ⟨e1, e2⟩ := certAlg_avgs a1 a2 val n (7 / 40) ε parent (base ω) (meas ω) μ
    (fun k => ξ k ω) (hval ω)
  rw [e1, e2]
  exact hgood.2.2

/-- **Theorem `thm:discovery-lower-bound`(b) / `thm:main-growing`(b), assembled.**
`G` is the implicit DAG of an instance of the planted family: `a₁ = act true` has children
`z_in` and the root `p` of the shared subtree `P_D`, `a₂ = act false` has children `z_out`
and `p`, the private terminal `z_out` is childless, and `μV` are the terminal means (`0.80`
at `z_in`, `0.10` at `z_out`, anything on `P_D`, so all of `I₀, …, I_N`).  The policy
`certAlg`, interacting with the planted oracle (i.i.d. `N(0, σ²)` measurement noise), makes
exactly `2` expansions and `2n` measurements (`certAlg_schedule`), none inside `P_D`
(`certAlg_no_hidden_expansion`), and with probability at least `1 - δ` it stops with the
output "certify `a₁`" while `r*(a₁) ≤ ε` holds on the full implicit DAG, the certificate
being the prefix after the two root expansions (`planted_outside`) with the bounds
`ub`, `lb` (`two_point_certificate`).  Here `n ≥ max(1, (3200/49) σ² log(4/δ))`; see
`planted_budget` for `2n ≤ 4 + (6400/49) σ² log(4/δ) = O(1 + σ² log(1/δ))`. -/
theorem planted_root_certification {V : Type*} [Fintype V] (G : Implicit V Bool)
    (zinV zoutV p : V)
    (h1 : ∀ u, G.edge (G.act true) u ↔ u = zinV ∨ u = p)
    (h2 : ∀ u, G.edge (G.act false) u ↔ u = zoutV ∨ u = p)
    (hat : G.act true ∉ G.term) (haf : G.act false ∉ G.term) (hzin : zinV ∈ G.term)
    (hleaf : ∀ u, ¬ G.edge zoutV u) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hZ : G.Zall.Nonempty) (hS : (G.Sstar true).Nonempty)
    (P : Measure Ω) [IsProbabilityMeasure P] (parent : Fin N → Node)
    (a1 a2 : Node) (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R) (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ) {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P)
    (hval : ∀ ω past z m, val (meas ω past z m) = m + ξ past.length ω)
    {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hsize : 3200 / 49 * (v : ℝ) * Real.log (4 / δ) ≤ n)
    (μ : PTerm N → ℝ) (hin : μ PTerm.zin = 0.80) (hout : μ PTerm.zout = 0.10)
    (μV : V → ℝ) (hVin : μV zinV = μ PTerm.zin) (hVout : μV zoutV = μ PTerm.zout) :
    P.real {ω | ¬ (Issued Query.isStop (plantedOracle parent (base ω) (meas ω) μ)
          (certAlg a1 a2 val n (7 / 40) ε) (Query.stop PTerm.zin) ∧
        trueRegret G μV true hZ hS ≤ ε)} ≤ δ := by
  refine (measureReal_mono (fun ω hω => ?_)).trans
    (planted_policy_whp P parent a1 a2 base meas val ξ hv hind hlaw hval hn hε hδ hsize μ
      hin hout)
  rintro ⟨hstop, hub, hlb, hcert⟩
  obtain ⟨hO, hTa⟩ := planted_outside G zinV zoutV p h1 h2 hat haf hzin
  exact hω ⟨hstop, two_point_certificate _ hroot true zinV zoutV hO hTa hleaf μV hε
    (hVout ▸ hub) (hVin ▸ hlb) hcert hZ hS⟩

/-- **Explicit budget.**  The sample size `n = max(1, ⌈(3200/49) σ² log(4/δ)⌉)` meets the
requirement of `planted_root_certification`, and the total number of measurements is
`2n ≤ 4 + (6400/49) σ² log(4/δ)`: `O(1 + σ² log(1/δ))` measurements and `2` expansions. -/
theorem planted_budget {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 < δ) (hδ4 : δ ≤ 4) :
    1 ≤ max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊ ∧
    3200 / 49 * v * Real.log (4 / δ) ≤ (max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊ : ℕ) ∧
    (2 * (max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊ : ℕ) : ℝ) ≤
      4 + 6400 / 49 * v * Real.log (4 / δ) := by
  have hlog : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hx : 0 ≤ 3200 / 49 * v * Real.log (4 / δ) := by positivity
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  · have h1 : ((max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊ : ℕ) : ℝ) ≤
        1 + (⌈3200 / 49 * v * Real.log (4 / δ)⌉₊ : ℝ) := by
      have : max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊ ≤
          1 + ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊ := by omega
      exact_mod_cast this
    have h2 := (Nat.ceil_lt_add_one hx).le
    linarith

/-- The means of every instance of the planted family at the two private terminals. -/
lemma planted_means (j : Fin N) :
    mu0 (PTerm.zin : PTerm N) = 0.80 ∧ mu0 (PTerm.zout : PTerm N) = 0.10 ∧
    muJ j PTerm.zin = 0.80 ∧ muJ j PTerm.zout = 0.10 := ⟨rfl, rfl, rfl, rfl⟩

/-! ### A concrete implicit DAG satisfying the hypotheses of `planted_root_certification` -/

instance ptermFintype : Fintype (PTerm N) :=
  Fintype.ofSurjective
    (fun o : Option (Option (Fin N)) =>
      match o with
      | none => PTerm.zin
      | some none => PTerm.zout
      | some (some j) => PTerm.leaf j)
    (by
      rintro (_ | _ | j)
      · exact ⟨none, rfl⟩
      · exact ⟨some none, rfl⟩
      · exact ⟨some (some j), rfl⟩)

/-- Vertices: the two root actions, the shared node `p`, and the terminals. -/
abbrev StarV (N : ℕ) : Type := Bool ⊕ (Unit ⊕ PTerm N)

/-- A planted-family DAG in which the shared subtree below `p` is a star over the `N` hidden
leaves (the certification argument never looks below `p`, so its shape is immaterial). -/
def starGraph (N : ℕ) : Implicit (StarV N) Bool where
  edge u w :=
    (u = Sum.inl true ∧ (w = Sum.inr (Sum.inr PTerm.zin) ∨ w = Sum.inr (Sum.inl ()))) ∨
    (u = Sum.inl false ∧ (w = Sum.inr (Sum.inr PTerm.zout) ∨ w = Sum.inr (Sum.inl ()))) ∨
    (u = Sum.inr (Sum.inl ()) ∧ ∃ j : Fin N, w = Sum.inr (Sum.inr (PTerm.leaf j)))
  act a := Sum.inl a
  term := Set.range (fun z => Sum.inr (Sum.inr z))

/-- Terminal means on the vertices of `starGraph`. -/
def starMu (μ : PTerm N → ℝ) : StarV N → ℝ
  | Sum.inr (Sum.inr z) => μ z
  | _ => 0

lemma starGraph_reach (z : PTerm N) :
    ∃ a, (starGraph N).Reach ((starGraph N).act a) (Sum.inr (Sum.inr z)) := by
  rcases z with _ | _ | j
  · exact ⟨true, Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  · exact ⟨false, Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
  · refine ⟨true, Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr rfl⟩)) ?_⟩
    exact Or.inr (Or.inr ⟨rfl, j, rfl⟩)

/-- **`planted_root_certification` on a concrete instance** (the hypotheses on the implicit
DAG are jointly satisfiable): on `starGraph N` with terminal means `μ` (`0.80` at `z_in`,
`0.10` at `z_out`, e.g. `mu0` or `muJ j`, see `planted_means`), the policy `certAlg` stops
with "certify the first root action" and its regret is at most `ε`, with probability at
least `1 - δ`. -/
theorem planted_root_certification_star {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (parent : Fin N → Node)
    (a1 a2 : Node) (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R) (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ) {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P)
    (hval : ∀ ω past z m, val (meas ω past z m) = m + ξ past.length ω)
    {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hsize : 3200 / 49 * (v : ℝ) * Real.log (4 / δ) ≤ n)
    (μ : PTerm N → ℝ) (hin : μ PTerm.zin = 0.80) (hout : μ PTerm.zout = 0.10) :
    ∃ (hZ : (starGraph N).Zall.Nonempty) (hS : ((starGraph N).Sstar true).Nonempty),
      P.real {ω | ¬ (Issued Query.isStop (plantedOracle parent (base ω) (meas ω) μ)
          (certAlg a1 a2 val n (7 / 40) ε) (Query.stop PTerm.zin) ∧
        trueRegret (starGraph N) (starMu μ) true hZ hS ≤ ε)} ≤ δ := by
  have hterm : ∀ z : PTerm N, (Sum.inr (Sum.inr z) : StarV N) ∈ (starGraph N).term :=
    fun z => ⟨z, rfl⟩
  have hZ : (starGraph N).Zall.Nonempty :=
    ⟨Sum.inr (Sum.inr PTerm.zin), by simp [Implicit.Zall, hterm]⟩
  have hS : ((starGraph N).Sstar true).Nonempty := by
    refine ⟨Sum.inr (Sum.inr PTerm.zin), ?_⟩
    simp only [Implicit.Sstar, Implicit.Zof, mem_filter, mem_univ, true_and]
    exact ⟨hterm _, Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  refine ⟨hZ, hS, ?_⟩
  refine planted_root_certification (starGraph N) (Sum.inr (Sum.inr PTerm.zin))
    (Sum.inr (Sum.inr PTerm.zout)) (Sum.inr (Sum.inl ())) ?_ ?_ ?_ ?_ (hterm _) ?_ ?_ hZ hS
    P parent a1 a2 base meas val ξ hv hind hlaw hval hn hε hδ hsize μ hin hout (starMu μ)
    rfl rfl
  · intro u
    simp [starGraph]
  · intro u
    simp [starGraph]
  · simp [starGraph]
  · simp [starGraph]
  · intro u
    simp [starGraph]
  · rintro z ⟨t, rfl⟩
    exact starGraph_reach t

end PlantedPolicy

/-! ## `thm:joint-lower-bound`: convexity of the barrier `L_δ` -/

section Barrier

/-- `p ↦ kl(p, q)` is convex on `[0, 1]`. -/
lemma bkl_convexOn_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => bkl p q) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := Real.strictConcave_binEntropy.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  rw [bkl_eq_binEntropy _ hq0 hq1, bkl_eq_binEntropy _ hq0 hq1, bkl_eq_binEntropy _ hq0 hq1]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [hc]

lemma Ldelta_eq_max (δ h : ℝ) : Ldelta δ h = bkl (max (1 - δ - h) δ) δ := by
  unfold Ldelta
  split_ifs with c
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), bkl_self]

/-- **Theorem `thm:joint-lower-bound`, convexity of the barrier.**  For `δ ∈ (0, 1/2)` the
binary-KL barrier `L_δ` (equal to `kl(1 - δ - h, δ)` for `h < 1 - 2δ` and to `0` beyond) is
convex on `[0, ∞)`, including across the junction `h = 1 - 2δ`.  With
`NewGrow.Ldelta_antitone` this is the "convex nonincreasing" claim, which makes
`eq:joint-lower-bound` (`NewGrow.occupancy_lp_bound`) a convex program. -/
theorem Ldelta_convexOn {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (Ldelta δ) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  simp only [smul_eq_mul]
  rw [Ldelta_eq_max, Ldelta_eq_max, Ldelta_eq_max]
  have hpx1 : max (1 - δ - x) δ ≤ 1 - δ := max_le (by linarith) (by linarith)
  have hpy1 : max (1 - δ - y) δ ≤ 1 - δ := max_le (by linarith) (by linarith)
  have hpxδ : δ ≤ max (1 - δ - x) δ := le_max_right _ _
  have hpyδ : δ ≤ max (1 - δ - y) δ := le_max_right _ _
  have hxl : 1 - δ - x ≤ max (1 - δ - x) δ := le_max_left _ _
  have hyl : 1 - δ - y ≤ max (1 - δ - y) δ := le_max_left _ _
  have hz0 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  obtain rfl : b = 1 - a := by linarith
  have hcomb1 : a * max (1 - δ - x) δ + (1 - a) * max (1 - δ - y) δ ≤ 1 - δ := by
    nlinarith [mul_le_mul_of_nonneg_left hpx1 ha, mul_le_mul_of_nonneg_left hpy1 hb]
  have hzle : max (1 - δ - (a * x + (1 - a) * y)) δ ≤
      a * max (1 - δ - x) δ + (1 - a) * max (1 - δ - y) δ := by
    refine max_le ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left hxl ha, mul_le_mul_of_nonneg_left hyl hb]
    · nlinarith [mul_le_mul_of_nonneg_left hpxδ ha, mul_le_mul_of_nonneg_left hpyδ hb]
  have hz1 : max (1 - δ - (a * x + (1 - a) * y)) δ < 1 :=
    max_lt (by linarith) (by linarith)
  have h1 := bkl_mono_left hδ0 (le_max_right (1 - δ - (a * x + (1 - a) * y)) δ) hz1 hzle
    (by linarith)
  have h2 := (bkl_convexOn_left hδ0 (by linarith : δ < 1)).2
    (x := max (1 - δ - x) δ) (y := max (1 - δ - y) δ)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ha hb hab
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

end Barrier

/-! ## `thm:joint-lower-bound`(a): the factor `1 - 2δ` is attained -/

section Sharp

open MeasureTheory

/-- Queries of the two-completion example: one structural expansion, reading its reply, and
stopping with a guess of the hidden bit. -/
inductive SQ : Type
  | expand
  | look
  | stop (b : Bool)

/-- Stop queries. -/
def SQ.isStop : SQ → Prop
  | SQ.stop _ => True
  | _ => False

/-- The two completions `ω_b`, `b ∈ {false, true}`: they differ only in the bit revealed by
the single expansion (read by `look` once `expand` has been issued; in the interaction model
of `NewGrow` replies may differ only after the boundary query has been issued). -/
def sharpOracle (b : Bool) : List SQ → SQ → Bool := fun past q =>
  match q with
  | SQ.look => if SQ.expand ∈ past then b else false
  | _ => false

/-- The policy "skip the expansion with probability `2δ` and guess uniformly; otherwise
expand and report the revealed bit".  Sample points: `0` (guess `false`), `1` (guess `true`),
`2` (expand). -/
def sharpAlg (ω : Fin 3) (rs : List Bool) : SQ :=
  if ω = 0 then SQ.stop false
  else if ω = 1 then SQ.stop true
  else match rs with
    | [] => SQ.expand
    | [_] => SQ.look
    | r :: _ :: _ => SQ.stop r

/-- The law of the internal randomness: mass `δ`, `δ`, `1 - 2δ`. -/
def sharpP (δ : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal δ • Measure.dirac 0 + ENNReal.ofReal δ • Measure.dirac 1 +
    ENNReal.ofReal (1 - 2 * δ) • Measure.dirac 2

lemma sharpP_apply (δ : ℝ) (S : Set (Fin 3)) :
    sharpP δ S = (if (0 : Fin 3) ∈ S then ENNReal.ofReal δ else 0) +
      (if (1 : Fin 3) ∈ S then ENNReal.ofReal δ else 0) +
      (if (2 : Fin 3) ∈ S then ENNReal.ofReal (1 - 2 * δ) else 0) := by
  simp [sharpP, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := S)), Set.indicator]

lemma sharpP_prob {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) : IsProbabilityMeasure (sharpP δ) := by
  refine ⟨?_⟩
  rw [sharpP_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [← ENNReal.ofReal_add hδ0 hδ0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show δ + δ + (1 - 2 * δ) = 1 by ring, ENNReal.ofReal_one]

lemma sharp_q0 (b : Bool) (m : ℕ) :
    queryAt (sharpOracle b) (sharpAlg 0) m = SQ.stop false := by
  simp [queryAt, sharpAlg]

lemma sharp_q1 (b : Bool) (m : ℕ) :
    queryAt (sharpOracle b) (sharpAlg 1) m = SQ.stop true := by
  simp [queryAt, sharpAlg]

lemma sharp_q2 (b : Bool) :
    queryAt (sharpOracle b) (sharpAlg 2) 0 = SQ.expand ∧
    queryAt (sharpOracle b) (sharpAlg 2) 1 = SQ.look ∧
    queryAt (sharpOracle b) (sharpAlg 2) 2 = SQ.stop b := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [queryAt, run, sharpAlg, sharpOracle]

/-- The transcript of the policy on completion `ω_b`. -/
lemma sharp_issued (b : Bool) (ω : Fin 3) (q : SQ) :
    Issued SQ.isStop (sharpOracle b) (sharpAlg ω) q ↔
      (ω = 0 ∧ q = SQ.stop false) ∨ (ω = 1 ∧ q = SQ.stop true) ∨
      (ω = 2 ∧ (q = SQ.expand ∨ q = SQ.look ∨ q = SQ.stop b)) := by
  obtain ⟨h20, h21, h22⟩ := sharp_q2 b
  fin_cases ω
  · constructor
    · rintro ⟨m, hm, -⟩
      exact Or.inl ⟨rfl, by rw [← hm]; exact sharp_q0 b m⟩
    · rintro (⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact ⟨0, sharp_q0 b 0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · constructor
    · rintro ⟨m, hm, -⟩
      exact Or.inr (Or.inl ⟨rfl, by rw [← hm]; exact sharp_q1 b m⟩)
    · rintro (⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩)
      · exact absurd h (by decide)
      · exact ⟨0, sharp_q1 b 0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · exact absurd h (by decide)
  · constructor
    · rintro ⟨m, hm, hns⟩
      have hm2 : m ≤ 2 := by
        by_contra hlt
        exact hns 2 (by omega) (by
          show SQ.isStop (queryAt (sharpOracle b) (sharpAlg 2) 2)
          rw [h22]
          exact trivial)
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      interval_cases m
      · exact Or.inl (hm.symm.trans h20)
      · exact Or.inr (Or.inl (hm.symm.trans h21))
      · exact Or.inr (Or.inr (hm.symm.trans h22))
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl | rfl | rfl⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨0, h20, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · refine ⟨1, h21, fun k hk => ?_⟩
        interval_cases k
        show ¬ SQ.isStop (queryAt (sharpOracle b) (sharpAlg 2) 0)
        rw [h20]
        exact id
      · refine ⟨2, h22, fun k hk => ?_⟩
        interval_cases k
        · show ¬ SQ.isStop (queryAt (sharpOracle b) (sharpAlg 2) 0)
          rw [h20]
          exact id
        · show ¬ SQ.isStop (queryAt (sharpOracle b) (sharpAlg 2) 1)
          rw [h21]
          exact id

/-- The two completions satisfy the structural-boundary hypothesis of
`NewGrow.structural_boundary_hit` with boundary `B = {expand}`. -/
lemma sharp_hdiff (b b' : Bool) (past : List SQ) (q : SQ)
    (h : sharpOracle b past q ≠ sharpOracle b' past q) :
    SQ.isStop q ∨ ∃ c ∈ past, c = SQ.expand := by
  rcases q with _ | _ | c
  · exact absurd rfl h
  · by_cases hp : SQ.expand ∈ past
    · exact Or.inr ⟨_, hp, rfl⟩
    · exact absurd (by simp [sharpOracle, hp]) h
  · exact Or.inl trivial

/-- **Theorem `thm:joint-lower-bound`(a), sharpness of the factor `1 - 2δ`.**  On two
completions `ω_false`, `ω_true` differing only at a single expansion, the randomised policy
`sharpAlg` (skip the expansion with probability `2δ` and guess uniformly, otherwise expand
and report) is uniformly `δ`-correct with error exactly `δ`: on `ω_b` it fails to output `b`
with probability `δ`, and on the other completion it outputs `b` with probability `δ`.  It
selects the boundary query with probability exactly `1 - 2δ`, so the bound
`h_{ω'} ≥ 1 - 2δ` of `NewGrow.structural_boundary_hit` (whose hypotheses hold here:
`sharp_hdiff` and the first two equalities) is attained and the expected expansion cost is
`(1 - 2δ) c`.  With probability `δ` it outputs the correct answer without having expanded:
marginal `δ`-correctness does not imply pathwise structural certification. -/
theorem sharp_policy {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (b : Bool) :
    IsProbabilityMeasure (sharpP δ) ∧
    sharpP δ {ω | ¬ Issued SQ.isStop (sharpOracle b) (sharpAlg ω) (SQ.stop b)} =
      ENNReal.ofReal δ ∧
    sharpP δ {ω | Issued SQ.isStop (sharpOracle (!b)) (sharpAlg ω) (SQ.stop b)} =
      ENNReal.ofReal δ ∧
    sharpP δ {ω | ∃ c, c = SQ.expand ∧ Issued SQ.isStop (sharpOracle b) (sharpAlg ω) c} =
      ENNReal.ofReal (1 - 2 * δ) ∧
    (∀ c : ℝ, (sharpP δ {ω | ∃ q, q = SQ.expand ∧
      Issued SQ.isStop (sharpOracle b) (sharpAlg ω) q}).toReal * c = (1 - 2 * δ) * c) ∧
    sharpP δ {ω | Issued SQ.isStop (sharpOracle b) (sharpAlg ω) (SQ.stop b) ∧
      ¬ Issued SQ.isStop (sharpOracle b) (sharpAlg ω) SQ.expand} = ENNReal.ofReal δ := by
  have hexp : sharpP δ {ω | ∃ c, c = SQ.expand ∧
      Issued SQ.isStop (sharpOracle b) (sharpAlg ω) c} = ENNReal.ofReal (1 - 2 * δ) := by
    rw [sharpP_apply]
    simp [sharp_issued]
  refine ⟨sharpP_prob hδ0 hδ, ?_, ?_, hexp, ?_, ?_⟩
  · rw [sharpP_apply]
    cases b <;> simp [sharp_issued]
  · rw [sharpP_apply]
    cases b <;> simp [sharp_issued]
  · intro c
    rw [hexp, ENNReal.toReal_ofReal (by linarith)]
  · rw [sharpP_apply]
    cases b <;> simp [sharp_issued]

end Sharp

/-! ## `thm:joint-lower-bound`(b): the interleaved policy on the address-box family -/

section AddressBox

open MeasureTheory ProbabilityTheory

/-- Queries on the noisy address-box family with `M = 2^d` boxes: measure address bit `k`,
expand box `i`, read the content of an expanded box, or stop with an answer. -/
inductive ABQ (d : ℕ) : Type
  | measure (k : Fin d)
  | expand (i : Fin d → Bool)
  | read (i : Fin d → Bool)
  | stop (b : Bool)

/-- Stop queries. -/
def ABQ.isStop {d : ℕ} : ABQ d → Prop
  | ABQ.stop _ => True
  | _ => False

/-- Measurement queries. -/
def ABQ.isMeas {d : ℕ} : ABQ d → Prop
  | ABQ.measure _ => True
  | _ => False

/-- `0/1` encoding of a bit. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The address-box environment with active box (address) `j` and box contents `box`.  A
measurement of address bit `k` at round `t` returns `j_k + noise_t`; the content `b_i` of box
`i` can be read once box `i` has been expanded. -/
def abOracle {d : ℕ} (noise : ℕ → ℝ) (j : Fin d → Bool) (box : (Fin d → Bool) → Bool) :
    List (ABQ d) → ABQ d → ℝ := fun past q =>
  match q with
  | ABQ.measure k => bit (j k) + noise past.length
  | ABQ.read i => if ABQ.expand i ∈ past then bit (box i) else 0
  | _ => 0

/-- The address decoded from the replies: bit `k` is `1` iff the mean of the `n` replies of
rounds `kn, …, kn + n - 1` exceeds `1/2`. -/
def abDecode (d n : ℕ) (rs : List ℝ) : Fin d → Bool :=
  fun k => decide (1 / 2 < avgAt id n rs (k * n))

/-- **The interleaved policy**: measure each of the `d` address bits `n` times, decode the
address `ĵ`, expand the single box `ĵ`, read its content and stop with it. -/
def abAlg (d n : ℕ) (rs : List ℝ) : ABQ d :=
  if h : rs.length < n * d then ABQ.measure ⟨rs.length / n, Nat.div_lt_of_lt_mul h⟩
  else if rs.length = n * d then ABQ.expand (abDecode d n rs)
  else if rs.length = n * d + 1 then ABQ.read (abDecode d n rs)
  else ABQ.stop (decide ((1 / 2 : ℝ) < (rs[0]?).elim 0 id))

lemma abAlg_eq (d n : ℕ) (rs : List ℝ) :
    abAlg d n rs =
      if h : rs.length < n * d then ABQ.measure ⟨rs.length / n, Nat.div_lt_of_lt_mul h⟩
      else if rs.length = n * d then ABQ.expand (abDecode d n rs)
      else if rs.length = n * d + 1 then ABQ.read (abDecode d n rs)
      else ABQ.stop (decide ((1 / 2 : ℝ) < (rs[0]?).elim 0 id)) := rfl

variable {d : ℕ} (O : List (ABQ d) → ABQ d → ℝ) (n : ℕ)

/-- The address decoded by the policy, in terms of the replies of the measurement rounds. -/
def abHat (k : Fin d) : Bool :=
  decide (1 / 2 < (∑ i ∈ range n,
    O (run O (abAlg d n) (k * n + i)).1 (queryAt O (abAlg d n) (k * n + i))) / n)

lemma abDecode_run {m : ℕ} (hm : n * d ≤ m) :
    abDecode d n (run O (abAlg d n) m).2 = abHat O n := by
  funext k
  unfold abDecode abHat
  have hk : (k : ℕ) * n + n ≤ m := by
    have : ((k : ℕ) + 1) * n ≤ d * n := Nat.mul_le_mul_right n k.isLt
    nlinarith [this, Nat.mul_comm n d]
  rw [avgAt_run O (abAlg d n) id hk]
  rfl

lemma abAlg_meas {t : ℕ} (ht : t < n * d) :
    queryAt O (abAlg d n) t = ABQ.measure ⟨t / n, Nat.div_lt_of_lt_mul ht⟩ := by
  have hl := (run_length O (abAlg d n) t).1
  show abAlg d n (run O (abAlg d n) t).2 = _
  rw [abAlg_eq]
  rw [difp (by rw [hl]; exact ht)]
  simp [hl]

/-- **The schedule of the interleaved policy** (every oracle): `d·n` address measurements,
then one expansion (of the decoded box), one read of that box, and a stop at round
`dn + 2`.  So it makes exactly `d n` measurements and `1` expansion. -/
theorem abAlg_schedule :
    (∀ t, ∀ ht : t < n * d,
      queryAt O (abAlg d n) t = ABQ.measure ⟨t / n, Nat.div_lt_of_lt_mul ht⟩) ∧
    queryAt O (abAlg d n) (n * d) = ABQ.expand (abHat O n) ∧
    queryAt O (abAlg d n) (n * d + 1) = ABQ.read (abHat O n) ∧
    queryAt O (abAlg d n) (n * d + 2) = ABQ.stop (decide (1 / 2 <
      O (run O (abAlg d n) (n * d + 1)).1 (queryAt O (abAlg d n) (n * d + 1)))) ∧
    (∀ t < n * d + 2, ¬ ABQ.isStop (queryAt O (abAlg d n) t)) := by
  have hl := fun t => (run_length O (abAlg d n) t).1
  have hE : queryAt O (abAlg d n) (n * d) = ABQ.expand (abHat O n) := by
    show abAlg d n (run O (abAlg d n) (n * d)).2 = _
    rw [abAlg_eq]
    rw [difn (by rw [hl]; omega), ifp (hl _), abDecode_run O n le_rfl]
  have hR : queryAt O (abAlg d n) (n * d + 1) = ABQ.read (abHat O n) := by
    show abAlg d n (run O (abAlg d n) (n * d + 1)).2 = _
    rw [abAlg_eq]
    rw [difn (by rw [hl]; omega), ifn (by rw [hl]; omega), ifp (hl _),
      abDecode_run O n (by omega)]
  refine ⟨fun t ht => abAlg_meas O n ht, hE, hR, ?_, ?_⟩
  · show abAlg d n (run O (abAlg d n) (n * d + 2)).2 = _
    rw [abAlg_eq]
    rw [difn (by rw [hl]; omega), ifn (by rw [hl]; omega), ifn (by rw [hl]; omega)]
    have h := run_reply O (abAlg d n) (m := n * d + 2) (t := n * d + 1) (by omega)
    rw [show n * d + 2 - 1 - (n * d + 1) = 0 by omega] at h
    rw [h]
    rfl
  · intro t ht
    rcases Nat.lt_or_ge t (n * d) with h | h
    · rw [abAlg_meas O n h]
      exact id
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h', hE]
        exact id
      · have : t = n * d + 1 := by omega
        rw [this, hR]
        exact id

lemma bit_decide {b : Bool} {x : ℝ} (h : |x - bit b| < 1 / 2) : decide (1 / 2 < x) = b := by
  rw [abs_lt] at h
  cases b
  · simp only [bit, Bool.false_eq_true, ↓reduceIte] at h
    simp only [decide_eq_false_iff_not, not_lt]
    linarith
  · simp only [bit, ↓reduceIte] at h
    simp only [decide_eq_true_eq]
    linarith

/-- On the address-box environment the replies of the measurement rounds are
`j_k + noise`. -/
lemma abHat_eq (noise : ℕ → ℝ) (j : Fin d → Bool) (box : (Fin d → Bool) → Bool) (k : Fin d) :
    abHat (abOracle noise j box) n k =
      decide (1 / 2 < (∑ i ∈ range n, (bit (j k) + noise (k * n + i))) / n) := by
  unfold abHat
  congr 2
  congr 1
  refine sum_congr rfl (fun i hi => ?_)
  have hi' := mem_range.mp hi
  have hlt : (k : ℕ) * n + i < n * d := by
    have : ((k : ℕ) + 1) * n ≤ d * n := Nat.mul_le_mul_right n k.isLt
    nlinarith [this, Nat.mul_comm n d]
  rw [abAlg_meas _ n hlt]
  have hdiv : ((k : ℕ) * n + i) / n = k :=
    Nat.div_eq_of_lt_le (by omega) (by nlinarith)
  simp only [abOracle, hdiv, Fin.eta]
  rw [(run_length _ _ _).2]

/-- If the address is decoded correctly, the policy expands the active box only, reads it,
and stops with its content. -/
lemma ab_correct_of_decode (noise : ℕ → ℝ) (j : Fin d → Bool) (box : (Fin d → Bool) → Bool)
    (hdec : abHat (abOracle noise j box) n = j) :
    Issued ABQ.isStop (abOracle noise j box) (abAlg d n) (ABQ.stop (box j)) ∧
    queryAt (abOracle noise j box) (abAlg d n) (n * d) = ABQ.expand j ∧
    ∀ i, Issued ABQ.isStop (abOracle noise j box) (abAlg d n) (ABQ.expand i) → i = j := by
  obtain ⟨hM, hE, hR, hS, hns⟩ := abAlg_schedule (abOracle noise j box) n
  rw [hdec] at hE hR
  have hpast : ABQ.expand j ∈ (run (abOracle noise j box) (abAlg d n) (n * d + 1)).1 :=
    (mem_past _ _ _ _).mpr ⟨n * d, by omega, hE⟩
  have hreply : abOracle noise j box (run (abOracle noise j box) (abAlg d n) (n * d + 1)).1
      (queryAt (abOracle noise j box) (abAlg d n) (n * d + 1)) = bit (box j) := by
    rw [hR]
    simp only [abOracle, hpast, ↓reduceIte]
  rw [hreply] at hS
  have hbit : decide (1 / 2 < bit (box j)) = box j := bit_decide (by simp)
  rw [hbit] at hS
  refine ⟨⟨n * d + 2, hS, hns⟩, hE, ?_⟩
  rintro i ⟨m, hm, hnsm⟩
  have hm2 : m ≤ n * d + 2 := by
    by_contra hlt
    exact hnsm (n * d + 2) (by omega) (by rw [hS]; exact trivial)
  rcases Nat.lt_or_ge m (n * d) with h | h
  · rw [hM m h] at hm
    exact absurd hm (by simp)
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [← h', hE] at hm
      exact (ABQ.expand.inj hm).symm
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h') with h'' | h''
      · rw [← h'', hR] at hm
        exact absurd hm (by simp)
      · have : m = n * d + 2 := by omega
        rw [this, hS] at hm
        exact absurd hm (by simp)

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Theorem `thm:joint-lower-bound`(b): the interleaved upper bound on the address-box
family.**  On the instance with address `j` and box contents `box`, with i.i.d. `N(0, σ²)`
measurement noise (`v = σ²`), the interleaved policy `abAlg` uses `d·n` measurements and one
expansion (`abAlg_schedule`), and with probability at least `1 - 2 d exp(-n / (8σ²)) ≥ 1 - δ`
it expands exactly the active box `j` and stops with its content `b_j`: a structurally
certified answer.  By `address_budget`, `n = max(1, ⌈8σ² log(2d/δ)⌉)` suffices, i.e.
`d n = O(d log(d/δ))` measurements and `1` expansion, against `M (1 - 2δ) = 2^d (1 - 2δ)`
expected expansions for discovery-first policies (`NewGrow.address_box_discovery_first`). -/
theorem address_box_interleaved (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ)
    {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : 2 * d * Real.exp (-(n * (1 / 2 : ℝ) ^ 2 / (2 * v))) ≤ δ)
    (j : Fin d → Bool) (box : (Fin d → Bool) → Bool) :
    P.real {ω | ¬ (Issued ABQ.isStop (abOracle (fun t => ξ t ω) j box) (abAlg d n)
          (ABQ.stop (box j)) ∧
        queryAt (abOracle (fun t => ξ t ω) j box) (abAlg d n) (n * d) = ABQ.expand j ∧
        ∀ i, Issued ABQ.isStop (abOracle (fun t => ξ t ω) j box) (abAlg d n)
          (ABQ.expand i) → i = j)} ≤ δ := by
  have htail : ∀ k : Fin d, P.real {ω | (1 / 2 : ℝ) ≤
      |(∑ i ∈ range n, (bit (j k) + ξ (k * n + i) ω)) / n - bit (j k)|} ≤
      2 * Real.exp (-(n * (1 / 2 : ℝ) ^ 2 / (2 * v))) := by
    intro k
    have hindk : iIndepFun (fun i ω => bit (j k) + ξ (k * n + i) ω) P :=
      (hind.precomp (g := fun i : ℕ => (k : ℕ) * n + i) (fun a b h => by simpa using h)).comp
        (fun _ x => bit (j k) + x) (fun _ => measurable_const_add _)
    have hlawk : ∀ i, HasLaw (fun ω => bit (j k) + ξ (k * n + i) ω)
        (gaussianReal (bit (j k)) v) P := by
      intro i
      have h := gaussianReal_const_add (hlaw (k * n + i)) (bit (j k))
      rwa [zero_add] at h
    exact gaussian_mean_tail hv hindk hlawk hn (by norm_num)
  have hsub : {ω | ¬ (Issued ABQ.isStop (abOracle (fun t => ξ t ω) j box) (abAlg d n)
          (ABQ.stop (box j)) ∧
        queryAt (abOracle (fun t => ξ t ω) j box) (abAlg d n) (n * d) = ABQ.expand j ∧
        ∀ i, Issued ABQ.isStop (abOracle (fun t => ξ t ω) j box) (abAlg d n)
          (ABQ.expand i) → i = j)} ⊆
      ⋃ k ∈ (univ : Finset (Fin d)), {ω | (1 / 2 : ℝ) ≤
        |(∑ i ∈ range n, (bit (j k) + ξ (k * n + i) ω)) / n - bit (j k)|} := by
    intro ω hω
    by_contra hcon
    refine hω (ab_correct_of_decode n (fun t => ξ t ω) j box ?_)
    funext k
    rw [abHat_eq]
    refine bit_decide ?_
    by_contra hk
    exact hcon (Set.mem_biUnion (mem_univ k) (not_lt.mp hk))
  calc P.real _ ≤ P.real (⋃ k ∈ (univ : Finset (Fin d)), {ω | (1 / 2 : ℝ) ≤
        |(∑ i ∈ range n, (bit (j k) + ξ (k * n + i) ω)) / n - bit (j k)|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ (univ : Finset (Fin d)), P.real {ω | (1 / 2 : ℝ) ≤
        |(∑ i ∈ range n, (bit (j k) + ξ (k * n + i) ω)) / n - bit (j k)|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ (univ : Finset (Fin d)), 2 * Real.exp (-(n * (1 / 2 : ℝ) ^ 2 / (2 * v))) :=
        sum_le_sum (fun k _ => htail k)
    _ = 2 * d * Real.exp (-(n * (1 / 2 : ℝ) ^ 2 / (2 * v))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ δ := hδ

/-- **Explicit budget for the interleaved policy.**  With
`n = max(1, ⌈8σ² log(2d/δ)⌉)` the requirement of `address_box_interleaved` holds and the
number of measurements is `d n ≤ d (2 + 8σ² log(2d/δ)) = O(d log(d/δ))`. -/
theorem address_budget {d : ℕ} (hd : 1 ≤ d) {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    2 * d * Real.exp (-((max 1 ⌈8 * v * Real.log (2 * d / δ)⌉₊ : ℕ) * (1 / 2 : ℝ) ^ 2 /
      (2 * v))) ≤ δ ∧
    ((d * max 1 ⌈8 * v * Real.log (2 * d / δ)⌉₊ : ℕ) : ℝ) ≤
      d * (2 + 8 * v * Real.log (2 * d / δ)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (2 * d / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hx : 0 ≤ 8 * v * Real.log (2 * d / δ) := by positivity
  have hn : 8 * v * Real.log (2 * d / δ) ≤ (max 1 ⌈8 * v * Real.log (2 * d / δ)⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  constructor
  · have h1 : Real.log (2 * d / δ) ≤
        (max 1 ⌈8 * v * Real.log (2 * d / δ)⌉₊ : ℕ) * (1 / 2 : ℝ) ^ 2 / (2 * v) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h2 := Real.exp_le_exp.mpr (neg_le_neg h1)
    have h3 : Real.exp (-Real.log (2 * d / δ)) = δ / (2 * d) := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    rw [h3] at h2
    calc 2 * d * Real.exp (-((max 1 ⌈8 * v * Real.log (2 * d / δ)⌉₊ : ℕ) * (1 / 2 : ℝ) ^ 2 /
          (2 * v))) ≤ 2 * d * (δ / (2 * d)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ := by field_simp
  · have h1 : ((max 1 ⌈8 * v * Real.log (2 * d / δ)⌉₊ : ℕ) : ℝ) ≤
        1 + (⌈8 * v * Real.log (2 * d / δ)⌉₊ : ℝ) := by
      have : max 1 ⌈8 * v * Real.log (2 * d / δ)⌉₊ ≤
          1 + ⌈8 * v * Real.log (2 * d / δ)⌉₊ := by omega
      exact_mod_cast this
    have h2 := (Nat.ceil_lt_add_one hx).le
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The family used for the upper bound is the family of the lower bound.**  With
`O j` the all-zero instance with address `j` and `O' i` the instance with address `i` and box
`i` flipped, the hypotheses `haddr` (the address only affects measurement replies) and
`hflip` (flipping box `i` only affects replies after box `i` has been expanded) of
`NewGrow.address_box_discovery_first` hold. -/
theorem addressBox_family {d : ℕ} (noise : ℕ → ℝ) :
    (∀ (i j : Fin d → Bool) past q, ¬ ABQ.isMeas q →
      abOracle noise i (fun _ => false) past q = abOracle noise j (fun _ => false) past q) ∧
    (∀ (i : Fin d → Bool) past q,
      abOracle noise i (fun _ => false) past q ≠
        abOracle noise i (fun i' => decide (i' = i)) past q →
      ∃ b ∈ past, b = ABQ.expand i) := by
  constructor
  · intro i j past q hq
    rcases q with k | i' | i' | b
    · exact absurd trivial hq
    · rfl
    · rfl
    · rfl
  · intro i past q hne
    rcases q with k | i' | i' | b
    · exact absurd rfl hne
    · exact absurd rfl hne
    · by_cases hp : ABQ.expand i' ∈ past
      · by_cases hi : i' = i
        · exact ⟨_, hp, by rw [hi]⟩
        · exact absurd (by simp [abOracle, hp, hi, bit]) hne
      · exact absurd (by simp [abOracle, hp]) hne
    · exact absurd rfl hne

end AddressBox

/-! ## Algorithm Growing CD-Joint as a formal object
(`alg:growing-cd-joint`, `thm:growing-separation`, `thm:growing-finite-sample`)

**Formalisation choices** (the pseudo-code leaves "cooldown", the safeguarded contrast and
`y^opt` undefined; they are fixed here as the proof of `thm:growing-finite-sample` uses them).

* State: a prefix-DAG `P` and the number `k` of measurements made so far.  The statistics are
  indexed by `k`: `V_k = λI + ∑_{s<k} φ(x_s)φ(x_s)ᵀ` (`NewGrow`'s `design`; so `Σ_k = V_k⁻¹`),
  estimate `mhat k`, radius `β k`.  Expansions do not change them.
* Anchors and slacks `xopt k v`, `sopt k v` are data (they depend on the statistics).
* `D̂(v, T(a))` is the value of the split-envelope program at a minimiser: the algorithm
  carries a *dual table* `pst a v ∈ Δ(T(a))` minimising the objective (`DualTable`; it exists,
  `exists_dualTable`).  `R̂(a) ≤ ε` is `Certified` (`T(a) ≠ ∅` and every outside `D̂ ≤ ε`,
  see `certified_iff_Rhat`).
* **`y^opt` and the optimistic root.**  `y^opt` is a sink of the prefix maximising the
  optimistic node value `φ_v^optᵀm + β‖φ_v^opt‖_{V⁻¹} + s_opt(v) + ξ̄(v)` over all sinks, and
  the optimistic root `b_t` is a root action from which `y^opt` is reachable (`Optimistic`).
* **Cooldown.**  None: the safeguard is eager, as the hypothesis of
  `thm:growing-finite-sample` requires.  Rule 1 fires iff `y^opt` is a frontier node and
  either `T(b_t) = ∅` or the active dual mean exceeds `ε/2`; it expands `y^opt` (one
  expansion per loop iteration; iterating gives the "optimistic child path").
* **Safeguarded contrast.**  `g_t = g_t^dual = φ_{v_t}^opt - φ_{p_t^*}` if
  `g_t^dualᵀ m_t ≤ ε/2`, and `g_t = φ_{v_t}^opt - φ(y_t^opt)` otherwise (`contrast`).
* Rule 2 has no expansion budget (with a finite budget the step `s_opt ≤ η w_stat` of the
  proof fails once the budget is exhausted).
* Ties in the `argmax` choices are resolved arbitrarily: the algorithm is a transition
  relation `GStep`, and the theorems hold for every run.
-/

section GrowingCDJoint

open Matrix

variable {V A : Type*} [Fintype V] {G : Implicit V A}
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma Prefix.sink_of_mem_O {P : Prefix G} {a : A} {v : V} (hv : v ∈ P.O a) : P.sink v := by
  have : P.sink v ∧ ¬ P.reach a v := by simpa [Prefix.O] using hv
  exact this.1

lemma Prefix.Ta_subset_T (P : Prefix G) (a : A) : P.Ta a ⊆ P.T := by
  intro y hy
  simp only [Prefix.Ta, Prefix.T, mem_filter, mem_univ, true_and] at hy ⊢
  exact ⟨hy.1, hy.2.1⟩

/-- The data on which Growing CD-Joint runs: features, envelopes, residual ceilings, ridge
parameter, query costs, tolerance `ε`, balance `η`; the query sequence `x` and the statistics
after `k` measurements (estimate `mhat k`, radius `β k`); anchors and structural slacks. -/
structure GData (G : Implicit V A) (n : Type*) where
  φ : V → n → ℝ
  Φ : V → Set (n → ℝ)
  ξ : V → ℝ
  lam : ℝ
  cost : V → ℝ
  ε : ℝ
  η : ℝ
  x : ℕ → V
  mhat : ℕ → n → ℝ
  β : ℕ → ℝ
  xopt : ℕ → V → n → ℝ
  sopt : ℕ → V → ℝ

/-- `p ∈ Δ(T_t(a))`. -/
def Feas (P : Prefix G) (a : A) (p : V → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ ∑ y ∈ P.Ta a, p y = 1

namespace GData

variable (D : GData G n) (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ)

/-- `V_k`, the design matrix after `k` measurements. -/
def Vm : Matrix n n ℝ := design D.lam D.φ D.x k

/-- The inside mixture feature `φ_p`. -/
def mix (a : A) (p : V → ℝ) : n → ℝ := ∑ y ∈ P.Ta a, p y • D.φ y

/-- The objective of `eq:growing-split-socp` (without the slack):
`(φ_v^opt - φ_p)ᵀm + β‖φ_v^opt - φ_p‖_{V⁻¹} + ξ̄(v) + ∑ p_y ξ̄(y)`. -/
def obj (a : A) (v : V) (p : V → ℝ) : ℝ :=
  (D.xopt k v - D.mix P a p) ⬝ᵥ D.mhat k +
    D.β k * Real.sqrt (qinv (D.Vm k) (D.xopt k v - D.mix P a p)) + D.ξ v +
    ∑ y ∈ P.Ta a, p y * D.ξ y

/-- The dual table: for every root `a` with `T(a) ≠ ∅` and every outside sink `v`, a
minimiser `pst a v ∈ Δ(T(a))` of the split-envelope objective. -/
def DualTable : Prop :=
  ∀ a, ∀ v ∈ P.O a, (P.Ta a).Nonempty →
    Feas P a (pst a v) ∧ ∀ q, Feas P a q → D.obj P k a v (pst a v) ≤ D.obj P k a v q

/-- `D̂_t^grow(v, T_t(a))`. -/
def Dhat (a : A) (v : V) : ℝ := D.obj P k a v (pst a v) + D.sopt k v

/-- `R̂_t^grow(a) ≤ ε` (with `R̂ = +∞` when `T_t(a) = ∅`). -/
def Certified (a : A) : Prop := (P.Ta a).Nonempty ∧ ∀ v ∈ P.O a, D.Dhat P k pst a v ≤ D.ε

/-- The optimistic node value. -/
def OV (v : V) : ℝ :=
  D.xopt k v ⬝ᵥ D.mhat k + D.β k * Real.sqrt (qinv (D.Vm k) (D.xopt k v)) + D.sopt k v + D.ξ v

/-- `y^opt` is an optimistic sink and `b` an optimistic root (one reaching `y^opt`). -/
def Optimistic (b : A) (yopt : V) : Prop :=
  P.sink yopt ∧ P.reach b yopt ∧ ∀ v, P.sink v → D.OV k v ≤ D.OV k yopt

/-- `v_t` is an active outside challenger of `b`. -/
def Active (b : A) (vt : V) : Prop :=
  vt ∈ P.O b ∧ ∀ v ∈ P.O b, D.Dhat P k pst b v ≤ D.Dhat P k pst b vt

/-- The dual contrast `g^dual = φ_{v_t}^opt - φ_{p*}`. -/
def gdual (b : A) (vt : V) : n → ℝ := D.xopt k vt - D.mix P b (pst b vt)

/-- The statistical width `w_stat(v_t) = β‖g^dual‖_{V⁻¹}`. -/
def wstat (b : A) (vt : V) : ℝ := D.β k * Real.sqrt (qinv (D.Vm k) (D.gdual P k pst b vt))

/-- The safeguarded contrast `g_t`. -/
def contrast (b : A) (yopt vt : V) : n → ℝ :=
  if D.gdual P k pst b vt ⬝ᵥ D.mhat k ≤ D.ε / 2 then D.gdual P k pst b vt
  else D.xopt k vt - D.φ yopt

/-- The guard of **Rule 1** (inside witness refresh, eager safeguard). -/
structure Rule1 (b : A) (yopt : V) : Prop where
  table : D.DualTable P k pst
  notCert : ∀ a, ¬ D.Certified P k pst a
  opt : D.Optimistic P k b yopt
  frontier : yopt ∉ G.term
  trigger : ¬ (P.Ta b).Nonempty ∨
    ∃ vt, D.Active P k pst b vt ∧ D.ε / 2 < D.gdual P k pst b vt ⬝ᵥ D.mhat k

/-- The guard of **Rule 2** (Measure-vs-Expand `η`-balance): Rule 1 does not fire, the active
challenger is a frontier node and `s_opt(v_t) > η w_stat(v_t)`. -/
structure Rule2 (b : A) (yopt vt : V) : Prop where
  table : D.DualTable P k pst
  notCert : ∀ a, ¬ D.Certified P k pst a
  opt : D.Optimistic P k b yopt
  inside : (P.Ta b).Nonempty
  active : D.Active P k pst b vt
  rule1_off : ¬ (yopt ∉ G.term ∧ D.ε / 2 < D.gdual P k pst b vt ⬝ᵥ D.mhat k)
  frontier : vt ∉ G.term
  trigger : D.η * D.wstat P k pst b vt < D.sopt k vt

/-- The guard of **Rule 3** (contrast-directed measurement): the loop continues, Rules 1 and
2 do not fire, and the query `x_k` maximises the CD score of the safeguarded contrast over
the materialised terminals `T_t`. -/
structure MeasConfig (b : A) (yopt vt : V) : Prop where
  table : D.DualTable P k pst
  notCert : ∀ a, ¬ D.Certified P k pst a
  opt : D.Optimistic P k b yopt
  inside : (P.Ta b).Nonempty
  active : D.Active P k pst b vt
  rule1_off : ¬ (yopt ∉ G.term ∧ D.ε / 2 < D.gdual P k pst b vt ⬝ᵥ D.mhat k)
  rule2_off : ¬ (vt ∉ G.term ∧ D.η * D.wstat P k pst b vt < D.sopt k vt)
  query_mem : D.x k ∈ P.T
  query_max : ∀ y ∈ P.T,
    cdScore (D.Vm k) D.φ D.cost (D.contrast P k pst b yopt vt) y ≤
      cdScore (D.Vm k) D.φ D.cost (D.contrast P k pst b yopt vt) (D.x k)

end GData

/-- A state of Growing CD-Joint: the prefix-DAG and the number of measurements so far. -/
structure GSt (G : Implicit V A) where
  P : Prefix G
  k : ℕ

/-- **One loop iteration of Algorithm Growing CD-Joint** that does not return: an expansion
by Rule 1, an expansion by Rule 2, or a measurement by Rule 3. -/
inductive GStep (D : GData G n) : GSt G → GSt G → Prop
  | rule1 {P : Prefix G} {k : ℕ} {pst : A → V → V → ℝ} {b : A} {yopt : V}
      (h : D.Rule1 P k pst b yopt) :
      GStep D ⟨P, k⟩ ⟨P.expand yopt h.opt.1 h.frontier, k⟩
  | rule2 {P : Prefix G} {k : ℕ} {pst : A → V → V → ℝ} {b : A} {yopt vt : V}
      (h : D.Rule2 P k pst b yopt vt) :
      GStep D ⟨P, k⟩ ⟨P.expand vt (Prefix.sink_of_mem_O h.active.1) h.frontier, k⟩
  | rule3 {P : Prefix G} {k : ℕ} {pst : A → V → V → ℝ} {b : A} {yopt vt : V}
      (h : D.MeasConfig P k pst b yopt vt) :
      GStep D ⟨P, k⟩ ⟨P, k + 1⟩

/-- **Every measurement of a run is a Rule-3 step.**  Along any run of the algorithm, the
measurement count is nondecreasing, and for every measurement index `k` passed by the run
there is a reachable configuration at which Rule 3 fired with count `k`. -/
theorem GStep.meas_invariant {D : GData G n} {s0 s : GSt G}
    (h : Relation.ReflTransGen (GStep D) s0 s) :
    s0.k ≤ s.k ∧ ∀ k, s0.k ≤ k → k < s.k → ∃ P pst b yopt vt,
      Relation.ReflTransGen (GStep D) s0 ⟨P, k⟩ ∧ D.MeasConfig P k pst b yopt vt := by
  induction h with
  | refl => exact ⟨le_rfl, fun k h1 h2 => absurd h2 (not_lt.mpr h1)⟩
  | tail hab hbc ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases hbc with
    | rule1 h => exact ⟨ih1, ih2⟩
    | rule2 h => exact ⟨ih1, ih2⟩
    | @rule3 P k pst b yopt vt h =>
      refine ⟨Nat.le_succ_of_le ih1, fun k' h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact ih2 k' h1 h3
      · subst h3
        exact ⟨P, pst, b, yopt, vt, hab, h⟩

namespace GData

variable {D : GData G n} {P : Prefix G} {k : ℕ} {pst : A → V → V → ℝ}

lemma feas_single {a : A} {y0 : V} (h : y0 ∈ P.Ta a) :
    Feas P a (fun y => if y = y0 then (1 : ℝ) else 0) :=
  ⟨fun y => by
    show (0 : ℝ) ≤ if y = y0 then 1 else 0
    split_ifs <;> norm_num, by simp [h]⟩

lemma mix_single (D : GData G n) {a : A} {y0 : V} (h : y0 ∈ P.Ta a) :
    D.mix P a (fun y => if y = y0 then (1 : ℝ) else 0) = D.φ y0 := by
  simp [GData.mix, ite_smul, h]

lemma obj_real (hξ : ∀ v, D.ξ v = 0) (a : A) (v : V) (p : V → ℝ) :
    D.obj P k a v p = (D.xopt k v - D.mix P a p) ⬝ᵥ D.mhat k +
      D.β k * Real.sqrt (qinv (D.Vm k) (D.xopt k v - D.mix P a p)) := by
  simp [GData.obj, hξ]

/-- `R̂_t^grow(a) = [max_v D̂(v, T(a))]_+ ≤ ε` is `Certified` (for `ε ≥ 0`). -/
theorem certified_iff_Rhat (D : GData G n) (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ)
    (a : A) (hO : (P.O a).Nonempty) (hε : 0 ≤ D.ε) :
    D.Certified P k pst a ↔
      (P.Ta a).Nonempty ∧ max 0 ((P.O a).sup' hO (D.Dhat P k pst a)) ≤ D.ε := by
  unfold GData.Certified
  rw [max_le_iff, Finset.sup'_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, hε, h2⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

variable {b : A} {yopt vt : V}

/-- While the loop continues, the active challenger has `D̂ > ε`. -/
lemma dhat_gt_of_active (hnc : ¬ D.Certified P k pst b) (hin : (P.Ta b).Nonempty)
    (hact : D.Active P k pst b vt) : D.ε < D.Dhat P k pst b vt := by
  by_contra hc
  exact hnc ⟨hin, fun v hv => (hact.2 v hv).trans (not_lt.mp hc)⟩

/-- On a measurement step where the safeguard is active, `y^opt ∈ T_t(b_t)`. -/
lemma MeasConfig.yopt_mem (h : D.MeasConfig P k pst b yopt vt)
    (hgt : ¬ D.gdual P k pst b vt ⬝ᵥ D.mhat k ≤ D.ε / 2) :
    yopt ∈ G.term ∧ yopt ∈ P.Ta b := by
  have ht : yopt ∈ G.term := by
    by_contra hnt
    exact h.rule1_off ⟨hnt, not_le.mp hgt⟩
  refine ⟨ht, ?_⟩
  simp only [Prefix.Ta, mem_filter, mem_univ, true_and]
  exact ⟨h.opt.1, ht, h.opt.2.1⟩

/-- The safeguarded contrast is the active anchor minus an inside mixture, and that mixture
is feasible for the split-envelope program. -/
lemma MeasConfig.contrast_eq (h : D.MeasConfig P k pst b yopt vt) :
    ∃ p, Feas P b p ∧ D.contrast P k pst b yopt vt = D.xopt k vt - D.mix P b p ∧
      D.obj P k b vt (pst b vt) ≤ D.obj P k b vt p := by
  have htab := h.table b vt h.active.1 h.inside
  by_cases hc : D.gdual P k pst b vt ⬝ᵥ D.mhat k ≤ D.ε / 2
  · exact ⟨pst b vt, htab.1, by rw [GData.contrast, ifp hc]; rfl, le_rfl⟩
  · have hy := (h.yopt_mem hc).2
    refine ⟨_, feas_single hy, ?_, htab.2 _ (feas_single hy)⟩
    rw [mix_single D hy, GData.contrast, ifn hc]

/-- **`hD` of `NewGrow.growing_cost`, derived**: at a measurement step (realizable model) the
certificate value at the safeguarded contrast exceeds `ε`. -/
theorem MeasConfig.hD (h : D.MeasConfig P k pst b yopt vt) (hξ : ∀ v, D.ξ v = 0) :
    D.ε < D.contrast P k pst b yopt vt ⬝ᵥ D.mhat k +
      D.β k * Real.sqrt (qinv (D.Vm k) (D.contrast P k pst b yopt vt)) + D.sopt k vt := by
  have hgt := dhat_gt_of_active (h.notCert b) h.inside h.active
  obtain ⟨p, -, hp, hle⟩ := h.contrast_eq
  rw [hp, ← obj_real hξ b vt p]
  unfold GData.Dhat at hgt
  linarith

/-- **`hcase` of `NewGrow.growing_cost`, derived.**  Either the estimated advantage is at most
`ε/2` and Rule 2 did not fire (`s_opt ≤ η w_stat`; `s_opt = 0` on terminals), or the contrast
is `φ_{v_t}^opt - φ(y^opt)` with `y^opt` an optimistic inside terminal. -/
theorem MeasConfig.hcase (h : D.MeasConfig P k pst b yopt vt) (hξ : ∀ v, D.ξ v = 0)
    (hterm : ∀ k z, z ∈ G.term → D.xopt k z = D.φ z ∧ D.sopt k z = 0)
    (hβ : 0 ≤ D.β k) (hη : 0 ≤ D.η) :
    (D.contrast P k pst b yopt vt ⬝ᵥ D.mhat k ≤ D.ε / 2 ∧
      D.sopt k vt ≤ D.η * (D.β k *
        Real.sqrt (qinv (D.Vm k) (D.contrast P k pst b yopt vt)))) ∨
    ∃ fz fy : n → ℝ, D.contrast P k pst b yopt vt = fz - fy ∧
      fz ⬝ᵥ D.mhat k + D.β k * Real.sqrt (qinv (D.Vm k) fz) + D.sopt k vt ≤
        fy ⬝ᵥ D.mhat k + D.β k * Real.sqrt (qinv (D.Vm k) fy) := by
  by_cases hc : D.gdual P k pst b vt ⬝ᵥ D.mhat k ≤ D.ε / 2
  · left
    have e : D.contrast P k pst b yopt vt = D.gdual P k pst b vt := by
      rw [GData.contrast, ifp hc]
    rw [e]
    refine ⟨hc, ?_⟩
    by_cases hvt : vt ∈ G.term
    · rw [(hterm k vt hvt).2]
      exact mul_nonneg hη (mul_nonneg hβ (Real.sqrt_nonneg _))
    · by_contra hlt
      exact h.rule2_off ⟨hvt, not_le.mp hlt⟩
  · right
    obtain ⟨ht, -⟩ := h.yopt_mem hc
    refine ⟨D.xopt k vt, D.φ yopt, by rw [GData.contrast, ifn hc], ?_⟩
    have hov := h.opt.2.2 vt (Prefix.sink_of_mem_O h.active.1)
    unfold GData.OV at hov
    rw [(hterm k yopt ht).1, (hterm k yopt ht).2, hξ, hξ] at hov
    linarith

/-- **`hdict` of `NewGrow.growing_cost`**: if the active anchor lies in the `κ_T`-scaled
symmetric hull of the materialised terminals (the hypothesis of
`thm:growing-finite-sample`(a)), the safeguarded contrast is that combination minus a
probability mixture of materialised terminal features (derived). -/
theorem MeasConfig.hdict (h : D.MeasConfig P k pst b yopt vt) {κT : ℝ}
    (hhull : ∃ α : V → ℝ, D.xopt k vt = ∑ y ∈ P.T, α y • D.φ y ∧ ∑ y ∈ P.T, |α y| ≤ κT) :
    ∃ α q : V → ℝ,
      D.contrast P k pst b yopt vt = ∑ y ∈ P.T, α y • D.φ y - ∑ y ∈ P.T, q y • D.φ y ∧
      ∑ y ∈ P.T, |α y| ≤ κT ∧ (∀ y, 0 ≤ q y) ∧ ∑ y ∈ P.T, q y = 1 := by
  obtain ⟨α, hα, hα1⟩ := hhull
  obtain ⟨p, hp, hc, -⟩ := h.contrast_eq
  have hsub : P.T ∩ P.Ta b = P.Ta b := Finset.inter_eq_right.mpr (Prefix.Ta_subset_T P b)
  refine ⟨α, fun y => if y ∈ P.Ta b then p y else 0, ?_, hα1, ?_, ?_⟩
  · rw [hc, hα]
    congr 1
    unfold GData.mix
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, hsub]
  · intro y
    show (0 : ℝ) ≤ if y ∈ P.Ta b then p y else 0
    split_ifs
    · exact hp.1 y
    · exact le_rfl
  · rw [Finset.sum_ite_mem, hsub]
    exact hp.2

end GData

/-- The split-envelope program attains its minimum over `Δ(T_t(a))`. -/
lemma GData.exists_min (D : GData G n) (P : Prefix G) (k : ℕ) (a : A) (v : V)
    (hT : (P.Ta a).Nonempty) :
    ∃ p, Feas P a p ∧ ∀ q, Feas P a q → D.obj P k a v p ≤ D.obj P k a v q := by
  set K : Set (V → ℝ) := {p | (∀ y, 0 ≤ p y ∧ p y ≤ 1) ∧ (∀ y, y ∉ P.Ta a → p y = 0) ∧
    ∑ y ∈ P.Ta a, p y = 1} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)) ?_ ?_
    · have e : K = (⋂ y, {p : V → ℝ | 0 ≤ p y ∧ p y ≤ 1}) ∩
          (⋂ y, {p : V → ℝ | y ∉ P.Ta a → p y = 0}) ∩ {p | ∑ y ∈ P.Ta a, p y = 1} := by
        ext p
        simp [hK, and_assoc]
      rw [e]
      refine ((isClosed_iInter fun y => ?_).inter (isClosed_iInter fun y => ?_)).inter ?_
      · exact (isClosed_le continuous_const (continuous_apply y)).inter
          (isClosed_le (continuous_apply y) continuous_const)
      · by_cases hy : y ∈ P.Ta a
        · simp [hy]
        · simpa [hy] using isClosed_eq (continuous_apply y) continuous_const
      · exact isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y)
          continuous_const
    · intro p hp
      exact ⟨fun y => (hp.1 y).1, fun y => (hp.1 y).2⟩
  have hcont : Continuous (fun p : V → ℝ => D.obj P k a v p) := by
    have hmix : Continuous (fun p : V → ℝ => D.xopt k v - D.mix P a p) := by
      unfold GData.mix
      exact continuous_const.sub (continuous_finsetSum _ fun y _ =>
        (continuous_apply y).smul continuous_const)
    unfold GData.obj qinv
    exact (((hmix.dotProduct continuous_const).add (continuous_const.mul
      (Real.continuous_sqrt.comp (hmix.dotProduct
        (Continuous.matrix_mulVec continuous_const hmix))))).add continuous_const).add
      (continuous_finsetSum _ fun y _ => (continuous_apply y).mul continuous_const)
  obtain ⟨y0, hy0⟩ := hT
  have hne : K.Nonempty := by
    refine ⟨fun y => if y = y0 then 1 else 0, fun y => ?_, fun y hy => ?_, by simp [hy0]⟩
    · show (0 : ℝ) ≤ (if y = y0 then 1 else 0) ∧ (if y = y0 then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · show (if y = y0 then (1 : ℝ) else 0) = 0
      rw [ifn]
      rintro rfl
      exact hy hy0
  obtain ⟨p, hpK, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
  refine ⟨p, ⟨fun y => (hpK.1 y).1, hpK.2.2⟩, fun q hq => ?_⟩
  have hqK : (fun y => if y ∈ P.Ta a then q y else 0) ∈ K := by
    refine ⟨fun y => ?_, fun y hy => ?_, ?_⟩
    · show (0 : ℝ) ≤ (if y ∈ P.Ta a then q y else 0) ∧ (if y ∈ P.Ta a then q y else 0) ≤ 1
      split_ifs with hy
      · refine ⟨hq.1 y, ?_⟩
        rw [← hq.2]
        exact Finset.single_le_sum (fun i _ => hq.1 i) hy
      · norm_num
    · show (if y ∈ P.Ta a then q y else 0) = 0
      rw [ifn hy]
    · rw [← hq.2]
      exact Finset.sum_congr rfl (fun y hy => ifp hy)
  have hobj : D.obj P k a v (fun y => if y ∈ P.Ta a then q y else 0) = D.obj P k a v q := by
    have e1 : D.mix P a (fun y => if y ∈ P.Ta a then q y else 0) = D.mix P a q := by
      unfold GData.mix
      exact Finset.sum_congr rfl (fun y hy => by
        show (if y ∈ P.Ta a then q y else 0) • D.φ y = q y • D.φ y
        rw [ifp hy])
    have e2 : ∑ y ∈ P.Ta a, (if y ∈ P.Ta a then q y else 0) * D.ξ y =
        ∑ y ∈ P.Ta a, q y * D.ξ y :=
      Finset.sum_congr rfl (fun y hy => by rw [ifp hy])
    unfold GData.obj
    rw [e1, e2]
  rw [isMinOn_iff] at hmin
  exact (hmin _ hqK).trans_eq hobj

/-- **The dual table of the algorithm exists** at every state: the split-envelope program is
solvable, so the guards of the rules are satisfiable as far as the table is concerned. -/
theorem GData.exists_dualTable (D : GData G n) (P : Prefix G) (k : ℕ) :
    ∃ pst : A → V → V → ℝ, D.DualTable P k pst := by
  refine ⟨fun a v => if h : (P.Ta a).Nonempty then Classical.choose (D.exists_min P k a v h)
    else 0, fun a v _ hT => ?_⟩
  simp only [difp hT]
  exact Classical.choose_spec (D.exists_min P k a v hT)

/-- **Theorem `thm:growing-finite-sample`(a) for runs of Algorithm Growing CD-Joint.**
Realizable (`ξ̄ ≡ 0`) unit-noise model, `‖φ‖² ≤ L²`, costs in `(0, c_max]`, terminal anchors
exact with zero slack, radius `0 < β_t ≤ B` on the measurement steps (`B = β_{τ-1}` for a
nondecreasing radius), balance `η ≥ 0`.  For every run of the algorithm from a state with no
measurement to a state with `τ` measurements, if on every measurement step the active outside
anchor lies in the `κ_T`-scaled symmetric hull of the materialised terminals (`hhull`, the
hypothesis of the theorem), then
`∑_{t<τ} c_{x_t} ≤ 4 (κ_T+1)² (1+η)² c_max (1 + L²/λ) B² / ε² · log (det V_τ / λ^d)`.
The per-step conditions `hD`, `hcase`, `hdict`, `hsel` of `NewGrow.growing_cost` are derived
from the rules (`MeasConfig.hD`, `.hcase`, `.hdict`, `.query_max`), not assumed. -/
theorem growingCDJoint_cost (D : GData G n) (hlam : 0 < D.lam) {cmax Lsq B κT : ℝ}
    (hcost : ∀ x, 0 < D.cost x ∧ D.cost x ≤ cmax) (hcmax : 0 < cmax)
    (hφ : ∀ x, D.φ x ⬝ᵥ D.φ x ≤ Lsq) (hLsq : 0 ≤ Lsq) (hε : 0 < D.ε) (hB : 0 < B)
    (hκ : 0 ≤ κT) (hη : 0 ≤ D.η) (hξ : ∀ v, D.ξ v = 0)
    (hterm : ∀ k z, z ∈ G.term → D.xopt k z = D.φ z ∧ D.sopt k z = 0)
    {s0 s : GSt G} (hrun : Relation.ReflTransGen (GStep D) s0 s) (h0 : s0.k = 0)
    (hβ : ∀ t < s.k, 0 < D.β t ∧ D.β t ≤ B)
    (hhull : ∀ P k pst b yopt vt, k < s.k → Relation.ReflTransGen (GStep D) s0 ⟨P, k⟩ →
      D.MeasConfig P k pst b yopt vt →
      ∃ α : V → ℝ, D.xopt k vt = ∑ y ∈ P.T, α y • D.φ y ∧ ∑ y ∈ P.T, |α y| ≤ κT) :
    ∑ t ∈ range s.k, D.cost (D.x t) ≤
      4 * (κT + 1) ^ 2 * (1 + D.η) ^ 2 * cmax * (1 + Lsq / D.lam) * B ^ 2 / D.ε ^ 2 *
        Real.log ((design D.lam D.φ D.x s.k).det / D.lam ^ Fintype.card n) := by
  have hinv := (GStep.meas_invariant hrun).2
  have hstep : ∀ t, t < s.k → ∃ (T : Finset V) (g : n → ℝ) (so : ℝ),
      (D.ε < g ⬝ᵥ D.mhat t + D.β t * Real.sqrt (qinv (design D.lam D.φ D.x t) g) + so) ∧
      ((g ⬝ᵥ D.mhat t ≤ D.ε / 2 ∧
          so ≤ D.η * (D.β t * Real.sqrt (qinv (design D.lam D.φ D.x t) g))) ∨
        ∃ fz fy : n → ℝ, g = fz - fy ∧
          fz ⬝ᵥ D.mhat t + D.β t * Real.sqrt (qinv (design D.lam D.φ D.x t) fz) + so ≤
            fy ⬝ᵥ D.mhat t + D.β t * Real.sqrt (qinv (design D.lam D.φ D.x t) fy)) ∧
      (∃ α q : V → ℝ, g = ∑ y ∈ T, α y • D.φ y - ∑ y ∈ T, q y • D.φ y ∧
        ∑ y ∈ T, |α y| ≤ κT ∧ (∀ y, 0 ≤ q y) ∧ ∑ y ∈ T, q y = 1) ∧
      D.x t ∈ T ∧
      ∀ y ∈ T, cdScore (design D.lam D.φ D.x t) D.φ D.cost g y ≤
        cdScore (design D.lam D.φ D.x t) D.φ D.cost g (D.x t) := by
    intro t ht
    obtain ⟨P, pst, b, yopt, vt, hreach, hcfg⟩ := hinv t (by omega) ht
    exact ⟨P.T, D.contrast P t pst b yopt vt, D.sopt t vt, hcfg.hD hξ,
      hcfg.hcase hξ hterm (hβ t ht).1.le hη,
      hcfg.hdict (hhull P t pst b yopt vt ht hreach hcfg), hcfg.query_mem, hcfg.query_max⟩
  choose! T g so h1 h2 h3 h4 h5 using hstep
  exact growing_cost hlam D.φ D.cost hcost hcmax hφ hLsq hε hB hκ hη s.k D.x T g D.mhat D.β so
    hβ h1 h2 h3 h4 h5

/-- A certificate of the algorithm is a `NewGrow.GrowCert`. -/
lemma GData.certified_growCert (D : GData G n) (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ)
    (a : A) (htab : D.DualTable P k pst) (hc : D.Certified P k pst a)
    (hslack : ∀ v, ∀ x' ∈ D.Φ v, (x' - D.xopt k v) ⬝ᵥ D.mhat k +
      D.β k * Real.sqrt (qinv (D.Vm k) (x' - D.xopt k v)) ≤ D.sopt k v) :
    GrowCert P D.φ D.Φ D.ξ (D.mhat k) (D.Vm k) (D.β k) a D.ε :=
  ⟨D.xopt k, D.sopt k, pst a, fun v _ x' hx' => hslack v x' hx',
    fun v hv => (htab a v hv hc.1).1, fun v hv => hc.2 v hv⟩

lemma design_eq_ridgeDesign (lam : ℝ) (φ : V → n → ℝ) (x : ℕ → V) (t : ℕ) :
    design lam φ x t = ridgeDesign lam (fun s : Fin t => φ (x s)) := by
  induction t with
  | zero => simp [design, ridgeDesign]
  | succ t ih =>
    show design lam φ x t + vecMulVec (φ (x t)) (φ (x t)) = _
    rw [ih]
    unfold ridgeDesign
    rw [Fin.sum_univ_castSucc]
    simp [add_assoc]

open MeasureTheory in
/-- **Theorem `thm:growing-separation`(a) for runs of Algorithm Growing CD-Joint.**
Model `eq:growing-truth` with conditionally `σ`-sub-Gaussian noise, `‖θ*‖ ≤ B_θ`,
`|δ*| ≤ ξ̄ ≤ ξ̄_max`, sound envelopes.  For each sample point `ω` the algorithm data `D ω` has
predictable queries, the ridge estimate `m_t = V_t⁻¹ ∑_{s<t} y_s φ(x_s)` of the observations
`y_s = φ(x_s)ᵀθ* + δ*(x_s) + η_s`, the residual-inflated radius `β_t^rob`, and sound
structural slacks.  Then, with probability at least `1 - δ`, **every** run of the algorithm
that reaches a state at which it returns a certified root action `â`
(`R̂_τ^grow(â) ≤ ε`) has `r*(â) ≤ ε` on the full implicit DAG: the event that some run
terminates with a certificate for an action of regret `> ε` has probability at most `δ`,
with no dependence on `|Z*|`. -/
theorem growingCDJoint_anytime_sound {Ω : Type*} {m0 : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) {σ lam δ ξmax B ε : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hδ : 0 < δ) (hB : 0 ≤ B) (hξm : 0 ≤ ξmax) (hε : 0 ≤ ε)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (φ : V → n → ℝ) (Φ : V → Set (n → ℝ)) (ξ δs μ : V → ℝ) (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ B ^ 2) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ z, |δs z| ≤ ξmax)
    (hsound : ∀ v, ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    {η : ℕ → Ω → ℝ} (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μP (ℱ s) (η s) σ)
    (D : Ω → GData G n)
    (hDφ : ∀ ω, (D ω).φ = φ) (hDΦ : ∀ ω, (D ω).Φ = Φ) (hDξ : ∀ ω, (D ω).ξ = ξ)
    (hDlam : ∀ ω, (D ω).lam = lam) (hDε : ∀ ω, (D ω).ε = ε)
    (hpred : ∀ s, Measurable[ℱ s] (fun ω => φ ((D ω).x s)))
    (hm : ∀ ω t, (D ω).mhat t =
      (ridgeDesign lam (fun s : Fin t => φ ((D ω).x s)))⁻¹ *ᵥ
        (∑ s : Fin t, (φ ((D ω).x s) ⬝ᵥ θs + δs ((D ω).x s) + η s ω) • φ ((D ω).x s)))
    (hβ : ∀ ω t, (D ω).β t = Real.sqrt lam * B + σ * Real.sqrt (2 * Real.log (1 / δ) +
      Real.log ((ridgeDesign lam (fun s : Fin t => φ ((D ω).x s))).det /
        lam ^ Fintype.card n)) + ξmax * Real.sqrt t)
    (hslack : ∀ ω k v, ∀ x' ∈ Φ v, (x' - (D ω).xopt k v) ⬝ᵥ (D ω).mhat k +
      (D ω).β k * Real.sqrt (qinv ((D ω).Vm k) (x' - (D ω).xopt k v)) ≤ (D ω).sopt k v)
    (s0 : GSt G) :
    μP {ω | ∃ (s : GSt G) (pst : A → V → V → ℝ) (a : A) (hZ : G.Zall.Nonempty)
        (hS : (G.Sstar a).Nonempty),
        Relation.ReflTransGen (GStep (D ω)) s0 s ∧ (D ω).DualTable s.P s.k pst ∧
        (D ω).Certified s.P s.k pst a ∧ ε < trueRegret G μ a hZ hS} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans
    (growing_anytime_sound (feat := fun s ω => φ ((D ω).x s)) ℱ hσ hlam hδ hB hξm
      (fun s ω => δs ((D ω).x s)) θs hθ (fun s ω => hδs _) hpred hη hsub G hroot φ δs μ hμ)
  rintro ω ⟨s, pst, a, hZ, hS, -, htab, hcert, hlt⟩
  have hgc := (D ω).certified_growCert s.P s.k pst a htab hcert
    (fun v x' hx' => hslack ω s.k v x' (by rw [hDΦ ω] at hx'; exact hx'))
  have hV : (D ω).Vm s.k = ridgeDesign lam (fun t : Fin s.k => φ ((D ω).x t)) := by
    unfold GData.Vm
    rw [hDφ ω, hDlam ω]
    exact design_eq_ridgeDesign lam φ (D ω).x s.k
  rw [hDφ ω, hDΦ ω, hDξ ω, hDε ω, hV, hm ω s.k, hβ ω s.k] at hgc
  exact ⟨s.k, s.P, Φ, ξ, a, ε, hZ, hS, fun v _ z hz => hsound v z hz, hε, hgc, hlt⟩

/-- **Theorem `thm:growing-separation`(b) for the algorithm: pruning guarantee.**  Whenever
Rule 2 fires (for the optimistic root `b` and the active challenger `v_t`, which it then
expands), `D̂(v_t, T(b)) > ε`.  Hence an outside node `v` with `D̂_t^grow(v, T_t(b)) ≤ ε` is
never the node expanded by Rule 2.  (With `R̂ = [max D̂]_+` this is the manuscript's statement
for `ε ≥ 0`, see `certified_iff_Rhat`.) -/
theorem growingCDJoint_rule2_pruning {D : GData G n} {P : Prefix G} {k : ℕ}
    {pst : A → V → V → ℝ} {b : A} {yopt vt : V} (h : D.Rule2 P k pst b yopt vt) :
    D.ε < D.Dhat P k pst b vt ∧ ∀ v, D.Dhat P k pst b v ≤ D.ε → v ≠ vt := by
  have hgt := GData.dhat_gt_of_active (h.notCert b) h.inside h.active
  refine ⟨hgt, ?_⟩
  rintro v hv rfl
  linarith

/-- **Theorem `thm:growing-finite-sample`(b) for the algorithm: gap-dependent expansion
pruning (with `ε ≥ 0`).**  Realizable model, coverage `‖m_k - θ*‖_{V_k} ≤ β_k`.  Let `y*` be a
materialised inside witness of `a*` with `φ(y*)ᵀθ* = V* - δ_in` and `v` an outside sink of
`a*` whose anchor lies in its envelope, with envelope gap `Δ_env`.  If
`2 β ‖φ_v^opt - φ(y*)‖_{V⁻¹} + s_opt(v) ≤ Δ_env - δ_in - ε`, then
`D̂_t^grow(v, T_t(a*)) ≤ ε` for the algorithm's dual table, and consequently Rule 2 never
selects `v` as the active challenger of `a*` at this state. -/
theorem growingCDJoint_prune_gap (D : GData G n) (hlam : 0 < D.lam) (hξ : ∀ v, D.ξ v = 0)
    (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ) (htab : D.DualTable P k pst)
    (θs : n → ℝ)
    (hcov : Real.sqrt ((D.mhat k - θs) ⬝ᵥ D.Vm k *ᵥ (D.mhat k - θs)) ≤ D.β k)
    (astar : A) (ystar v : V) (hy : ystar ∈ P.Ta astar) (hv : v ∈ P.O astar)
    (hanchor : D.xopt k v ∈ D.Φ v) {Vstar Δenv δin : ℝ} (hε : 0 ≤ D.ε)
    (hΔ : ∀ x ∈ D.Φ v, x ⬝ᵥ θs ≤ Vstar - Δenv) (hin : D.φ ystar ⬝ᵥ θs = Vstar - δin)
    (hgap : 2 * D.β k * Real.sqrt (qinv (D.Vm k) (D.xopt k v - D.φ ystar)) + D.sopt k v ≤
      Δenv - δin - D.ε) :
    D.Dhat P k pst astar v ≤ D.ε ∧
    ∀ yopt vt, D.Rule2 P k pst astar yopt vt → v ≠ vt := by
  have h1 := (growing_prune_gap (design_coercive D.lam D.φ D.x k) hlam θs (D.mhat k) hcov
    (D.Φ v) (D.xopt k v) hanchor D.φ (P.Ta astar) ystar hy hε hΔ hin hgap).1
  have h2 := (htab astar v hv ⟨ystar, hy⟩).2 _ (GData.feas_single hy)
  rw [GData.obj_real hξ, GData.obj_real hξ, GData.mix_single D hy] at h2
  have hD : D.Dhat P k pst astar v ≤ D.ε := by
    unfold GData.Dhat
    rw [GData.obj_real hξ]
    unfold GData.Vm at h2 ⊢
    linarith
  exact ⟨hD, fun yopt vt h => (growingCDJoint_rule2_pruning h).2 v hD⟩

end GrowingCDJoint

end

end JointRootCert.CloseGrow
