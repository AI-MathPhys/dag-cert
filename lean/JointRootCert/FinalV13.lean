/-
Audit round 3, final pass for block V13 (`v13-b-termination`, `prop:panel-confidence`,
`thm:panel-complete`).

* `panel_hsub_of_condExp`, `panel_radius_whp_condExp`: the conditional-expectation form of
  the joint sub-Gaussian contract of `prop:panel-confidence` implies the integrated form used
  by `CloseV13.panel_radius_whp`; `eq:panel-radius` with the conditional hypothesis.
* `recording_qinv_le`, `recording_radius`, `panel_radius_recording_whp`, `recording_growth`:
  the recording-error allowance of the paragraph after `prop:panel-confidence`.
* `panel_complete_gate`, `v13_b_delta_complete_gate`, `v13_b_contract`: a general verified
  gate radius `b ≥ β` with logarithmic squared growth (`gate_radius_growth`: the manuscript's
  `β ≤ b ≤ β + 1`); contract form of `v13-b-termination` for a general `V₀ ⪰ λ I`.
* `gauss_row_condSubG`, `gauss_panel_hsub`, `gauss_panel_radius_whp`: independent
  `N(0, C_p)` Gaussian panels with an arbitrary adaptive (predictable) schedule satisfy the
  noise contract.
* `Move`, `mcount`, `steps_le`, `block_transfer`: checkpoint protocols as state machines
  (stop / gate-accepted first measurement / follow-up measurement / one-time expansion).
* `VProto`, `VProto.LegalAt`, `VProto.progress`, `VProto.prefix_cost`,
  `VProto.prefix_sample`, `VProto.run_terminates`, `VProto.stop_sound`,
  `v13_b_run_complete`, `v13_b_run_ridge`: `v13-b-termination` as one run-level statement
  (termination, step and sample bounds, `eq. v13-b-cost`, `(ε,δ)`-correctness).
* `PProto`, `PProto.LegalAt`, `PProto.progress`, `PProto.prefix_cost`,
  `PProto.run_terminates`, `PProto.stop_sound`, `panel_run_complete`, `panel_run_model`:
  the same for `thm:panel-complete`.
* `demoRun_legal`, `demoRun_complete`, `demoPanel_legal`, `demoPanel_complete`: non-trivial
  runs (joint satisfiability of the hypotheses of the run-level theorems).
-/
import JointRootCert.CloseV13

namespace JointRootCert.FinalV13

open Matrix Finset MeasureTheory
open JointRootCert.NewV13b JointRootCert.CloseV13

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### `prop:panel-confidence`: conditional form of the noise contract -/

section Bridge

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r] {P : Type*} {Ω : Type*}
  {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Proposition `prop:panel-confidence`, the noise contract as the manuscript states it.**
The conditional form `E[e^{uᵀ η_t} | ℱ_t] ≤ e^{uᵀ C_{p_t} u / 2}` (for each catalogue panel
`p₀` and each `u ∈ ℝ^{m_{p₀}}`, almost surely on the event `{p_t = p₀}`; `e^{uᵀ η_t}`
integrable) implies the integrated hypothesis `hsub` of `CloseV13.panel_radius_whp`.  Same
proof as the scalar `CondSubG.of_condExp`. -/
theorem panel_hsub_of_condExp [IsFiniteMeasure μ] [MeasurableSpace P]
    [MeasurableSingletonClass P] (K : PanelCatG P r) (ℱ : Filtration ℕ m0)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ t] (pt t)) (η : ℕ → Ω → ℕ → ℝ)
    (hint : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ),
      Integrable (fun ω => Real.exp (∑ i, u i * η t ω i)) μ)
    (hce : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ), ∀ᵐ ω ∂μ, pt t ω = p0 →
      (μ[fun ω => Real.exp (∑ i, u i * η t ω i) | ℱ t]) ω ≤
        Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2))
    (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω) (hA : MeasurableSet[ℱ t] A) :
    ∫⁻ ω in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ ≤
      ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) * μ (A ∩ {ω | pt t ω = p0}) := by
  have hE : MeasurableSet[ℱ t] (A ∩ {ω | pt t ω = p0}) :=
    hA.inter (hpt t (measurableSet_singleton p0))
  have hE0 : MeasurableSet (A ∩ {ω | pt t ω = p0}) := ℱ.le t _ hE
  have h1 : ∫⁻ ω in A ∩ {ω | pt t ω = p0},
        ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ =
      ENNReal.ofReal (∫ ω in A ∩ {ω | pt t ω = p0}, Real.exp (∑ i, u i * η t ω i) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hint t p0 u).integrableOn
      (ae_of_all _ fun ω => (Real.exp_pos _).le)).symm
  have h2 := setIntegral_condExp (ℱ.le t) (hint t p0 u) hE
  have h3 : ∫ ω in A ∩ {ω | pt t ω = p0},
        (μ[fun ω => Real.exp (∑ i, u i * η t ω i) | ℱ t]) ω ∂μ ≤
      ∫ _ω in A ∩ {ω | pt t ω = p0}, Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2) ∂μ :=
    setIntegral_mono_on_ae integrable_condExp.integrableOn (integrable_const _).integrableOn
      hE0 ((hce t p0 u).mono fun ω h hω => h hω.2)
  rw [setIntegral_const, smul_eq_mul] at h3
  rw [h1, ← h2]
  calc ENNReal.ofReal (∫ ω in A ∩ {ω | pt t ω = p0},
          (μ[fun ω => Real.exp (∑ i, u i * η t ω i) | ℱ t]) ω ∂μ)
      ≤ ENNReal.ofReal (μ.real (A ∩ {ω | pt t ω = p0}) *
          Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) := ENNReal.ofReal_le_ofReal h3
    _ = ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) * μ (A ∩ {ω | pt t ω = p0}) := by
        rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- **Proposition `prop:panel-confidence`, `eq:panel-radius`, with the conditional noise
contract of the manuscript**: `E[e^{uᵀ η_t} | ℱ_t] ≤ e^{uᵀ C_{p_t} u / 2}` a.s. (on each
event `{p_t = p₀}`, for `u ∈ ℝ^{m_{p₀}}`).  With probability at least `1 - δ`, at every
completed panel, `‖ξ̂_n - ξ‖_{G_n} ≤ β_n`.  Composition of `panel_hsub_of_condExp` with
`CloseV13.panel_radius_whp`. -/
theorem panel_radius_whp_condExp [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    [IsProbabilityMeasure μ] (K : PanelCatG P r) (ℱ : Filtration ℕ m0) {lam δ R : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hR : 0 ≤ R)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ) (hη : ∀ t i, Measurable[ℱ (t + 1)] (fun ω => η t ω i))
    (hint : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ),
      Integrable (fun ω => Real.exp (∑ i, u i * η t ω i)) μ)
    (hce : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ), ∀ᵐ ω ∂μ, pt t ω = p0 →
      (μ[fun ω => Real.exp (∑ i, u i * η t ω i) | ℱ t]) ω ≤
        Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ) :
    μ {ω | ∃ n : ℕ, K.beta lam δ R pt n ω <
        Real.sqrt ((K.est lam pt η ξ ξ0 hoff n ω - ξ) ⬝ᵥ
          K.G lam pt n ω *ᵥ (K.est lam pt η ξ ξ0 hoff n ω - ξ))} ≤ ENNReal.ofReal δ :=
  panel_radius_whp K ℱ hlam hδ hR pt hpt η hη
    (panel_hsub_of_condExp K ℱ pt hpt η hint hce) ξ ξ0 hξ hoff

end Bridge

/-! ### `prop:panel-confidence`: the recording-error allowance -/

section Recording

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r] {P : Type*} {Ω : Type*}

/-- The squared recording allowance `∑_{t<n} e_tᵀ A_{p_t} e_t` of the paragraph after
`prop:panel-confidence` (`e t ω i` is the recording error of assay `i` of panel `t`). -/
noncomputable def recAllow (K : PanelCatG P r) (pt : ℕ → Ω → P) (e : ℕ → Ω → ℕ → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ t ∈ range n, (fun i : Fin (K.msz (pt t ω)) => e t ω i) ⬝ᵥ
    panelA (K.Cm (pt t ω)) *ᵥ (fun i : Fin (K.msz (pt t ω)) => e t ω i)

lemma recAllow_nonneg (K : PanelCatG P r) (pt : ℕ → Ω → P) (e : ℕ → Ω → ℕ → ℝ) (n : ℕ)
    (ω : Ω) : 0 ≤ recAllow K pt e n ω :=
  Finset.sum_nonneg fun t _ => panelA_psd (K.hC (pt t ω)) _

/-- **The stacking argument of the recording-error paragraph.**  The recorded-score error
`s = ∑_{t<n} X_{p_t}ᵀ A_{p_t} e_t` satisfies `‖s‖²_{G_n⁻¹} ≤ ∑_{t<n} e_tᵀ A_{p_t} e_t`: stack
`A_p^{1/2} X_p` and `A_p^{1/2} e_t`; the Gram sum `∑ B_{p_t}` is dominated by `G_n`.  (Proved
through the discriminant of `∑_t (X_t v + s e_t)ᵀ A_t (X_t v + s e_t) ≥ 0`.) -/
theorem recording_qinv_le (K : PanelCatG P r) {lam : ℝ} (hlam : 0 < lam) (pt : ℕ → Ω → P)
    (e : ℕ → Ω → ℕ → ℝ) (n : ℕ) (ω : Ω) :
    qinv (K.G lam pt n ω) (∑ t ∈ range n, K.zeta (pt t ω) (e t ω)) ≤ recAllow K pt e n ω := by
  have hG : Coercive (K.G lam pt n ω) lam := pdsg_coercive hlam (fun t => K.B_posSemidef _) n
  have hE0 : 0 ≤ recAllow K pt e n ω := recAllow_nonneg K pt e n ω
  have key : ∀ v : r → ℝ, (v ⬝ᵥ ∑ t ∈ range n, K.zeta (pt t ω) (e t ω)) ^ 2 ≤
      (v ⬝ᵥ K.G lam pt n ω *ᵥ v) * recAllow K pt e n ω := by
    intro v
    have hquad : ∀ c : ℝ, 0 ≤ recAllow K pt e n ω * (c * c) +
        (2 * (v ⬝ᵥ ∑ t ∈ range n, K.zeta (pt t ω) (e t ω))) * c +
          ∑ t ∈ range n, v ⬝ᵥ K.B (pt t ω) *ᵥ v := by
      intro c
      have hterm : ∀ t ∈ range n,
          0 ≤ (fun i : Fin (K.msz (pt t ω)) => e t ω i) ⬝ᵥ
              panelA (K.Cm (pt t ω)) *ᵥ (fun i : Fin (K.msz (pt t ω)) => e t ω i) * (c * c) +
            2 * (v ⬝ᵥ K.zeta (pt t ω) (e t ω)) * c + v ⬝ᵥ K.B (pt t ω) *ᵥ v := by
        intro t _
        have hA := panelA_symm (K.hC (pt t ω))
        have h0 := panelA_psd (K.hC (pt t ω))
          (K.X (pt t ω) *ᵥ v + c • fun i : Fin (K.msz (pt t ω)) => e t ω i)
        have hx : v ⬝ᵥ K.zeta (pt t ω) (e t ω) =
            (K.X (pt t ω) *ᵥ v) ⬝ᵥ panelA (K.Cm (pt t ω)) *ᵥ
              (fun i : Fin (K.msz (pt t ω)) => e t ω i) := by
          unfold PanelCatG.zeta
          rw [panel_proxy_dot (K.hC (pt t ω)), ← sym_dot hA]
        have hp : v ⬝ᵥ K.B (pt t ω) *ᵥ v =
            (K.X (pt t ω) *ᵥ v) ⬝ᵥ panelA (K.Cm (pt t ω)) *ᵥ (K.X (pt t ω) *ᵥ v) := by
          unfold PanelCatG.B panelB
          rw [conj_bilin]
        rw [hx, hp]
        simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul] at h0
        rw [dotProduct_mulVec_symm hA (K.X (pt t ω) *ᵥ v)
          (fun i : Fin (K.msz (pt t ω)) => e t ω i)] at h0
        linarith
      have hsum := Finset.sum_nonneg hterm
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.mul_sum, ← dotProduct_sum] at hsum
      exact hsum
    have hd := discrim_le_zero hquad
    unfold discrim at hd
    have hGv : ∑ t ∈ range n, v ⬝ᵥ K.B (pt t ω) *ᵥ v ≤ v ⬝ᵥ K.G lam pt n ω *ᵥ v := by
      unfold PanelCatG.G pdsg
      rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, sum_mulVec,
        dotProduct_sum]
      have := mul_nonneg hlam.le (dotProduct_self_nonneg' v)
      simp only [smul_eq_mul]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hGv hE0]
  have hq0 := hG.qinv_nonneg hlam (∑ t ∈ range n, K.zeta (pt t ω) (e t ω))
  have h1 := key ((K.G lam pt n ω)⁻¹ *ᵥ ∑ t ∈ range n, K.zeta (pt t ω) (e t ω))
  rw [← hG.qinv_eq hlam, dotProduct_comm] at h1
  have h2 : qinv (K.G lam pt n ω) (∑ t ∈ range n, K.zeta (pt t ω) (e t ω)) ^ 2 ≤
      qinv (K.G lam pt n ω) (∑ t ∈ range n, K.zeta (pt t ω) (e t ω)) *
        recAllow K pt e n ω := h1
  rcases hq0.eq_or_lt with h0 | h0
  · rw [← h0]; exact hE0
  · nlinarith

/-- Triangle inequality for the `G`-norm. -/
lemma gnorm_add_le {G : Matrix r r ℝ} {lam : ℝ} (hG : Coercive G lam) (hlam : 0 < lam)
    (a b : r → ℝ) :
    Real.sqrt ((a + b) ⬝ᵥ G *ᵥ (a + b)) ≤
      Real.sqrt (a ⬝ᵥ G *ᵥ a) + Real.sqrt (b ⬝ᵥ G *ᵥ b) := by
  have hq : ∀ w : r → ℝ, qinv G (G *ᵥ w) = w ⬝ᵥ G *ᵥ w := by
    intro w
    rw [hG.qinv_eq hlam, mulVec_mulVec, Matrix.nonsing_inv_mul _ (hG.isUnit_det hlam),
      one_mulVec]
  have h := hG.sqrt_qinv_sub_le hlam (G *ᵥ a) (G *ᵥ (-b))
  rw [← mulVec_sub, sub_neg_eq_add, hq, hq, hq] at h
  simpa [mulVec_neg] using h

/-- The recorded estimate is the reference estimate plus `G_n⁻¹ ∑ X_{p_t}ᵀ A_{p_t} e_t`. -/
lemma est_recorded (K : PanelCatG P r) (lam : ℝ) (pt : ℕ → Ω → P) (η e : ℕ → Ω → ℕ → ℝ)
    (ξ ξ0 : r → ℝ) (hoff : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω =
      K.est lam pt η ξ ξ0 hoff n ω +
        (K.G lam pt n ω)⁻¹ *ᵥ ∑ t ∈ range n, K.zeta (pt t ω) (e t ω) := by
  unfold PanelCatG.est
  rw [← mulVec_add, add_assoc, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold PanelCatG.score PanelCatG.zeta
  rw [← mulVec_add, ← mulVec_add]
  congr 2
  funext i
  simp [add_assoc]

/-- Deterministic form of the allowance: the recorded estimate obeys
`‖ξ̃_n - ξ‖_{G_n} ≤ ‖ξ̂_n - ξ‖_{G_n} + (∑_{t<n} e_tᵀ A_{p_t} e_t)^{1/2}`. -/
theorem recording_radius (K : PanelCatG P r) {lam : ℝ} (hlam : 0 < lam) (pt : ℕ → Ω → P)
    (η e : ℕ → Ω → ℕ → ℝ) (ξ ξ0 : r → ℝ) (hoff : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Real.sqrt ((K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω - ξ) ⬝ᵥ
        K.G lam pt n ω *ᵥ (K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω - ξ)) ≤
      Real.sqrt ((K.est lam pt η ξ ξ0 hoff n ω - ξ) ⬝ᵥ
        K.G lam pt n ω *ᵥ (K.est lam pt η ξ ξ0 hoff n ω - ξ)) +
      Real.sqrt (recAllow K pt e n ω) := by
  have hG : Coercive (K.G lam pt n ω) lam := pdsg_coercive hlam (fun t => K.B_posSemidef _) n
  rw [est_recorded, add_sub_right_comm]
  refine (gnorm_add_le hG hlam _ _).trans (add_le_add le_rfl ?_)
  rw [← hG.qinv_eq hlam]
  exact Real.sqrt_le_sqrt (recording_qinv_le K hlam pt e n ω)

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Proposition `prop:panel-confidence` with recording errors** (the paragraph after the
proposition): if the recorded raw vectors are `Y_t + e_t` (errors `e_t` arbitrary, possibly
data dependent; no measurability is needed), the estimate `ξ̃_n` computed from the recorded
scores satisfies, with probability at least `1 - δ`, simultaneously at every completed panel,
`‖ξ̃_n - ξ‖_{G_n} ≤ β_n + (∑_{t<n} e_tᵀ A_{p_t} e_t)^{1/2}`.
Composition of `CloseV13.panel_radius_whp` with `recording_radius` (`recording_qinv_le`). -/
theorem panel_radius_recording_whp [Fintype P] [MeasurableSpace P]
    [MeasurableSingletonClass P] [IsProbabilityMeasure μ] (K : PanelCatG P r)
    (ℱ : Filtration ℕ m0) {lam δ R : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hR : 0 ≤ R)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ) (hη : ∀ t i, Measurable[ℱ (t + 1)] (fun ω => η t ω i))
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ ≤
        ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) * μ (A ∩ {ω | pt t ω = p0}))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ)
    (e : ℕ → Ω → ℕ → ℝ) :
    μ {ω | ∃ n : ℕ, K.beta lam δ R pt n ω + Real.sqrt (recAllow K pt e n ω) <
        Real.sqrt ((K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω - ξ) ⬝ᵥ
          K.G lam pt n ω *ᵥ
            (K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω - ξ))} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans (panel_radius_whp K ℱ hlam hδ hR pt hpt η hη hsub ξ ξ0 hξ hoff)
  rintro ω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h := recording_radius K hlam pt η e ξ ξ0 hoff n ω
  linarith

/-- "A square-summable recording allowance preserves logarithmic squared-radius growth": if
`β² ≤ B₀ + B₁ ℓ` and the squared allowance is at most `S`, then
`(β + allowance)² ≤ (2 B₀ + 2 S) + 2 B₁ ℓ`. -/
lemma recording_growth {β E S B0 B1 ℓ : ℝ} (hβ : 0 < β) (hE0 : 0 ≤ E) (hES : E ≤ S)
    (hgrow : β ^ 2 ≤ B0 + B1 * ℓ) :
    0 < β + Real.sqrt E ∧ (β + Real.sqrt E) ^ 2 ≤ (2 * B0 + 2 * S) + 2 * B1 * ℓ := by
  have hs := Real.sqrt_nonneg E
  have hsq := Real.sq_sqrt hE0
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg (β - Real.sqrt E)]

/-- The manuscript's rational gate radius `β ≤ b ≤ β + 1` keeps logarithmic squared growth:
`b² ≤ (2 B₀ + 2) + 2 B₁ ℓ`. -/
lemma gate_radius_growth {β b B0 B1 ℓ : ℝ} (hβ : 0 < β) (hb : β ≤ b) (hb1 : b ≤ β + 1)
    (hgrow : β ^ 2 ≤ B0 + B1 * ℓ) : 0 < b ∧ b ^ 2 ≤ (2 * B0 + 2) + 2 * B1 * ℓ := by
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg (β - 1)]

end Recording
/-! ### `thm:panel-complete`, `v13-b-termination`: a general verified gate radius -/

section Gate

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r] {P : Type*} {Ω : Type*}
  {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem `thm:panel-complete` with a general verified gate radius `b_n ≥ β_n`
"including recording errors"**, as the manuscript states it.

Probabilistic setting of `CloseV13.panel_radius_whp` (joint matrix proxies, predictable
panels), `0 < δ < 1`, `tr B_p ≤ L_B`, recorded raw vectors `Y_t + e_t` with arbitrary
recording errors `e_t` (take `e = 0` for exact records); `ξ̃_n` is the estimate computed from
the recorded scores.

1. (`(ε,δ)`-correctness) a rule that stops at a completed-panel checkpoint with root `a` only
   when all verified upper enclosures `U_b ≥ (x_b - x_a)ᵀ ξ̃_n + b_n ‖x_b - x_a‖_{G_n⁻¹}` are at
   most `ε`, where the verified radius satisfies
   `b_n ≥ β_n + (∑_{t<n} e_tᵀ A_{p_t} e_t)^{1/2}`, stops at a root with some
   `(x_b - x_a)ᵀ ξ > ε` with probability at most `δ`;
2. (`eq:panel-cost`) on every outcome, every prefix of `N` panels whose blocks start with a
   panel accepted by the rate test with a gate radius `b_f ≥ β_f` obeys the cost bound, with
   `b̄` any bound of the checkpoint radii;
3. (termination) for any gate radius with `β_f ≤ b_f` and
   `b_f² ≤ B₀ + B₁ log (1 + f)` there is no infinite run;
4. (termination with the manuscript's radius) the same when
   `β_f + allowance_f ≤ b_f ≤ β_f + allowance_f + 1` and the squared recording allowance is
   bounded (square-summable errors): the growth hypothesis is then derived
   (`PanelCatG.beta_growth`, `recording_growth`, `gate_radius_growth`).

Composition of `panel_radius_recording_whp`, `panel_sound`, `panel_cost`,
`panel_terminates`. -/
theorem panel_complete_gate [Nonempty r] [Fintype P] [MeasurableSpace P]
    [MeasurableSingletonClass P] [IsProbabilityMeasure μ] (K : PanelCatG P r)
    (ℱ : Filtration ℕ m0) {lam δ R ε LB : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hR : 0 ≤ R) (hLB0 : 0 ≤ LB) (hLB : ∀ p, (K.B p).trace ≤ LB)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ) (hη : ∀ t i, Measurable[ℱ (t + 1)] (fun ω => η t ω i))
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ ≤
        ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) * μ (A ∩ {ω | pt t ω = p0}))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ)
    (e : ℕ → Ω → ℕ → ℝ)
    {Rt : Type*} (x : Rt → r → ℝ) (stop : Ω → ℕ → Prop) (a : Ω → ℕ → Rt)
    (bn : Ω → ℕ → ℝ) (U : Ω → ℕ → Rt → ℝ)
    (hbn : ∀ ω n, stop ω n →
      K.beta lam δ R pt n ω + Real.sqrt (recAllow K pt e n ω) ≤ bn ω n)
    (hU : ∀ ω n, stop ω n → ∀ b, (x b - x (a ω n)) ⬝ᵥ
        K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω +
      bn ω n * Real.sqrt (qinv (K.G lam pt n ω) (x b - x (a ω n))) ≤ U ω n b)
    (hstop : ∀ ω n, stop ω n → ∀ b, U ω n b ≤ ε) :
    μ {ω | ∃ n, stop ω n ∧ ∃ b, ε < (x b - x (a ω n)) ⬝ᵥ ξ} ≤ ENNReal.ofReal δ ∧
    (∀ (ω : Ω) (N : ℕ) (F : Finset ℕ) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (as bbar Γ : ℝ) (b Γg : ℕ → ℝ), F ⊆ range N → 0 < cmin →
      (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) →
      0 < as → (∀ f ∈ F, K.beta lam δ R pt f ω ≤ b f ∧ b f ≤ bbar) →
      (∀ f ∈ F, 0 ≤ Γg f ∧ Γg f ≤ Γ) →
      (∀ f ∈ F, as ^ 2 / (b f ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
        Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) →
      ∑ j ∈ range N, c j ≤ 2 * H * cmax / cmin * (bbar ^ 2 * Γ / as ^ 2 + cmax) *
        (Fintype.card r * Real.log (1 + N * LB / (Fintype.card r * lam)))) ∧
    (∀ (ω : Ω) (first : ℕ → Prop) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (as Γ B0 B1 : ℝ) (b Γg : ℕ → ℝ), 0 < cmin → (∀ j, cmin ≤ c j ∧ c j ≤ cmax) →
      (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < as → 0 < B0 → 0 ≤ B1 →
      (∀ f, first f → K.beta lam δ R pt f ω ≤ b f ∧ b f ^ 2 ≤ B0 + B1 * Real.log (1 + f)) →
      (∀ f, first f → 0 ≤ Γg f ∧ Γg f ≤ Γ) →
      (∀ f, first f → as ^ 2 / (b f ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
        Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) → False) ∧
    (∀ (ω : Ω) (first : ℕ → Prop) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (as Γ S : ℝ) (b Γg : ℕ → ℝ), 0 < cmin → (∀ j, cmin ≤ c j ∧ c j ≤ cmax) →
      (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < as →
      (∀ f, first f → recAllow K pt e f ω ≤ S) →
      (∀ f, first f →
        K.beta lam δ R pt f ω + Real.sqrt (recAllow K pt e f ω) ≤ b f ∧
        b f ≤ K.beta lam δ R pt f ω + Real.sqrt (recAllow K pt e f ω) + 1) →
      (∀ f, first f → 0 ≤ Γg f ∧ Γg f ≤ Γ) →
      (∀ f, first f → as ^ 2 / (b f ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
        Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) → False) := by
  have hβpos : ∀ ω f, 0 < K.beta lam δ R pt f ω := fun ω f =>
    (K.beta_growth hlam hδ0 hδ1 hR hLB0 hLB pt ω f).1
  have hterm : ∀ (ω : Ω) (first : ℕ → Prop) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (as Γ B0 B1 : ℝ) (b Γg : ℕ → ℝ), 0 < cmin → (∀ j, cmin ≤ c j ∧ c j ≤ cmax) →
      (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < as → 0 < B0 → 0 ≤ B1 →
      (∀ f, first f → K.beta lam δ R pt f ω ≤ b f ∧ b f ^ 2 ≤ B0 + B1 * Real.log (1 + f)) →
      (∀ f, first f → 0 ≤ Γg f ∧ Γg f ≤ Γ) →
      (∀ f, first f → as ^ 2 / (b f ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
        Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) → False := by
    intro ω first c cmin cmax H g as Γ B0 B1 b Γg hcmin hc hg has hB0 hB1 hb hΓg hacc
    exact panel_terminates hlam (fun t => K.B (pt t ω)) (fun t => K.B_posSemidef _) hLB0
      (fun j => hLB _) first c hcmin hc H g hg has hB0 hB1 b Γg
      (fun f hf => ⟨(hβpos ω f).trans_le (hb f hf).1, (hb f hf).2⟩) hΓg hacc
  refine ⟨?_, ?_, hterm, ?_⟩
  · refine (measure_mono ?_).trans
      (panel_radius_recording_whp K ℱ hlam hδ0 hR pt hpt η hη hsub ξ ξ0 hξ hoff e)
    rintro ω ⟨n, hs, b, hb⟩
    refine ⟨n, ?_⟩
    by_contra hcon
    have hrad := not_lt.mp hcon
    have hG : Coercive (K.G lam pt n ω) lam :=
      pdsg_coercive hlam (fun t => K.B_posSemidef _) n
    have hb0 : 0 ≤ bn ω n := (Real.sqrt_nonneg _).trans (hrad.trans (hbn ω n hs))
    have hconf : (ξ - K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω) ⬝ᵥ
        K.G lam pt n ω *ᵥ (ξ - K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω) ≤
          bn ω n ^ 2 := by
      rw [quad_neg_sub]
      exact (Real.sqrt_le_left hb0).mp (hrad.trans (hbn ω n hs))
    exact absurd hb (not_lt.mpr
      (panel_sound hG hlam x ξ _ hb0 hconf (a ω n) (U ω n) (hU ω n hs) (hstop ω n hs) b))
  · intro ω N F c cmin cmax H g as bbar Γ b Γg hF hcmin hc hg has hb hΓg hacc
    exact panel_cost hlam (fun t => K.B (pt t ω)) (fun t => K.B_posSemidef _) hLB0 N
      (fun j _ => hLB _) F hF c hcmin hc H g hg has b Γg
      (fun f hf => ⟨(hβpos ω f).trans_le (hb f hf).1, (hb f hf).2⟩) hΓg hacc
  · intro ω first c cmin cmax H g as Γ S b Γg hcmin hc hg has hS hb hΓg hacc
    have hlog : 0 ≤ Real.log (1 + LB / (Fintype.card r * lam)) :=
      Real.log_nonneg (by have : 0 ≤ LB / (Fintype.card r * lam) := by positivity
                          linarith)
    have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hB0 : 0 < 2 * (Fintype.card r * Real.log (1 + LB / (Fintype.card r * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * R ^ 2) := by
      have h1 : 0 ≤ (Fintype.card r : ℝ) * Real.log (1 + LB / (Fintype.card r * lam)) :=
        mul_nonneg (Nat.cast_nonneg _) hlog
      have h2 : 0 ≤ lam * R ^ 2 := by positivity
      linarith
    by_cases hne : ∃ f, first f
    · obtain ⟨f0, hf0⟩ := hne
      have hS0 : 0 ≤ S := (recAllow_nonneg K pt e f0 ω).trans (hS f0 hf0)
      refine hterm ω first c cmin cmax H g as Γ
        (2 * (2 * (2 * (Fintype.card r * Real.log (1 + LB / (Fintype.card r * lam)) +
          2 * Real.log (1 / δ)) + 2 * (lam * R ^ 2)) + 2 * S) + 2)
        (2 * (2 * (2 * Fintype.card r))) b Γg hcmin hc hg has (by positivity) (by positivity)
        (fun f hf => ?_) hΓg hacc
      have hg1 := K.beta_growth hlam hδ0 hδ1 hR hLB0 hLB pt ω f
      have hg2 := recording_growth hg1.1 (recAllow_nonneg K pt e f ω) (hS f hf) hg1.2
      have hg3 := gate_radius_growth hg2.1 (hb f hf).1 (hb f hf).2 hg2.2
      have hsq := Real.sqrt_nonneg (recAllow K pt e f ω)
      exact ⟨by linarith [(hb f hf).1], hg3.2⟩
    · exact hne ⟨g 0, (hg 0).1⟩

end Gate

section GateB

open scoped ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {Ω : Type*}
  {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem `v13-b-termination` with a general verified gate radius** (`b_t ≥ β_t`,
`b_t² ≤ B₀ + B₁ log (1 + n)`, as the manuscript has: a rational `max(1, β_t) ≤ b_t ≤ β_t + 1`
qualifies by `gate_radius_growth` and `ridgeBeta_growth`).  Ridge model of
`CloseV13.v13_b_delta_correct` (`V_0 = λ I`):

1. the rule is `δ`-correct;
2. `eq. v13-b-cost` for every measurement prefix whose blocks start with a query accepted by
   the gate with radius `b_f ≥ β_f`, `b̄` any bound of the gate radii;
3. no infinite sequence of gate-accepted measurement blocks when
   `b_f² ≤ B₀ + B₁ log (1 + f)`;
4. the same for `β_f ≤ b_f ≤ β_f + 1` (growth derived).

Composition of `v13_b_delta_correct`, `v13_b_cost`, `v13_b_terminates`. -/
theorem v13_b_delta_complete_gate [Nonempty n] [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {σ lam δ B ε Lsq : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hL : 0 ≤ Lsq)
    {η : ℕ → Ω → ℝ} {φ : ℕ → Ω → n → ℝ} (hφL : ∀ s ω, φ s ω ⬝ᵥ φ s ω ≤ Lsq)
    (θs : n → ℝ) (hθ : θs ⬝ᵥ θs ≤ B ^ 2)
    (hφ : ∀ s, Measurable[ℱ s] (φ s)) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μ (ℱ s) (η s) σ)
    {Tm Act Fr : Type*} (mean : Tm → ℝ) (under : Act → Tm → Prop) (feat : Tm → n → ℝ)
    (hlin : ∀ z, mean z = feat z ⬝ᵥ θs)
    (stop : Ω → ℕ → Prop) (act : Ω → ℕ → Act) (lead : Ω → ℕ → Tm) (mat : Ω → ℕ → Tm → Prop)
    (b : Ω → ℕ → ℝ) (Ucap : Ω → ℕ → Tm → ℝ) (Ufr : Ω → ℕ → Fr → ℝ)
    (hb : ∀ ω t, stop ω t → ridgeBeta lam σ δ B φ t ω ≤ b ω t)
    (hlead : ∀ ω t, stop ω t → under (act ω t) (lead ω t) ∧ mat ω t (lead ω t))
    (hcap : ∀ ω t, stop ω t → ∀ z, mat ω t z → ¬ under (act ω t) z →
      (feat z - feat (lead ω t)) ⬝ᵥ ridgeEst lam φ η θs t ω +
        b ω t * Real.sqrt (qinv (ridgeV lam φ t ω) (feat z - feat (lead ω t))) ≤ Ucap ω t z ∧
      Ucap ω t z ≤ ε)
    (hcover : ∀ ω t, stop ω t →
      (θs - ridgeEst lam φ η θs t ω) ⬝ᵥ ridgeV lam φ t ω *ᵥ (θs - ridgeEst lam φ η θs t ω) ≤
        b ω t ^ 2 →
      ∀ z, ¬ mat ω t z → ¬ under (act ω t) z → ∃ v, mean z - mean (lead ω t) ≤ Ufr ω t v)
    (hfr : ∀ ω t, stop ω t → ∀ v, Ufr ω t v ≤ ε) :
    μ {ω | ∃ t, stop ω t ∧ ∃ a' z', under a' z' ∧
      ∀ z, under (act ω t) z → mean z + ε < mean z'} ≤ ENNReal.ofReal δ ∧
    (∀ (ω : Ω) (N kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (F : Finset ℕ) (r : ℕ → ℕ)
      (W : ∀ j, Matrix n (Fin (r j)) ℝ) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (a bbar : ℝ) (bg cmt νmt : ℕ → ℝ),
      Function.Injective Ws.mulVec → F ⊆ range N →
      (∀ j ∈ F, Function.Injective (W j).mulVec) →
      (∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) → 0 < cmin →
      (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) →
      0 < a → (∀ f ∈ F, ridgeBeta lam σ δ B φ f ω ≤ bg f ∧ bg f ≤ bbar) →
      (∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax) → (∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
      (∀ f ∈ F, a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
        crate (ridgeV lam φ f ω) (W f) (φ f ω) (c f)) →
      ∑ j ∈ range N, c j ≤
        8 * H * cmax ^ 2 * (1 + Lsq / lam) * bbar ^ 2 / (cmin * a ^ 2) *
          (kk * Real.log (1 + N * Lsq / lam))) ∧
    (∀ (ω : Ω) (first : ℕ → Prop) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
      (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (a B0 B1 : ℝ) (bg cmt νmt : ℕ → ℝ),
      (∀ j, first j → Function.Injective (W j).mulVec) → 0 < cmin →
      (∀ j, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < a →
      0 < B0 → 0 ≤ B1 →
      (∀ f, first f → ridgeBeta lam σ δ B φ f ω ≤ bg f ∧
        bg f ^ 2 ≤ B0 + B1 * Real.log (1 + f)) →
      (∀ f, first f → 0 < cmt f ∧ cmt f ≤ cmax) →
      (∀ f, first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
      (∀ f, first f → a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
        crate (ridgeV lam φ f ω) (W f) (φ f ω) (c f)) → False) ∧
    (∀ (ω : Ω) (first : ℕ → Prop) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
      (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (a : ℝ) (bg cmt νmt : ℕ → ℝ),
      (∀ j, first j → Function.Injective (W j).mulVec) → 0 < cmin →
      (∀ j, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < a →
      (∀ f, first f → ridgeBeta lam σ δ B φ f ω ≤ bg f ∧
        bg f ≤ ridgeBeta lam σ δ B φ f ω + 1) →
      (∀ f, first f → 0 < cmt f ∧ cmt f ≤ cmax) →
      (∀ f, first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
      (∀ f, first f → a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
        crate (ridgeV lam φ f ω) (W f) (φ f ω) (c f)) → False) := by
  have hV0 : Coercive (lam • (1 : Matrix n n ℝ)) lam := coercive_smul_one
  have hβ : ∀ ω f, 0 < ridgeBeta lam σ δ B φ f ω ∧ ridgeBeta lam σ δ B φ f ω ^ 2 ≤
      (2 * σ ^ 2 * (Fintype.card n * Real.log (1 + Lsq / (Fintype.card n * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * B ^ 2)) +
      2 * σ ^ 2 * Fintype.card n * Real.log (1 + f) := fun ω f =>
    ridgeBeta_growth hlam hσ hδ0 hδ1 hB hL φ ω f (fun s _ => hφL s ω)
  have hterm : ∀ (ω : Ω) (first : ℕ → Prop) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
      (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (a B0 B1 : ℝ) (bg cmt νmt : ℕ → ℝ),
      (∀ j, first j → Function.Injective (W j).mulVec) → 0 < cmin →
      (∀ j, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < a →
      0 < B0 → 0 ≤ B1 →
      (∀ f, first f → ridgeBeta lam σ δ B φ f ω ≤ bg f ∧
        bg f ^ 2 ≤ B0 + B1 * Real.log (1 + f)) →
      (∀ f, first f → 0 < cmt f ∧ cmt f ≤ cmax) →
      (∀ f, first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
      (∀ f, first f → a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
        crate (ridgeV lam φ f ω) (W f) (φ f ω) (c f)) → False := by
    intro ω first r W c cmin cmax H g a B0 B1 bg cmt νmt hW hcmin hc hg ha hB0 hB1 hbg hcmt
      hνmt hacc
    exact v13_b_terminates hV0 hlam hL (fun s => φ s ω) (fun j => hφL j ω) first r W hW c
      hcmin hc H g hg ha hB0 hB1 bg cmt νmt
      (fun f hf => ⟨(hβ ω f).1.trans_le (hbg f hf).1, (hbg f hf).2⟩) hcmt hνmt
      (fun f hf => by rw [← ridgeV_eq_dsg]; exact hacc f hf)
  refine ⟨v13_b_delta_correct ℱ hσ hlam hδ0 hB hε θs hθ hφ hη hsub mean under feat hlin stop
    act lead mat b Ucap Ufr hb hlead hcap hcover hfr, ?_, hterm, ?_⟩
  · intro ω N kk Ws F r W c cmin cmax H g a bbar bg cmt νmt hWs hF hW hsubW hcmin hc hg ha hbb
      hcmt hνmt hacc
    have h := v13_b_cost hV0 hlam hL (fun s => φ s ω) N (fun j _ => hφL j ω) hWs F hF r W hW
      hsubW c hcmin hc H g hg ha (bbar := bbar) bg cmt νmt
      (fun f hf => ⟨(hβ ω f).1.trans_le (hbb f hf).1, (hbb f hf).2⟩) hcmt hνmt
      (fun f hf => by rw [← ridgeV_eq_dsg]; exact hacc f hf)
    rwa [Fintype.card_fin] at h
  · intro ω first r W c cmin cmax H g a bg cmt νmt hW hcmin hc hg ha hbg hcmt hνmt hacc
    have hlog : 0 ≤ Real.log (1 + Lsq / (Fintype.card n * lam)) :=
      Real.log_nonneg (by have : 0 ≤ Lsq / (Fintype.card n * lam) := by positivity
                          linarith)
    have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hB0 : 0 < 2 * σ ^ 2 * (Fintype.card n * Real.log (1 + Lsq / (Fintype.card n * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * B ^ 2) := by
      have h1 : 0 ≤ (Fintype.card n : ℝ) * Real.log (1 + Lsq / (Fintype.card n * lam)) :=
        mul_nonneg (Nat.cast_nonneg _) hlog
      have h2 : 0 ≤ lam * B ^ 2 := by positivity
      have h3 : 0 < σ ^ 2 := by positivity
      nlinarith
    refine hterm ω first r W c cmin cmax H g a
      (2 * (2 * σ ^ 2 * (Fintype.card n * Real.log (1 + Lsq / (Fintype.card n * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * B ^ 2)) + 2)
      (2 * (2 * σ ^ 2 * Fintype.card n)) bg cmt νmt hW hcmin hc hg ha (by linarith)
      (by positivity) (fun f hf => ?_) hcmt hνmt hacc
    exact ⟨(hbg f hf).1,
      (gate_radius_growth (hβ ω f).1 (hbg f hf).1 (hbg f hf).2 (hβ ω f).2).2⟩

variable {V0 : Matrix n n ℝ}

/-- **Theorem `v13-b-termination` in contract form, for a general `V₀ ⪰ λ I`**: "a returned
action is correct on the simultaneous confidence event ... with simultaneous coverage
probability at least `1 - δ`, the unbudgeted rule is uniformly `δ`-correct".

The confidence event is the supplied contract, as the manuscript states it: an estimator
`θ̂_t` and verified radius `b_t` with `P(∃ t, ‖θ* - θ̂_t‖_{V_t} > b_t) ≤ δ`, where
`V_t = V_0 + ∑_{s<t} φ_s φ_sᵀ` and `V_0` is any symmetric matrix with `V_0 ⪰ λ I`.
Structure and checkpoint data as in `CloseV13.v13_b_delta_correct`.  Then

1. the probability of ever stopping with an action that is not `ε`-optimal is at most `δ`
   (`v13_b_sound` on the contract event);
2. `eq. v13-b-cost` on every outcome and prefix (`v13_b_cost`), for any positive gate radii;
3. no infinite gate-accepted measurement sequence when the gate radii satisfy
   `b_f² ≤ B₀ + B₁ log (1 + f)` (`v13_b_terminates`). -/
theorem v13_b_contract {lam δ ε Lsq : ℝ} (hV0 : Coercive V0 lam) (hlam : 0 < lam)
    (hε : 0 ≤ ε) (hL : 0 ≤ Lsq) {φ : ℕ → Ω → n → ℝ} (hφL : ∀ s ω, φ s ω ⬝ᵥ φ s ω ≤ Lsq)
    (θs : n → ℝ) (θh : Ω → ℕ → n → ℝ) (b : Ω → ℕ → ℝ)
    (hconf : μ {ω | ∃ t, b ω t < Real.sqrt ((θs - θh ω t) ⬝ᵥ
      dsg V0 (fun s => φ s ω) t *ᵥ (θs - θh ω t))} ≤ ENNReal.ofReal δ)
    {Tm Act Fr : Type*} (mean : Tm → ℝ) (under : Act → Tm → Prop) (feat : Tm → n → ℝ)
    (hlin : ∀ z, mean z = feat z ⬝ᵥ θs)
    (stop : Ω → ℕ → Prop) (act : Ω → ℕ → Act) (lead : Ω → ℕ → Tm) (mat : Ω → ℕ → Tm → Prop)
    (Ucap : Ω → ℕ → Tm → ℝ) (Ufr : Ω → ℕ → Fr → ℝ)
    (hlead : ∀ ω t, stop ω t → under (act ω t) (lead ω t) ∧ mat ω t (lead ω t))
    (hcap : ∀ ω t, stop ω t → ∀ z, mat ω t z → ¬ under (act ω t) z →
      (feat z - feat (lead ω t)) ⬝ᵥ θh ω t +
        b ω t * Real.sqrt (qinv (dsg V0 (fun s => φ s ω) t) (feat z - feat (lead ω t))) ≤
          Ucap ω t z ∧ Ucap ω t z ≤ ε)
    (hcover : ∀ ω t, stop ω t →
      (θs - θh ω t) ⬝ᵥ dsg V0 (fun s => φ s ω) t *ᵥ (θs - θh ω t) ≤ b ω t ^ 2 →
      ∀ z, ¬ mat ω t z → ¬ under (act ω t) z → ∃ v, mean z - mean (lead ω t) ≤ Ufr ω t v)
    (hfr : ∀ ω t, stop ω t → ∀ v, Ufr ω t v ≤ ε) :
    μ {ω | ∃ t, stop ω t ∧ ∃ a' z', under a' z' ∧
      ∀ z, under (act ω t) z → mean z + ε < mean z'} ≤ ENNReal.ofReal δ ∧
    (∀ (ω : Ω) (N kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (F : Finset ℕ) (r : ℕ → ℕ)
      (W : ∀ j, Matrix n (Fin (r j)) ℝ) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (a bbar : ℝ) (bg cmt νmt : ℕ → ℝ),
      Function.Injective Ws.mulVec → F ⊆ range N →
      (∀ j ∈ F, Function.Injective (W j).mulVec) →
      (∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) → 0 < cmin →
      (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) →
      0 < a → (∀ f ∈ F, 0 < bg f ∧ bg f ≤ bbar) →
      (∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax) → (∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
      (∀ f ∈ F, a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
        crate (dsg V0 (fun s => φ s ω) f) (W f) (φ f ω) (c f)) →
      ∑ j ∈ range N, c j ≤
        8 * H * cmax ^ 2 * (1 + Lsq / lam) * bbar ^ 2 / (cmin * a ^ 2) *
          (kk * Real.log (1 + N * Lsq / lam))) ∧
    (∀ (ω : Ω) (first : ℕ → Prop) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
      (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (a B0 B1 : ℝ) (bg cmt νmt : ℕ → ℝ),
      (∀ j, first j → Function.Injective (W j).mulVec) → 0 < cmin →
      (∀ j, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < a →
      0 < B0 → 0 ≤ B1 →
      (∀ f, first f → 0 < bg f ∧ bg f ^ 2 ≤ B0 + B1 * Real.log (1 + f)) →
      (∀ f, first f → 0 < cmt f ∧ cmt f ≤ cmax) →
      (∀ f, first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
      (∀ f, first f → a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
        crate (dsg V0 (fun s => φ s ω) f) (W f) (φ f ω) (c f)) → False) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (measure_mono ?_).trans hconf
    rintro ω ⟨t, hs, a', z', hz', hbad⟩
    refine ⟨t, ?_⟩
    by_contra hcon
    have hrad := not_lt.mp hcon
    have hV : Coercive (dsg V0 (fun s => φ s ω) t) lam := dsg_coercive hV0 _ t
    have hb0 : 0 ≤ b ω t := (Real.sqrt_nonneg _).trans hrad
    have hc2 : (θs - θh ω t) ⬝ᵥ dsg V0 (fun s => φ s ω) t *ᵥ (θs - θh ω t) ≤ b ω t ^ 2 :=
      (Real.sqrt_le_left hb0).mp hrad
    obtain ⟨z, hz, hle⟩ := v13_b_sound hV hlam mean under (mat ω t) feat θs (θh ω t)
      (fun z _ => hlin z) hb0 hε hc2 (act ω t) (lead ω t)
      (hlead ω t hs).1 (hlead ω t hs).2 (Ucap ω t)
      (fun z hm hu => (hcap ω t hs z hm hu).1) (fun z hm hu => (hcap ω t hs z hm hu).2)
      (Ufr ω t) (hcover ω t hs hc2) (hfr ω t hs) a' z' hz'
    linarith [hbad z hz]
  · intro ω N kk Ws F r W c cmin cmax H g a bbar bg cmt νmt hWs hF hW hsubW hcmin hc hg ha hbb
      hcmt hνmt hacc
    have h := v13_b_cost hV0 hlam hL (fun s => φ s ω) N (fun j _ => hφL j ω) hWs F hF r W hW
      hsubW c hcmin hc H g hg ha (bbar := bbar) bg cmt νmt hbb hcmt hνmt hacc
    rwa [Fintype.card_fin] at h
  · intro ω first r W c cmin cmax H g a B0 B1 bg cmt νmt hW hcmin hc hg ha hB0 hB1 hbg hcmt
      hνmt hacc
    exact v13_b_terminates hV0 hlam hL (fun s => φ s ω) (fun j => hφL j ω) first r W hW c
      hcmin hc H g hg ha hB0 hB1 bg cmt νmt hbg hcmt hνmt hacc

end GateB
/-! ### `prop:panel-confidence`: independent Gaussian panels satisfy the noise contract -/

section Gauss

open scoped ENNReal
open ProbabilityTheory

variable {r : Type*} [Fintype r] [DecidableEq r] {P : Type*}

/-- The sample space of the Gaussian instance: an array of real coordinates
`ω (t, j)` (row `t` feeds panel number `t`). -/
abbrev GΩ : Type := ℕ × ℕ → ℝ

/-- Independent standard normal coordinates. -/
noncomputable def gμ : Measure GΩ := Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1)

instance : IsProbabilityMeasure gμ := by
  unfold gμ
  infer_instance

/-- The natural filtration: `ℱ_t` is generated by the rows `< t`. -/
def gFil : Filtration ℕ (inferInstance : MeasurableSpace GΩ) where
  seq t := ⨆ σ ∈ {σ : ℕ × ℕ | σ.1 < t},
    MeasurableSpace.comap (fun ω : GΩ => ω σ) inferInstance
  mono' := fun a b hab => biSup_mono fun σ (hσ : σ.1 < a) => lt_of_lt_of_le hσ hab
  le' := fun t => iSup₂_le fun σ _ => (measurable_pi_apply σ).comap_le

lemma measurable_coord_gFil {t : ℕ} {σ : ℕ × ℕ} (h : σ.1 < t) :
    Measurable[gFil t] (fun ω : GΩ => ω σ) :=
  (comap_measurable (fun ω : GΩ => ω σ)).mono
    (le_iSup₂_of_le (f := fun (σ : ℕ × ℕ) (_ : σ ∈ {σ : ℕ × ℕ | σ.1 < t}) =>
      MeasurableSpace.comap (fun ω : GΩ => ω σ) inferInstance) σ h le_rfl) le_rfl

lemma iIndepFun_coord : iIndepFun (fun (σ : ℕ × ℕ) (ω : GΩ) => ω σ) gμ :=
  iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => gaussianReal 0 1) (X := fun _ x => x)
    (fun _ => measurable_id)

/-- The σ-algebra generated by row `t`. -/
@[reducible] def rowM (t : ℕ) : MeasurableSpace GΩ :=
  ⨆ σ ∈ {σ : ℕ × ℕ | σ.1 = t}, MeasurableSpace.comap (fun ω : GΩ => ω σ) inferInstance

/-- Row `t` is independent of the past `ℱ_t`. -/
lemma indep_row (t : ℕ) : Indep (rowM t) (gFil t) gμ := by
  have hind : iIndep (fun σ : ℕ × ℕ =>
      MeasurableSpace.comap (fun ω : GΩ => ω σ) inferInstance) gμ :=
    (iIndepFun_iff_iIndep _ _ _).1 iIndepFun_coord
  exact indep_iSup_of_disjoint (fun σ => (measurable_pi_apply σ).comap_le) hind
    (Set.disjoint_left.mpr fun σ (h1 : σ.1 = t) (h2 : σ.1 < t) => by omega)

/-- A linear form `∑_j w_j ω(t, j)` of the row-`t` coordinates is conditionally
`‖w‖`-sub-Gaussian given `ℱ_t` (it is `N(0, ‖w‖²)` and independent of `ℱ_t`). -/
theorem gauss_row_condSubG (t m : ℕ) (w : Fin m → ℝ) :
    CondSubG gμ (gFil t) (fun ω : GΩ => ∑ j : Fin m, w j * ω (t, (j : ℕ)))
      (Real.sqrt (w ⬝ᵥ w)) := by
  have hXmeas : Measurable (fun ω : GΩ => ∑ j : Fin m, w j * ω (t, (j : ℕ))) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply _)
  have hrow : Measurable[rowM t] (fun ω : GΩ => ∑ j : Fin m, w j * ω (t, (j : ℕ))) := by
    have hle : ∀ j : Fin m,
        MeasurableSpace.comap (fun ω : GΩ => ω (t, (j : ℕ))) inferInstance ≤ rowM t := fun j =>
      le_iSup₂_of_le (f := fun (σ : ℕ × ℕ) (_ : σ ∈ {σ : ℕ × ℕ | σ.1 = t}) =>
        MeasurableSpace.comap (fun ω : GΩ => ω σ) inferInstance) (t, (j : ℕ)) rfl le_rfl
    have hproj : Measurable[rowM t] (fun (ω : GΩ) (j : Fin m) => ω (t, (j : ℕ))) :=
      (@measurable_pi_iff GΩ (Fin m) (fun _ => ℝ) (rowM t) _ _).mpr fun j =>
        (comap_measurable (fun ω : GΩ => ω (t, (j : ℕ)))).mono (hle j) le_rfl
    have hF : Measurable (fun v : Fin m → ℝ => ∑ j : Fin m, w j * v j) :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply _)
    exact hF.comp hproj
  refine CondSubG.of_indep (gFil.le t) hXmeas
    (indep_of_indep_of_le_left (indep_row t) hrow.comap_le) fun c => ?_
  have hinj : Function.Injective (fun j : Fin m => ((t, (j : ℕ)) : ℕ × ℕ)) := fun a b h =>
    Fin.ext (Prod.mk.inj h).2
  have hYind : iIndepFun (fun (j : Fin m) (ω : GΩ) => w j * ω (t, (j : ℕ))) gμ :=
    (iIndepFun_coord.precomp hinj).comp (fun j x => w j * x)
      (fun j => measurable_const.mul measurable_id)
  have hYmeas : ∀ j : Fin m, Measurable (fun ω : GΩ => w j * ω (t, (j : ℕ))) := fun j =>
    measurable_const.mul (measurable_pi_apply _)
  have hlaw : ∀ σ : ℕ × ℕ, gμ.map (fun ω : GΩ => ω σ) = gaussianReal 0 1 := fun σ =>
    Measure.infinitePi_map_eval (fun _ : ℕ × ℕ => gaussianReal 0 1) σ
  have hintj : ∀ j : Fin m,
      Integrable (fun ω : GΩ => Real.exp (c * (w j * ω (t, (j : ℕ))))) gμ := by
    intro j
    have h1 : Integrable (fun x : ℝ => Real.exp ((c * w j) * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (c * w j)
    rw [← hlaw (t, (j : ℕ))] at h1
    have h2 := (integrable_map_measure h1.aestronglyMeasurable
      (measurable_pi_apply (t, (j : ℕ))).aemeasurable).mp h1
    refine h2.congr (ae_of_all _ fun ω => ?_)
    simp [Function.comp, mul_assoc]
  have hmgfj : ∀ j : Fin m, mgf (fun ω : GΩ => w j * ω (t, (j : ℕ))) gμ c =
      Real.exp ((c * w j) ^ 2 / 2) := by
    intro j
    have h1 : mgf (fun ω : GΩ => w j * ω (t, (j : ℕ))) gμ c =
        mgf (fun ω : GΩ => ω (t, (j : ℕ))) gμ (c * w j) := by
      simp only [mgf, mul_assoc]
    rw [h1, mgf_gaussianReal
      ⟨(measurable_pi_apply (t, (j : ℕ))).aemeasurable, hlaw (t, (j : ℕ))⟩]
    simp
  have hsumfun : ∫⁻ ω : GΩ, ENNReal.ofReal (Real.exp (c * ∑ j : Fin m, w j * ω (t, (j : ℕ)))) ∂gμ =
      ∫⁻ ω : GΩ, ENNReal.ofReal (Real.exp (c * (∑ j ∈ (Finset.univ : Finset (Fin m)),
        fun ω : GΩ => w j * ω (t, (j : ℕ))) ω)) ∂gμ :=
    lintegral_congr fun ω => by simp [Finset.sum_apply]
  have hint : Integrable (fun ω => Real.exp (c * (∑ j ∈ (Finset.univ : Finset (Fin m)),
      fun ω : GΩ => w j * ω (t, (j : ℕ))) ω)) gμ :=
    hYind.integrable_exp_mul_sum hYmeas (fun j _ => hintj j)
  have hmgf : mgf (∑ j ∈ (Finset.univ : Finset (Fin m)),
      fun ω : GΩ => w j * ω (t, (j : ℕ))) gμ c =
        ∏ j : Fin m, mgf (fun ω : GΩ => w j * ω (t, (j : ℕ))) gμ c :=
    hYind.mgf_sum hYmeas Finset.univ
  rw [hsumfun, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have hm : ∫ ω, Real.exp (c * (∑ j ∈ (Finset.univ : Finset (Fin m)),
      fun ω : GΩ => w j * ω (t, (j : ℕ))) ω) ∂gμ =
        mgf (∑ j ∈ (Finset.univ : Finset (Fin m)),
          fun ω : GΩ => w j * ω (t, (j : ℕ))) gμ c := rfl
  rw [hm, hmgf, Finset.prod_congr rfl (fun j _ => hmgfj j), ← Real.exp_sum,
    Real.sq_sqrt (dotProduct_self_nonneg' w)]
  congr 1
  unfold dotProduct
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

open scoped MatrixOrder in
/-- A positive semidefinite matrix is a Gram matrix `Bᵀ B`. -/
lemma exists_factor {m : Type*} [Fintype m] [DecidableEq m] {C : Matrix m m ℝ}
    (hC : C.PosSemidef) : ∃ B : Matrix m m ℝ, C = Bᵀ * B := by
  refine ⟨CFC.sqrt C, ?_⟩
  have h1 : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have h2 : (CFC.sqrt C)ᴴ = CFC.sqrt C := (CFC.sqrt_nonneg C).posSemidef.isHermitian
  rw [conjTranspose_eq_transpose_of_trivial] at h2
  rw [h2, h1]

/-- A factor `F_p` of the proxy, `C_p = F_pᵀ F_p`. -/
noncomputable def fac (K : PanelCatG P r) (p : P) :
    Matrix (Fin (K.msz p)) (Fin (K.msz p)) ℝ :=
  Classical.choose (exists_factor (K.hC p).posSemidef)

lemma fac_spec (K : PanelCatG P r) (p : P) : K.Cm p = (fac K p)ᵀ * fac K p :=
  Classical.choose_spec (exists_factor (K.hC p).posSemidef)

/-- The `N(0, C_p)` noise vector `F_pᵀ g` built from standard normal coordinates `g`
(padded with zeros beyond the panel size). -/
noncomputable def gaussNoise (K : PanelCatG P r) (p : P) (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  if h : i < K.msz p then ∑ j : Fin (K.msz p), fac K p j ⟨i, h⟩ * g j else 0

/-- The raw noise of panel number `t` in the Gaussian instance: `η_t = F_{p_t}ᵀ g_t`,
`g_t` = row `t` of the array.  Given the past, `η_t ~ N(0, C_{p_t})`. -/
noncomputable def gaussEta (K : PanelCatG P r) (pt : ℕ → GΩ → P) (t : ℕ) (ω : GΩ) (i : ℕ) : ℝ :=
  gaussNoise K (pt t ω) (fun j => ω (t, j)) i

lemma gaussNoise_dot (K : PanelCatG P r) (p : P) (u : Fin (K.msz p) → ℝ) (g : ℕ → ℝ) :
    ∑ i : Fin (K.msz p), u i * gaussNoise K p g i =
      ∑ j : Fin (K.msz p), (fac K p *ᵥ u) j * g j := by
  have h1 : ∀ i : Fin (K.msz p), gaussNoise K p g i =
      ∑ j : Fin (K.msz p), fac K p j i * g j := by
    intro i
    unfold gaussNoise
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  simp only [h1, Finset.mul_sum, mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma fac_quad (K : PanelCatG P r) (p : P) (u : Fin (K.msz p) → ℝ) :
    (fac K p *ᵥ u) ⬝ᵥ (fac K p *ᵥ u) = u ⬝ᵥ K.Cm p *ᵥ u := by
  rw [fac_spec K p, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]

/-- **Satisfiability of the noise contract of `prop:panel-confidence`: independent
`N(0, C_p)` Gaussian panels with an arbitrary adaptive schedule.**  On the product space of
independent standard normals, for any catalogue and any predictable panel choice `p_t`
(a function of the earlier rows), the noise `η_t = F_{p_t}ᵀ g_t` satisfies the integrated
joint sub-Gaussian contract `hsub` of `CloseV13.panel_radius_whp` (with equality of the
moment generating functions). -/
theorem gauss_panel_hsub [MeasurableSpace P] [MeasurableSingletonClass P] (K : PanelCatG P r)
    (pt : ℕ → GΩ → P) (hpt : ∀ t, Measurable[gFil t] (pt t))
    (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set GΩ) (hA : MeasurableSet[gFil t] A) :
    ∫⁻ ω in A ∩ {ω | pt t ω = p0},
        ENNReal.ofReal (Real.exp (∑ i, u i * gaussEta K pt t ω i)) ∂gμ ≤
      ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) * gμ (A ∩ {ω | pt t ω = p0}) := by
  have hE : MeasurableSet[gFil t] (A ∩ {ω | pt t ω = p0}) :=
    hA.inter (hpt t (measurableSet_singleton p0))
  have h := gauss_row_condSubG t (K.msz p0) (fac K p0 *ᵥ u) 1 _ hE
  rw [Real.sq_sqrt (dotProduct_self_nonneg' _), fac_quad, one_pow, one_mul] at h
  refine le_trans (le_of_eq ?_) h
  refine setLIntegral_congr_fun (gFil.le t _ hE) fun ω hω => ?_
  have hp : pt t ω = p0 := hω.2
  show ENNReal.ofReal (Real.exp (∑ i, u i * gaussEta K pt t ω i)) = _
  unfold gaussEta
  rw [hp, gaussNoise_dot, one_mul]

lemma measurable_gaussEta [Countable P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (K : PanelCatG P r) (pt : ℕ → GΩ → P) (hpt : ∀ t, Measurable[gFil t] (pt t)) (t i : ℕ) :
    Measurable[gFil (t + 1)] (fun ω => gaussEta K pt t ω i) := by
  have h1 : Measurable fun q : P × (ℕ → ℝ) => gaussNoise K q.1 q.2 i :=
    measurable_from_prod_countable_right fun p => by
      show Measurable fun g : ℕ → ℝ => gaussNoise K p g i
      unfold gaussNoise
      split_ifs with h
      · exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply _)
      · exact measurable_const
  have h2a : Measurable[gFil (t + 1)] (pt t) :=
    (hpt t).mono (gFil.mono (Nat.le_succ t)) le_rfl
  have h2b : Measurable[gFil (t + 1)] (fun (ω : GΩ) (j : ℕ) => ω (t, j)) :=
    (@measurable_pi_iff GΩ ℕ (fun _ => ℝ) (gFil (t + 1)) _ _).mpr fun j =>
      measurable_coord_gFil (σ := (t, j)) (Nat.lt_succ_self t)
  have h2 : Measurable[gFil (t + 1)] fun ω : GΩ => (pt t ω, fun j : ℕ => ω (t, j)) :=
    h2a.prodMk h2b
  exact h1.comp h2

/-- **`eq:panel-radius` holds for independent `N(0, C_p)` Gaussian panels with an adaptive
schedule**: every hypothesis of `CloseV13.panel_radius_whp` is discharged on the Gaussian
product space, for an arbitrary finite catalogue with general joint proxies, an arbitrary
predictable panel schedule, arbitrary nuisance offsets and `‖ξ - ξ₀‖ ≤ R`.  This is a
genuine instance of the noise contract (non-degenerate noise with covariance exactly
`C_{p_t}`). -/
theorem gauss_panel_radius_whp [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (K : PanelCatG P r) {lam δ R : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hR : 0 ≤ R)
    (pt : ℕ → GΩ → P) (hpt : ∀ t, Measurable[gFil t] (pt t))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → GΩ → ℝ) :
    gμ {ω | ∃ n : ℕ, K.beta lam δ R pt n ω <
        Real.sqrt ((K.est lam pt (gaussEta K pt) ξ ξ0 hoff n ω - ξ) ⬝ᵥ
          K.G lam pt n ω *ᵥ (K.est lam pt (gaussEta K pt) ξ ξ0 hoff n ω - ξ))} ≤
      ENNReal.ofReal δ :=
  panel_radius_whp K gFil hlam hδ hR pt hpt (gaussEta K pt)
    (fun t i => measurable_gaussEta K pt hpt t i) (gauss_panel_hsub K pt hpt) ξ ξ0 hξ hoff

end Gauss

/-! ### Checkpoint protocols as state machines: moves, measurement counts, blocks -/

section Machine

/-- A step of a checkpoint protocol: `stop` (the stopping check passed), `first x` (a
checkpoint accepted the query / panel `x` through its gate and measured it), `more x` (a
further measurement of the current block, taken without a new checkpoint), `expand v` (a
checkpoint expanded the frontier node `v`). -/
inductive Move (Q Nd : Type*) where
  | stop : Move Q Nd
  | first (x : Q) : Move Q Nd
  | more (x : Q) : Move Q Nd
  | expand (v : Nd) : Move Q Nd

namespace Move

variable {Q Nd : Type*}

/-- The step is a measurement. -/
def isMeas : Move Q Nd → Prop
  | first _ => True
  | more _ => True
  | _ => False

/-- The step is the first (gate-accepted) measurement of a block. -/
def isFirst : Move Q Nd → Prop
  | first _ => True
  | _ => False

/-- The step is a follow-up measurement of a block. -/
def isMore : Move Q Nd → Prop
  | more _ => True
  | _ => False

/-- The value `f x` attached to the query of a measurement step (`z` for other steps). -/
def val {α : Type*} (f : Q → α) (z : α) : Move Q Nd → α
  | first x => f x
  | more x => f x
  | _ => z

/-- The node expanded by an expansion step. -/
def node : Move Q Nd → Option Nd
  | expand v => some v
  | _ => none

instance (m : Move Q Nd) : Decidable m.isMeas := by
  cases m <;> simp only [isMeas] <;> infer_instance

lemma isFirst.isMeas {m : Move Q Nd} (h : m.isFirst) : m.isMeas := by
  cases m <;> simp_all [isFirst, Move.isMeas]

lemma isFirst_iff {m : Move Q Nd} : m.isFirst ↔ ∃ x, m = first x := by
  cases m <;> simp [isFirst]

lemma val_of_meas {α : Type*} (f : Q → α) (z : α) (d : Q) {m : Move Q Nd} (h : m.isMeas) :
    m.val f z = f (m.val id d) := by
  cases m <;> simp_all [val, Move.isMeas]

lemma val_of_not {α : Type*} (f : Q → α) (z : α) {m : Move Q Nd} (h : ¬ m.isMeas) :
    m.val f z = z := by
  cases m <;> simp_all [val, Move.isMeas]

lemma eq_expand_of {m : Move Q Nd} (h1 : m ≠ stop) (h2 : ¬ m.isMeas) : ∃ v, m = expand v := by
  cases m <;> simp_all [Move.isMeas]

end Move

variable {Q Nd : Type*} (mv : ℕ → Move Q Nd)

/-- The number of measurements among the first `i` steps of a run. -/
def mcount (i : ℕ) : ℕ := Nat.count (fun s => (mv s).isMeas) i

/-- The step at which measurement number `j` is taken. -/
noncomputable def menum (j : ℕ) : ℕ := Nat.nth (fun s => (mv s).isMeas) j

/-- The query (terminal / panel) of measurement number `j`. -/
noncomputable def mq [Inhabited Q] (j : ℕ) : Q := (mv (menum mv j)).val id default

lemma mcount_zero : mcount mv 0 = 0 := Nat.count_zero _

lemma mcount_succ_of_meas {i : ℕ} (h : (mv i).isMeas) : mcount mv (i + 1) = mcount mv i + 1 := by
  unfold mcount
  rw [Nat.count_succ]
  simp [h]

lemma mcount_succ_of_not {i : ℕ} (h : ¬ (mv i).isMeas) : mcount mv (i + 1) = mcount mv i := by
  unfold mcount
  rw [Nat.count_succ]
  simp [h]

lemma mcount_mono {i i' : ℕ} (h : i ≤ i') : mcount mv i ≤ mcount mv i' :=
  Nat.count_monotone _ h

lemma mcount_add_le (f d : ℕ) : mcount mv (f + d) ≤ mcount mv f + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hm : (mv (f + d)).isMeas
    · rw [← add_assoc, mcount_succ_of_meas mv hm]
      omega
    · rw [← add_assoc, mcount_succ_of_not mv hm]
      omega

lemma mcount_lt_of_meas {i T : ℕ} (hi : i < T) (h : (mv i).isMeas) :
    mcount mv i < mcount mv T := by
  have h1 := mcount_succ_of_meas mv h
  have h2 := mcount_mono mv (show i + 1 ≤ T from hi)
  omega

lemma menum_mcount {i : ℕ} (h : (mv i).isMeas) : menum mv (mcount mv i) = i :=
  Nat.nth_count h

lemma mq_mcount [Inhabited Q] {i : ℕ} {x : Q} (h : mv i = .first x) :
    mq mv (mcount mv i) = x := by
  have hm : (mv i).isMeas := by rw [h]; trivial
  unfold mq
  rw [menum_mcount mv hm, h]
  rfl

lemma exists_step_of_lt_mcount {j T : ℕ} (h : j < mcount mv T) :
    ∃ i < T, (mv i).isMeas ∧ mcount mv i = j := by
  induction T with
  | zero => simp [mcount_zero] at h
  | succ T ih =>
    by_cases hm : (mv T).isMeas
    · rw [mcount_succ_of_meas mv hm] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
      · obtain ⟨i, hi, h2⟩ := ih h1
        exact ⟨i, by omega, h2⟩
      · exact ⟨T, Nat.lt_succ_self T, hm, h1.symm⟩
    · rw [mcount_succ_of_not mv hm] at h
      obtain ⟨i, hi, h2⟩ := ih h
      exact ⟨i, by omega, h2⟩

/-- A sum over the measurement steps of a prefix is the sum over measurement numbers. -/
lemma runSum_eq [Inhabited Q] {M : Type*} [AddCommMonoid M] (inc : Q → M) (i : ℕ) :
    ∑ s ∈ range i, (mv s).val inc 0 = ∑ j ∈ range (mcount mv i), inc (mq mv j) := by
  induction i with
  | zero => simp [mcount_zero]
  | succ i ih =>
    rw [sum_range_succ, ih]
    by_cases hm : (mv i).isMeas
    · rw [mcount_succ_of_meas mv hm, sum_range_succ]
      congr 1
      unfold mq
      rw [menum_mcount mv hm]
      exact Move.val_of_meas inc 0 default hm
    · rw [mcount_succ_of_not mv hm, Move.val_of_not inc 0 hm, add_zero]

/-- **Pigeonhole for one-time expansions.**  In a prefix of `T` steps without a stop in
which every expansion is fresh, at most `|Nd|` steps are expansions:
`T ≤ (number of measurements) + |Nd|`. -/
lemma steps_le [Fintype Nd] {T : ℕ} (hns : ∀ i < T, mv i ≠ .stop)
    (hfresh : ∀ i < T, ∀ j < i, ∀ v, mv i = .expand v → mv j ≠ .expand v) :
    T ≤ mcount mv T + Fintype.card Nd := by
  have h1 : mcount mv T = ((range T).filter fun s => (mv s).isMeas).card :=
    Nat.count_eq_card_filter_range _ _
  have h2 : ((range T).filter fun s => (mv s).isMeas).card +
      ((range T).filter fun s => ¬ (mv s).isMeas).card = T := by
    rw [Finset.card_filter_add_card_filter_not, card_range]
  have hex : ∀ s ∈ (range T).filter fun s => ¬ (mv s).isMeas, ∃ v, mv s = .expand v := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    exact Move.eq_expand_of (hns s (mem_range.mp hs1)) hs2
  have h3 : ((range T).filter fun s => ¬ (mv s).isMeas).card ≤
      ((Finset.univ : Finset Nd).map ⟨some, Option.some_injective _⟩).card := by
    refine Finset.card_le_card_of_injOn (fun s => (mv s).node) ?_ ?_
    · intro s hs
      obtain ⟨v, hv⟩ := hex s hs
      show (mv s).node ∈ _
      rw [hv]
      exact Finset.mem_map.mpr ⟨v, mem_univ v, rfl⟩
    · intro s1 hs1 s2 hs2 heq
      obtain ⟨v1, hv1⟩ := hex s1 hs1
      obtain ⟨v2, hv2⟩ := hex s2 hs2
      have hlt1 := mem_range.mp (mem_filter.mp hs1).1
      have hlt2 := mem_range.mp (mem_filter.mp hs2).1
      have hv : v1 = v2 := by
        have : (mv s1).node = (mv s2).node := heq
        rw [hv1, hv2] at this
        exact Option.some.inj this
      subst hv
      rcases Nat.lt_trichotomy s1 s2 with h | h | h
      · exact absurd hv1 (hfresh s2 hlt2 s1 h v1 hv2)
      · exact h
      · exact absurd hv2 (hfresh s1 hlt1 s2 h v1 hv1)
  rw [Finset.card_map, Finset.card_univ] at h3
  omega

/-- The measurement number of the first query of the block containing measurement `j`. -/
noncomputable def blockOf (H j : ℕ) : ℕ := by
  classical
  exact if h : ∃ f, f ≤ menum mv j ∧ (mv f).isFirst ∧ menum mv j < f + H
    then mcount mv (Classical.choose h) else 0

lemma blockOf_spec {H j : ℕ} (h : ∃ f, f ≤ menum mv j ∧ (mv f).isFirst ∧ menum mv j < f + H) :
    ∃ f, (f ≤ menum mv j ∧ (mv f).isFirst ∧ menum mv j < f + H) ∧
      blockOf mv H j = mcount mv f := by
  unfold blockOf
  split_ifs
  exact ⟨Classical.choose h, Classical.choose_spec h, rfl⟩

/-- **Blocks in measurement numbering.**  If every measurement step `i < T` lies within `H`
steps after a first (gate-accepted) step `f ≤ i`, the measurements of the prefix are grouped
into blocks as required by `v13_b_cost` / `panel_cost`: there are a set `F` of first-query
numbers and a block map `g` with `g j ∈ F`, `g j ≤ j < g j + H`. -/
lemma block_transfer (H T : ℕ)
    (hblk : ∀ i < T, (mv i).isMeas → ∃ f, f ≤ i ∧ (mv f).isFirst ∧ i < f + H) :
    ∃ (F : Finset ℕ) (g : ℕ → ℕ), F ⊆ range (mcount mv T) ∧
      (∀ j < mcount mv T, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) ∧
      ∀ f ∈ F, ∃ i < T, (mv i).isFirst ∧ mcount mv i = f := by
  classical
  refine ⟨((range T).filter fun i => (mv i).isFirst).image (mcount mv), blockOf mv H,
    ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
    exact mem_range.mpr (mcount_lt_of_meas mv (mem_range.mp hi1) hi2.isMeas)
  · intro j hj
    obtain ⟨i, hi, hm, rfl⟩ := exists_step_of_lt_mcount mv hj
    have he := menum_mcount mv hm
    have h := hblk i hi hm
    rw [← he] at h
    obtain ⟨f, ⟨h1, h2, h3⟩, hg⟩ := blockOf_spec mv h
    rw [he] at h1 h3
    rw [hg]
    refine ⟨mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_range.mpr (by omega), h2⟩, rfl⟩,
      mcount_mono mv h1, ?_⟩
    have := mcount_add_le mv f (i - f)
    rw [Nat.add_sub_cancel' h1] at this
    omega
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
    exact ⟨i, mem_range.mp hi1, hi2, rfl⟩

end Machine

/-! ### The contrast safeguard of `v13-b-termination` as a state machine -/

section VMachine

open scoped ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {Nd : Type*}

/-- The fixed data of a run of the validated contrast safeguard (Section `v13-b-protocol`):
initial precision `V₀ ⪰ λ I`, recorded features and costs of the nodes of the finite
canonical DAG (used for revealed terminals only), accuracy `ε`, block length `H`, and the
analysis quantities `L²`, `c_min`, `c_max`, `B₀`, `B₁` of Theorem `v13-b-termination`. -/
structure VProto (n Nd : Type*) [Fintype n] [DecidableEq n] where
  V0 : Matrix n n ℝ
  lam : ℝ
  Lsq : ℝ
  cmin : ℝ
  cmax : ℝ
  ε : ℝ
  B0 : ℝ
  B1 : ℝ
  H : ℕ
  feat : Nd → n → ℝ
  cost : Nd → ℝ
  hV0 : Coercive V0 lam
  hlam : 0 < lam
  hL : 0 ≤ Lsq
  hcmin : 0 < cmin
  hcost : ∀ x, cmin ≤ cost x ∧ cost x ≤ cmax
  hfeat : ∀ x, feat x ⬝ᵥ feat x ≤ Lsq
  hε : 0 < ε
  hB0 : 0 < B0
  hB1 : 0 ≤ B1
  hH : 0 < H

/-- The data computed at a checkpoint: verified radius `b`, local maxima `c_max,t`,
`ν_max,t`, a basis `W` of the revealed contrast space, the current cover `cov` (outside
cover together with the leader), its revealed terminals `term` (the other cover nodes are
expandable frontier nodes), the leader `y`, verified upper bounds `U`, estimated mean
differences `dm` and certified lower rate endpoints `L`. -/
structure VCk (n Nd : Type*) where
  b : ℝ
  cmt : ℝ
  νmt : ℝ
  r : ℕ
  W : Matrix n (Fin r) ℝ
  cov : Nd → Prop
  term : Nd → Prop
  y : Nd
  U : Nd → ℝ
  dm : Nd → ℝ
  L : Nd → ℝ

namespace VProto

variable (S : VProto n Nd)

/-- The precision matrix before step `i`: `V₀` plus the rank-one updates of the measurement
steps `< i` (expansions do not change it). -/
noncomputable def runV (mv : ℕ → Move Nd Nd) (i : ℕ) : Matrix n n ℝ :=
  S.V0 + ∑ s ∈ range i, (mv s).val (fun x => vecMulVec (S.feat x) (S.feat x)) 0

/-- The gate threshold `T_t = a_*² / (4 b_t² c_max,t (1 + ν_max,t))`, `a_* = 3ε/4`. -/
noncomputable def gateT (D : VCk n Nd) : ℝ := floorT (3 * S.ε / 4) D.b D.cmt D.νmt

/-- The uniform sample bound `256 K_d²` of `eq. v13-b-K`. -/
noncomputable def Nmax : ℝ :=
  256 * (8 * S.H * S.cmax ^ 2 * (1 + S.Lsq / S.lam) * (S.B0 + S.B1) /
    (S.cmin ^ 2 * (3 * S.ε / 4) ^ 2) *
      (Fintype.card n * (1 + Real.log (1 + S.Lsq / S.lam)))) ^ 2

lemma Nmax_nonneg : 0 ≤ S.Nmax := by
  unfold Nmax
  positivity

/-- **The validated checkpoint contract** of the protocol, at precision `V`, after `nm`
measurements, when the nodes `expd` have been expanded: positive radius with
`b² ≤ B₀ + B₁ log (1 + n)`; an independent contrast basis containing `φ_z - φ_y` for every
cover terminal; local cost and leverage maxima; singleton caps of excess at most `ε/8`;
approximate leader (`m_z - m_y ≤ ε/8`); rate enclosures of width at most `T_t/8`; and
one-time expansions (an expanded node is no longer a frontier node of the cover). -/
structure CkValid (D : VCk n Nd) (V : Matrix n n ℝ) (nm : ℕ) (expd : Nd → Prop) : Prop where
  hy : D.cov D.y ∧ D.term D.y
  hb : 0 < D.b
  hgrow : D.b ^ 2 ≤ S.B0 + S.B1 * Real.log (1 + (nm : ℝ))
  hW : Function.Injective D.W.mulVec
  hc : ∀ x, D.cov x → D.term x → S.cost x ≤ D.cmt
  hcm : D.cmt ≤ S.cmax
  hν : ∀ x, D.cov x → D.term x → qinv V (S.feat x) ≤ D.νmt
  hνm : D.νmt ≤ S.Lsq / S.lam
  hS : ∀ z, D.cov z → D.term z → S.feat z - S.feat D.y ∈ Set.range D.W.mulVec
  hcap : ∀ z, D.cov z → D.term z →
    D.U z ≤ D.dm z + D.b * Real.sqrt (qinv V (S.feat z - S.feat D.y)) + S.ε / 8
  hlead : ∀ z, D.cov z → D.term z → D.dm z ≤ S.ε / 8
  hL : ∀ x, D.cov x → D.term x → D.L x ≤ crate V D.W (S.feat x) (S.cost x) ∧
    crate V D.W (S.feat x) (S.cost x) - D.L x ≤ S.gateT D / 8
  hfresh : ∀ v, expd v → ¬ (D.cov v ∧ ¬ D.term v)

/-- The moves a checkpoint may take: stop when every cover bound is at most `ε`; otherwise
measure a revealed terminal whose certified lower rate passes the gate `T_t/2`, or expand an
active frontier node. -/
def Enabled (D : VCk n Nd) : Move Nd Nd → Prop
  | .stop => ∀ z, D.cov z → D.U z ≤ S.ε
  | .first x => (∃ z, D.cov z ∧ S.ε < D.U z) ∧ D.cov x ∧ D.term x ∧ S.gateT D / 2 ≤ D.L x
  | .expand z => D.cov z ∧ ¬ D.term z ∧ S.ε < D.U z
  | .more _ => False

/-- **Legality of step `i` of a run** (`mv` the moves, `ck` the checkpoint data): a
follow-up measurement lies within `H` steps of the first query of its block; every other
step is taken at a checkpoint whose data obey the contract `CkValid` at the current state
(precision `runV`, measurement count, set of expanded nodes) and is enabled there. -/
def LegalAt (mv : ℕ → Move Nd Nd) (ck : ℕ → VCk n Nd) (i : ℕ) : Prop :=
  ((mv i).isMore → ∃ f, f ≤ i ∧ (mv f).isFirst ∧ i < f + S.H) ∧
  (¬ (mv i).isMore → S.CkValid (ck i) (S.runV mv i) (mcount mv i)
      (fun v => ∃ j < i, mv j = .expand v) ∧ S.Enabled (ck i) (mv i))

lemma runV_eq_dsg [Inhabited Nd] (mv : ℕ → Move Nd Nd) (i : ℕ) :
    S.runV mv i = dsg S.V0 (fun j => S.feat (mq mv j)) (mcount mv i) := by
  unfold runV dsg
  rw [runSum_eq mv (fun x => vecMulVec (S.feat x) (S.feat x)) i]

lemma runV_coercive [Inhabited Nd] (mv : ℕ → Move Nd Nd) (i : ℕ) :
    Coercive (S.runV mv i) S.lam := by
  rw [S.runV_eq_dsg]
  exact dsg_coercive S.hV0 _ _

/-- **Theorem `v13-b-termination`, "there is a legal next step", in the state machine**:
at every checkpoint whose data obey the contract, some move is enabled (the protocol is
never stuck).  This is `CloseV13.v13_b_legal_next_step` on the current cover. -/
theorem progress (D : VCk n Nd) {V : Matrix n n ℝ} (hV : Coercive V S.lam) {nm : ℕ}
    {expd : Nd → Prop} (hD : S.CkValid D V nm expd) :
    S.Enabled D .stop ∨ (∃ x, S.Enabled D (.first x)) ∨ ∃ z, S.Enabled D (.expand z) := by
  classical
  by_cases hstop : ∀ z, D.cov z → D.U z ≤ S.ε
  · exact Or.inl hstop
  have hact : ∃ z, D.cov z ∧ S.ε < D.U z := by
    by_contra hne
    exact hstop fun z hz => not_lt.mp fun h => hne ⟨z, hz, h⟩
  have h := (v13_b_legal_next_step hV S.hlam (W := D.W) hD.hW
    (Nd := {z : Nd // D.cov z}) (fun z => D.term z.1) (fun z => S.feat z.1)
    (fun z => S.cost z.1) ⟨D.y, hD.hy.1⟩ hD.hy.2 S.hε hD.hb
    (fun x hx => ⟨S.hcmin.trans_le (S.hcost x.1).1, hD.hc x.1 x.2 hx⟩)
    (fun x hx => hD.hν x.1 x.2 hx) (fun z hz => hD.hS z.1 z.2 hz)
    (fun z => D.U z.1) (fun z => D.dm z.1) (fun z hz => hD.hcap z.1 z.2 hz)
    (fun z hz => hD.hlead z.1 z.2 hz)
    (fun x => if D.term x.1 then D.L x.1 else crate V D.W (S.feat x.1) (S.cost x.1))
    (fun x => by
      by_cases hx : D.term x.1
      · simp only [hx, ↓reduceIte]; exact (hD.hL x.1 x.2 hx).1
      · simp only [hx, ↓reduceIte]; exact le_rfl)
    (fun x => by
      by_cases hx : D.term x.1
      · simp only [hx, ↓reduceIte]; exact (hD.hL x.1 x.2 hx).2
      · simp only [hx, ↓reduceIte, sub_self]
        have hcm : 0 < D.cmt := (S.hcmin.trans_le (S.hcost D.y).1).trans_le
          (hD.hc D.y hD.hy.1 hD.hy.2)
        have hνm : 0 ≤ D.νmt := (hV.qinv_nonneg S.hlam (S.feat D.y)).trans
          (hD.hν D.y hD.hy.1 hD.hy.2)
        have hb := hD.hb
        have hε := S.hε
        unfold floorT
        positivity)).2.2
  rcases h with h | ⟨x, hx, hg⟩ | ⟨z, hz, hU⟩
  · exact absurd (fun z hz => h ⟨z, hz⟩) hstop
  · simp only [hx, ↓reduceIte] at hg
    exact Or.inr (Or.inl ⟨x.1, hact, x.2, hx, hg⟩)
  · exact Or.inr (Or.inr ⟨z.1, z.2, hz, hU⟩)

/-- What a gate-accepted first query contributes to the termination argument. -/
lemma gate_of_first [Inhabited Nd] {mv : ℕ → Move Nd Nd} {ck : ℕ → VCk n Nd} {i : ℕ} {x : Nd}
    (hi : S.LegalAt mv ck i) (hx : mv i = .first x) :
    Function.Injective (ck i).W.mulVec ∧
    (0 < (ck i).b ∧ (ck i).b ^ 2 ≤ S.B0 + S.B1 * Real.log (1 + (mcount mv i : ℝ))) ∧
    (0 < (ck i).cmt ∧ (ck i).cmt ≤ S.cmax) ∧
    (0 ≤ (ck i).νmt ∧ (ck i).νmt ≤ S.Lsq / S.lam) ∧
    (3 * S.ε / 4) ^ 2 / (4 * (ck i).b ^ 2 * (ck i).cmt * (1 + (ck i).νmt)) / 2 ≤
      crate (S.runV mv i) (ck i).W (S.feat x) (S.cost x) := by
  have hnm : ¬ (mv i).isMore := by rw [hx]; exact fun h => h
  obtain ⟨hD, hE⟩ := hi.2 hnm
  rw [hx] at hE
  obtain ⟨-, hcov, hterm, hgate⟩ := hE
  have hV := S.runV_coercive mv i
  refine ⟨hD.hW, ⟨hD.hb, hD.hgrow⟩,
    ⟨(S.hcmin.trans_le (S.hcost (ck i).y).1).trans_le (hD.hc _ hD.hy.1 hD.hy.2), hD.hcm⟩,
    ⟨(hV.qinv_nonneg S.hlam (S.feat (ck i).y)).trans (hD.hν _ hD.hy.1 hD.hy.2), hD.hνm⟩, ?_⟩
  exact hgate.trans (hD.hL x hcov hterm).1

/-- Expansions of a legal run are fresh (one-time). -/
lemma fresh_of_legal {mv : ℕ → Move Nd Nd} {ck : ℕ → VCk n Nd} {i : ℕ}
    (hi : S.LegalAt mv ck i) (j : ℕ) (hj : j < i) (v : Nd) (hv : mv i = .expand v) :
    mv j ≠ .expand v := by
  intro hjv
  have hnm : ¬ (mv i).isMore := by rw [hv]; exact fun h => h
  obtain ⟨hD, hE⟩ := hi.2 hnm
  rw [hv] at hE
  exact hD.hfresh v ⟨j, hj, hjv⟩ ⟨hE.1, hE.2.1⟩

/-- Transfer of a legal prefix to measurement numbering (the hypotheses of `v13_b_cost`
and `v13_b_sample_bound`). -/
lemma prefix_core [Inhabited Nd] (mv : ℕ → Move Nd Nd) (ck : ℕ → VCk n Nd) (T : ℕ)
    (hleg : ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i) :
    ∃ (F : Finset ℕ) (g : ℕ → ℕ), F ⊆ range (mcount mv T) ∧
      (∀ j < mcount mv T, g j ∈ F ∧ g j ≤ j ∧ j < g j + S.H) ∧
      ∀ f ∈ F, Function.Injective (ck (menum mv f)).W.mulVec ∧
        (0 < (ck (menum mv f)).b ∧ (ck (menum mv f)).b ^ 2 ≤
          S.B0 + S.B1 * Real.log (1 + (mcount mv T : ℝ))) ∧
        (0 < (ck (menum mv f)).cmt ∧ (ck (menum mv f)).cmt ≤ S.cmax) ∧
        (0 ≤ (ck (menum mv f)).νmt ∧ (ck (menum mv f)).νmt ≤ S.Lsq / S.lam) ∧
        (3 * S.ε / 4) ^ 2 / (4 * (ck (menum mv f)).b ^ 2 * (ck (menum mv f)).cmt *
            (1 + (ck (menum mv f)).νmt)) / 2 ≤
          crate (dsg S.V0 (fun j => S.feat (mq mv j)) f) (ck (menum mv f)).W
            (S.feat (mq mv f)) (S.cost (mq mv f)) ∧
        ∃ i < T, (mv i).isFirst ∧ menum mv f = i := by
  have hblk : ∀ i < T, (mv i).isMeas → ∃ f, f ≤ i ∧ (mv f).isFirst ∧ i < f + S.H := by
    intro i hi hm
    by_cases hmore : (mv i).isMore
    · exact (hleg i hi).2.1 hmore
    · have hfirst : (mv i).isFirst := by
        cases hmi : mv i <;> simp_all [Move.isMeas, Move.isMore, Move.isFirst]
      have hH := S.hH
      exact ⟨i, le_rfl, hfirst, by omega⟩
  obtain ⟨F, g, hF, hg, hFi⟩ := block_transfer mv S.H T hblk
  refine ⟨F, g, hF, hg, fun f hf => ?_⟩
  obtain ⟨i, hi, hfirst, rfl⟩ := hFi f hf
  have he := menum_mcount mv hfirst.isMeas
  obtain ⟨x, hx⟩ := Move.isFirst_iff.mp hfirst
  have hq := mq_mcount mv hx
  have G := S.gate_of_first (hleg i hi).2 hx
  have hmono : S.B0 + S.B1 * Real.log (1 + (mcount mv i : ℝ)) ≤
      S.B0 + S.B1 * Real.log (1 + (mcount mv T : ℝ)) := by
    have h1 : (mcount mv i : ℝ) ≤ mcount mv T := by exact_mod_cast mcount_mono mv hi.le
    have h0 : (0 : ℝ) ≤ mcount mv i := Nat.cast_nonneg _
    have := Real.log_le_log (by linarith : (0 : ℝ) < 1 + mcount mv i)
      (by linarith : (1 : ℝ) + mcount mv i ≤ 1 + mcount mv T)
    nlinarith [S.hB1]
  rw [he, hq, ← S.runV_eq_dsg]
  exact ⟨G.1, ⟨G.2.1.1, G.2.1.2.trans hmono⟩, G.2.2.1, G.2.2.2.1, G.2.2.2.2, i, hi, hfirst, rfl⟩

end VProto

end VMachine

section VRun

open scoped ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {Nd : Type*}

namespace VProto

variable (S : VProto n Nd)

/-- **`eq. v13-b-cost` for a legal run prefix.**  For a prefix of `T` legal steps (no stop
before `T`), the measurement oracle cost satisfies
`C_meas ≤ 8 H c_max² (1 + Λ) b̄² / (c_min a_*²) · k_* log (1 + n Λ)`, where `n` is the number
of measurements of the prefix, `b̄` bounds the radii of its measurement checkpoints and `k_*`
is the rank of any space containing the contrast spaces used at them.  This is
`NewV13b.v13_b_cost`, whose block structure and gate hypotheses are derived from the state
machine. -/
theorem prefix_cost [Inhabited Nd] {mv : ℕ → Move Nd Nd} {ck : ℕ → VCk n Nd} {T : ℕ}
    (hleg : ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i)
    {k : Type*} [Fintype k] [DecidableEq k] {Ws : Matrix n k ℝ}
    (hWs : Function.Injective Ws.mulVec)
    (hsub : ∀ i < T, (mv i).isFirst → Set.range (ck i).W.mulVec ⊆ Set.range Ws.mulVec)
    {bbar : ℝ} (hbb : ∀ i < T, (mv i).isFirst → (ck i).b ≤ bbar) :
    ∑ s ∈ range T, (mv s).val S.cost 0 ≤
      8 * S.H * S.cmax ^ 2 * (1 + S.Lsq / S.lam) * bbar ^ 2 / (S.cmin * (3 * S.ε / 4) ^ 2) *
        (Fintype.card k * Real.log (1 + mcount mv T * S.Lsq / S.lam)) := by
  obtain ⟨F, g, hF, hg, hfacts⟩ := S.prefix_core mv ck T hleg
  have ha : 0 < 3 * S.ε / 4 := by have := S.hε; positivity
  rw [runSum_eq mv S.cost T]
  exact v13_b_cost S.hV0 S.hlam S.hL (fun j => S.feat (mq mv j)) (mcount mv T)
    (fun j _ => S.hfeat _) hWs F hF (fun j => (ck (menum mv j)).r)
    (fun j => (ck (menum mv j)).W) (fun f hf => (hfacts f hf).1)
    (fun f hf => by
      obtain ⟨i, hi, hfi, hmen⟩ := (hfacts f hf).2.2.2.2.2
      rw [hmen]
      exact hsub i hi hfi)
    (fun j => S.cost (mq mv j)) S.hcmin (fun j _ => S.hcost _) S.H g hg ha
    (fun j => (ck (menum mv j)).b) (fun j => (ck (menum mv j)).cmt)
    (fun j => (ck (menum mv j)).νmt)
    (fun f hf => ⟨(hfacts f hf).2.1.1, by
      obtain ⟨i, hi, hfi, hmen⟩ := (hfacts f hf).2.2.2.2.2
      rw [hmen]
      exact hbb i hi hfi⟩)
    (fun f hf => (hfacts f hf).2.2.1) (fun f hf => (hfacts f hf).2.2.2.1)
    (fun f hf => (hfacts f hf).2.2.2.2.1)

/-- **The sample bound `n < 256 K_d²` (`eq. v13-b-K`) for a legal run prefix** with at least
one measurement.  This is `NewV13b.v13_b_sample_bound`. -/
theorem prefix_sample [Inhabited Nd] {mv : ℕ → Move Nd Nd} {ck : ℕ → VCk n Nd} {T : ℕ}
    (hleg : ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i) (hN : 1 ≤ mcount mv T) :
    (mcount mv T : ℝ) < S.Nmax := by
  obtain ⟨F, g, hF, hg, hfacts⟩ := S.prefix_core mv ck T hleg
  have ha : 0 < 3 * S.ε / 4 := by have := S.hε; positivity
  have hinj1 : Function.Injective (1 : Matrix n n ℝ).mulVec := fun x y h => by simpa using h
  exact (v13_b_sample_bound S.hV0 S.hlam S.hL (fun j => S.feat (mq mv j)) (mcount mv T) hN
    (fun j _ => S.hfeat _) (Ws := 1) hinj1 F hF (fun j => (ck (menum mv j)).r)
    (fun j => (ck (menum mv j)).W) (fun f hf => (hfacts f hf).1)
    (fun j _ u _ => ⟨u, one_mulVec u⟩)
    (fun j => S.cost (mq mv j)) S.hcmin (fun j _ => S.hcost _) S.H g hg ha S.hB0 S.hB1
    (fun j => (ck (menum mv j)).b) (fun j => (ck (menum mv j)).cmt)
    (fun j => (ck (menum mv j)).νmt)
    (fun f hf => (hfacts f hf).2.1) (fun f hf => (hfacts f hf).2.2.1)
    (fun f hf => (hfacts f hf).2.2.2.1) (fun f hf => (hfacts f hf).2.2.2.2.1)).2

/-- The number of steps of a legal prefix: at most `256 K_d²` measurements plus `|Nd|`
one-time expansions (pigeonhole, the canonical DAG is finite). -/
theorem prefix_steps [Inhabited Nd] [Fintype Nd] {mv : ℕ → Move Nd Nd} {ck : ℕ → VCk n Nd}
    {T : ℕ} (hleg : ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i) :
    (T : ℝ) ≤ S.Nmax + Fintype.card Nd := by
  have h1 : T ≤ mcount mv T + Fintype.card Nd :=
    steps_le mv (fun i hi => (hleg i hi).1)
      (fun i hi j hj v hv => S.fresh_of_legal (hleg i hi).2 j hj v hv)
  have h2 : (mcount mv T : ℝ) ≤ S.Nmax := by
    rcases Nat.eq_zero_or_pos (mcount mv T) with h0 | h0
    · rw [h0]; simpa using S.Nmax_nonneg
    · exact (S.prefix_sample hleg h0).le
  have h3 : (T : ℝ) ≤ (mcount mv T : ℝ) + Fintype.card Nd := by exact_mod_cast h1
  linarith

/-- **Theorem `v13-b-termination`, run-level termination of the state machine.**  Every run
of the contrast safeguard whose steps are legal as long as it has not stopped reaches a stop
state after finitely many steps: there is a first stop step `T`, its checkpoint obeys the
contract and its stopping check passes, and
`T ≤ 256 K_d² + |Nd|` (measurements by `v13_b_sample_bound`, expansions by pigeonhole on the
finite DAG). -/
theorem run_terminates [Inhabited Nd] [Fintype Nd] (mv : ℕ → Move Nd Nd) (ck : ℕ → VCk n Nd)
    (hrun : ∀ i, (∀ j < i, mv j ≠ .stop) → S.LegalAt mv ck i) :
    ∃ T, mv T = .stop ∧ (∀ j < T, mv j ≠ .stop) ∧
      S.CkValid (ck T) (S.runV mv T) (mcount mv T) (fun v => ∃ j < T, mv j = .expand v) ∧
      S.Enabled (ck T) .stop ∧ (T : ℝ) ≤ S.Nmax + Fintype.card Nd := by
  classical
  have hpre : ∀ T, (∀ j < T, mv j ≠ .stop) → ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i :=
    fun T hns i hi => ⟨hns i hi, hrun i fun j hj => hns j (hj.trans hi)⟩
  by_cases hex : ∃ T, mv T = .stop
  · refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj, ?_⟩
    have hns : ∀ j < Nat.find hex, mv j ≠ .stop := fun j hj => Nat.find_min hex hj
    have hnm : ¬ (mv (Nat.find hex)).isMore := by
      rw [Nat.find_spec hex]; exact fun h => h
    obtain ⟨hD, hE⟩ := (hrun _ hns).2 hnm
    rw [Nat.find_spec hex] at hE
    exact ⟨hD, hE, S.prefix_steps (hpre _ hns)⟩
  · exfalso
    have hns : ∀ T, mv T ≠ .stop := fun T h => hex ⟨T, h⟩
    have h := S.prefix_steps (hpre (⌈S.Nmax⌉₊ + Fintype.card Nd + 1) fun j _ => hns j)
    have hc := Nat.le_ceil S.Nmax
    push_cast at h
    linarith

/-- **The sound-outside-cover contract at a stopping checkpoint** (the "sound outside
cover" and "terminal singleton caps" of Theorem `v13-b-termination`), for the returned
action `a`, the true means `mean`, the true parameter `θ*` and the reference estimate `θ̂`:
the leader lies below `a`; revealed cover terminals have zero-residual linear means; their
verified bounds dominate the singleton caps `(φ_z - φ_y)ᵀ θ̂ + b ‖φ_z - φ_y‖_{V⁻¹}`; and, on
the confidence event, every other terminal outside `a` is covered by a frontier node of the
cover. -/
structure StopSound (D : VCk n Nd) (V : Matrix n n ℝ) (θs θh : n → ℝ) {Act : Type*}
    (mean : Nd → ℝ) (under : Act → Nd → Prop) (a : Act) : Prop where
  hya : under a D.y
  hlin : ∀ z, D.cov z → D.term z → mean z = S.feat z ⬝ᵥ θs
  hcapL : ∀ z, D.cov z → D.term z → ¬ under a z →
    (S.feat z - S.feat D.y) ⬝ᵥ θh + D.b * Real.sqrt (qinv V (S.feat z - S.feat D.y)) ≤ D.U z
  hcover : (θs - θh) ⬝ᵥ V *ᵥ (θs - θh) ≤ D.b ^ 2 →
    ∀ z a', under a' z → ¬ (D.cov z ∧ D.term z) → ¬ under a z →
      ∃ v, D.cov v ∧ ¬ D.term v ∧ mean z - mean D.y ≤ D.U v

/-- **Correctness of the returned action at a stop state**, on the confidence event
`‖θ* - θ̂‖_V ≤ b`: the action is `ε`-optimal.  This is `CloseV13.v13_b_sound` on the cover of
the stopping checkpoint. -/
theorem stop_sound (D : VCk n Nd) {V : Matrix n n ℝ} (hV : Coercive V S.lam)
    (hy : D.cov D.y ∧ D.term D.y) (hstop : S.Enabled D .stop) {θs θh : n → ℝ} {Act : Type*}
    {mean : Nd → ℝ} {under : Act → Nd → Prop} {a : Act}
    (hs : S.StopSound D V θs θh mean under a) (hb0 : 0 ≤ D.b)
    (hconf : (θs - θh) ⬝ᵥ V *ᵥ (θs - θh) ≤ D.b ^ 2) :
    ∀ a' z', under a' z' → ∃ z, under a z ∧ mean z' ≤ mean z + S.ε := by
  intro a' z' hz'
  obtain ⟨z, hz, hle⟩ := v13_b_sound hV S.hlam
    (Tm := {z : Nd // ∃ a', under a' z}) (Fr := {v : Nd // D.cov v ∧ ¬ D.term v})
    (fun z => mean z.1) (fun a z => under a z.1) (fun z => D.cov z.1 ∧ D.term z.1)
    (fun z => S.feat z.1) θs θh (fun z hz => hs.hlin z.1 hz.1 hz.2) hb0 S.hε.le hconf a
    ⟨D.y, a, hs.hya⟩ hs.hya hy (fun z => D.U z.1)
    (fun z hm hu => hs.hcapL z.1 hm.1 hm.2 hu) (fun z hm _ => hstop z.1 hm.1)
    (fun v => D.U v.1)
    (fun z hm hu => by
      obtain ⟨a'', ha''⟩ := z.2
      obtain ⟨v, hv1, hv2, hv3⟩ := hs.hcover hconf z.1 a'' ha'' hm hu
      exact ⟨⟨v, hv1, hv2⟩, hv3⟩)
    (fun v => hstop v.1 v.2.1) a' ⟨z', a', hz'⟩ hz'
  exact ⟨z.1, hz, hle⟩

end VProto

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem `v13-b-termination` as ONE run-level statement.**

For each outcome `ω` let `mv ω`, `ck ω` be a run of the contrast safeguard as a state
machine over the finite canonical DAG `Nd` (checkpoint moves: stop / measure a gate-passing
terminal / expand an active frontier node; follow-up measurements in blocks of at most `H`),
legal at every step as long as it has not stopped (`VProto.LegalAt`: the validated
checkpoint contracts).  Let the confidence contract hold with coverage `1 - δ` for the
reference estimates `θ̂` and the verified radii of the run (it is only needed at stopping
checkpoints: `P(the run stops at a checkpoint with ‖θ* - θ̂‖_V > b) ≤ δ`, which simultaneous
coverage implies), and let the stopping checkpoints carry a sound outside cover
(`VProto.StopSound`).  Then:

1. (termination) every run reaches a stop state after finitely many steps: there is a first
   stop step `T ≤ 256 K_d² + |Nd|`, whose stopping check passes;
2. (sample bound) a run with measurements takes `n < 256 K_d²` of them (`eq. v13-b-K`);
3. (cost, `eq. v13-b-cost`) every prefix `T' ≤ T` of the run obeys
   `C_meas ≤ 8 H c_max² (1 + Λ) b̄² / (c_min a_*²) · k_* log (1 + n Λ)`;
4. (`(ε,δ)`-correctness) the probability that the run stops with an action that is not
   `ε`-optimal is at most `δ`;
5. (progress) at every checkpoint obeying the contract some move is enabled.

Assembles `v13_b_legal_next_step` (`VProto.progress`), `v13_b_cost`, `v13_b_sample_bound`
(`VProto.prefix_cost`, `VProto.prefix_sample`), the pigeonhole on one-time expansions
(`steps_le`) and `v13_b_sound` (`VProto.stop_sound`). -/
theorem v13_b_run_complete [Inhabited Nd] [Fintype Nd] (S : VProto n Nd)
    (mv : Ω → ℕ → Move Nd Nd) (ck : Ω → ℕ → VCk n Nd)
    (hrun : ∀ ω i, (∀ j < i, mv ω j ≠ .stop) → S.LegalAt (mv ω) (ck ω) i)
    {δ : ℝ} (θs : n → ℝ) (θh : Ω → ℕ → n → ℝ)
    (hconf : μ {ω | ∃ i, mv ω i = .stop ∧ (ck ω i).b < Real.sqrt ((θs - θh ω i) ⬝ᵥ
      S.runV (mv ω) i *ᵥ (θs - θh ω i))} ≤ ENNReal.ofReal δ)
    {Act : Type*} (mean : Nd → ℝ) (under : Act → Nd → Prop) (act : Ω → ℕ → Act)
    (hsound : ∀ ω i, mv ω i = .stop → (∀ j < i, mv ω j ≠ .stop) →
      S.StopSound (ck ω i) (S.runV (mv ω) i) θs (θh ω i) mean under (act ω i)) :
    (∀ ω, ∃ T, mv ω T = .stop ∧ (∀ j < T, mv ω j ≠ .stop) ∧ S.Enabled (ck ω T) .stop ∧
      (T : ℝ) ≤ S.Nmax + Fintype.card Nd ∧
      (1 ≤ mcount (mv ω) T → (mcount (mv ω) T : ℝ) < S.Nmax) ∧
      ∀ T' ≤ T, ∀ (kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (bbar : ℝ),
        Function.Injective Ws.mulVec →
        (∀ i < T', (mv ω i).isFirst →
          Set.range (ck ω i).W.mulVec ⊆ Set.range Ws.mulVec) →
        (∀ i < T', (mv ω i).isFirst → (ck ω i).b ≤ bbar) →
        ∑ s ∈ range T', (mv ω s).val S.cost 0 ≤
          8 * S.H * S.cmax ^ 2 * (1 + S.Lsq / S.lam) * bbar ^ 2 /
            (S.cmin * (3 * S.ε / 4) ^ 2) *
              (kk * Real.log (1 + mcount (mv ω) T' * S.Lsq / S.lam))) ∧
    μ {ω | ∃ T, mv ω T = .stop ∧ (∀ j < T, mv ω j ≠ .stop) ∧ ∃ a' z', under a' z' ∧
      ∀ z, under (act ω T) z → mean z + S.ε < mean z'} ≤ ENNReal.ofReal δ ∧
    (∀ (D : VCk n Nd) (V : Matrix n n ℝ) (nm : ℕ) (expd : Nd → Prop), Coercive V S.lam →
      S.CkValid D V nm expd →
      S.Enabled D .stop ∨ (∃ x, S.Enabled D (.first x)) ∨ ∃ z, S.Enabled D (.expand z)) := by
  have hpre : ∀ ω T, (∀ j < T, mv ω j ≠ .stop) →
      ∀ i < T, mv ω i ≠ .stop ∧ S.LegalAt (mv ω) (ck ω) i :=
    fun ω T hns i hi => ⟨hns i hi, hrun ω i fun j hj => hns j (hj.trans hi)⟩
  refine ⟨fun ω => ?_, ?_, fun D V nm expd hV hD => S.progress D hV hD⟩
  · obtain ⟨T, hT, hns, hD, hE, hsteps⟩ := S.run_terminates (mv ω) (ck ω) (hrun ω)
    refine ⟨T, hT, hns, hE, hsteps, fun hN => S.prefix_sample (hpre ω T hns) hN, ?_⟩
    intro T' hT' kk Ws bbar hWs hsub hbb
    have h := S.prefix_cost (fun i hi => hpre ω T hns i (lt_of_lt_of_le hi hT')) hWs hsub hbb
    rwa [Fintype.card_fin] at h
  · refine (measure_mono ?_).trans hconf
    rintro ω ⟨T, hT, hns, a', z', hz', hbad⟩
    refine ⟨T, hT, ?_⟩
    by_contra hcon
    have hrad := not_lt.mp hcon
    have hb0 : 0 ≤ (ck ω T).b := (Real.sqrt_nonneg _).trans hrad
    have hc2 := (Real.sqrt_le_left hb0).mp hrad
    have hnm : ¬ (mv ω T).isMore := by rw [hT]; exact fun h => h
    obtain ⟨hD, hE⟩ := (hrun ω T hns).2 hnm
    rw [hT] at hE
    obtain ⟨z, hz, hle⟩ := S.stop_sound (ck ω T) (S.runV_coercive (mv ω) T) hD.hy hE
      (hsound ω T hT hns) hb0 hc2 a' z' hz'
    linarith [hbad z hz]

end VRun

/-! ### The restricted-panel protocol of `thm:panel-complete` as a state machine -/

section PMachine

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r] {P : Type*} [Fintype P] {Rt : Type*}

/-- The fixed data of a run of the restricted-panel protocol (`thm:panel-complete`): ridge
`λ`, the finite catalogue with information matrices `B_p ⪰ 0` (`tr B_p ≤ L_B`) and costs
`c_p ∈ [c_min, c_max]`, design weights `w_p ≥ 0` with `∑ w_p c_p = 1` and
`M_des = ∑ w_p B_p ≻ 0`, root coordinates `x`, a bound `Γ` of the contrast energies
`Γ_g = gᵀ M_des⁻¹ g` of the root differences, accuracy `ε`, block length `H ≥ 1`, and the
growth constants `B₀`, `B₁` of the verified radius. -/
structure PProto (r P Rt : Type*) [Fintype r] [DecidableEq r] [Fintype P] where
  lam : ℝ
  LB : ℝ
  cmin : ℝ
  cmax : ℝ
  ε : ℝ
  B0 : ℝ
  B1 : ℝ
  Γ : ℝ
  μ0 : ℝ
  H : ℕ
  Bp : P → Matrix r r ℝ
  cost : P → ℝ
  w : P → ℝ
  x : Rt → r → ℝ
  hlam : 0 < lam
  hBp : ∀ p, (Bp p).PosSemidef
  hLB0 : 0 ≤ LB
  hLB : ∀ p, (Bp p).trace ≤ LB
  hcmin : 0 < cmin
  hcost : ∀ p, cmin ≤ cost p ∧ cost p ≤ cmax
  hw : ∀ p, 0 ≤ w p
  hwc : ∑ p, w p * cost p = 1
  hμ0 : 0 < μ0
  hM : Coercive (∑ p, w p • Bp p) μ0
  hΓ : ∀ a b, qinv (∑ p, w p • Bp p) (x b - x a) ≤ Γ
  hε : 0 < ε
  hB0 : 0 < B0
  hB1 : 0 ≤ B1
  hH : 0 < H

/-- The data computed at a panel checkpoint: verified radius `b_n`, estimate `ξ̂_n`, chosen
root `a`, the root `gb` of a violating contrast `g = x_gb - x_a`, upper enclosures `U` and
verified lower rate endpoints `Lr` over the catalogue. -/
structure PCk (r P Rt : Type*) where
  b : ℝ
  ξh : r → ℝ
  a : Rt
  gb : Rt
  U : Rt → ℝ
  Lr : P → ℝ

namespace PProto

variable (S : PProto r P Rt)

/-- The design `G` before step `i`: `λ I` plus the information matrices of the panels
measured at the steps `< i`. -/
noncomputable def runG (mv : ℕ → Move P Empty) (i : ℕ) : Matrix r r ℝ :=
  S.lam • (1 : Matrix r r ℝ) + ∑ s ∈ range i, (mv s).val S.Bp 0

/-- The rate `J_n(p) = c_p⁻¹ log (det (G_n + B_p) / det G_n)`. -/
noncomputable def rate (G : Matrix r r ℝ) (p : P) : ℝ :=
  Real.log ((G + S.Bp p).det / G.det) / S.cost p

/-- The threshold `T_n(g) = a_*² / (b_n² Γ_g + c_max a_*²)`, `a_* = 3ε/4`. -/
noncomputable def gateT (D : PCk r P Rt) : ℝ :=
  (3 * S.ε / 4) ^ 2 / (D.b ^ 2 * qinv (∑ p, S.w p • S.Bp p) (S.x D.gb - S.x D.a) +
    S.cmax * (3 * S.ε / 4) ^ 2)

/-- The uniform panel-count bound `256 K²` of `panel_sample_bound`. -/
noncomputable def Nmax : ℝ :=
  256 * (2 * S.H * S.cmax / S.cmin ^ 2 * ((S.B0 + S.B1) * S.Γ / (3 * S.ε / 4) ^ 2 + S.cmax) *
    (Fintype.card r * (1 + Real.log (1 + S.LB / (Fintype.card r * S.lam))))) ^ 2

lemma Nmax_nonneg : 0 ≤ S.Nmax := by
  unfold Nmax
  positivity

/-- **The checkpoint contract of the panel protocol** at design `G` after `nm` panels:
positive verified radius with `b² ≤ B₀ + B₁ log (1 + n)`; upper enclosures of
`(x_b - x_a)ᵀ ξ̂ + b ‖x_b - x_a‖_{G⁻¹}` of excess at most `ε/8`; a root whose estimated
offset is within `ε/8` of the maximum; a violating contrast is chosen whenever one exists;
rate enclosures of width at most `T_n(g)/8`. -/
structure CkValid (D : PCk r P Rt) (G : Matrix r r ℝ) (nm : ℕ) : Prop where
  hb : 0 < D.b
  hgrow : D.b ^ 2 ≤ S.B0 + S.B1 * Real.log (1 + (nm : ℝ))
  hUl : ∀ b', (S.x b' - S.x D.a) ⬝ᵥ D.ξh +
    D.b * Real.sqrt (qinv G (S.x b' - S.x D.a)) ≤ D.U b'
  hU : ∀ b', D.U b' ≤ (S.x b' - S.x D.a) ⬝ᵥ D.ξh +
    D.b * Real.sqrt (qinv G (S.x b' - S.x D.a)) + S.ε / 8
  hroot : ∀ b', (S.x b' - S.x D.a) ⬝ᵥ D.ξh ≤ S.ε / 8
  hviol : (∃ b', S.ε < D.U b') → S.ε < D.U D.gb
  hLr : ∀ p, D.Lr p ≤ S.rate G p ∧ S.rate G p - D.Lr p ≤ S.gateT D / 8

/-- The moves of a panel checkpoint: stop when all bounds are at most `ε`; otherwise take a
panel (a legal proposal or the catalogue maximiser) whose verified lower rate is at least
`T_n(g)/2` for the violating contrast.  There are no expansions. -/
def Enabled (D : PCk r P Rt) : Move P Empty → Prop
  | .stop => ∀ b', D.U b' ≤ S.ε
  | .first p => S.ε < D.U D.gb ∧ S.gateT D / 2 ≤ D.Lr p
  | .more _ => False
  | .expand _ => False

/-- Legality of step `i` of a panel run: a follow-up panel lies within `H` steps of the
first panel of its block; every other step is a checkpoint obeying the contract at the
current design and panel count, and its move is enabled. -/
def LegalAt (mv : ℕ → Move P Empty) (ck : ℕ → PCk r P Rt) (i : ℕ) : Prop :=
  ((mv i).isMore → ∃ f, f ≤ i ∧ (mv f).isFirst ∧ i < f + S.H) ∧
  (¬ (mv i).isMore → S.CkValid (ck i) (S.runG mv i) (mcount mv i) ∧ S.Enabled (ck i) (mv i))

lemma runG_eq_pdsg [Inhabited P] (mv : ℕ → Move P Empty) (i : ℕ) :
    S.runG mv i = pdsg S.lam (fun j => S.Bp (mq mv j)) (mcount mv i) := by
  unfold runG pdsg
  rw [runSum_eq mv S.Bp i]

lemma runG_coercive [Inhabited P] (mv : ℕ → Move P Empty) (i : ℕ) :
    Coercive (S.runG mv i) S.lam := by
  rw [S.runG_eq_pdsg]
  exact pdsg_coercive S.hlam (fun t => S.hBp _) _

lemma cmax_pos [Inhabited P] : 0 < S.cmax :=
  S.hcmin.trans_le ((S.hcost default).1.trans (S.hcost default).2)

lemma gateT_pos [Inhabited P] (D : PCk r P Rt) : 0 < S.gateT D := by
  have hq := S.hM.qinv_nonneg S.hμ0 (S.x D.gb - S.x D.a)
  have hc := S.cmax_pos
  have hε := S.hε
  unfold gateT
  positivity

/-- **`thm:panel-complete`, "the fallback exists", in the state machine**: at every
checkpoint obeying the contract some move is enabled, even if the active comparison is not a
legal experiment.  This is `NewV13b.panel_fallback` with the interval gate. -/
theorem progress [Inhabited P] (D : PCk r P Rt) {G : Matrix r r ℝ} (hG : Coercive G S.lam)
    {nm : ℕ} (hD : S.CkValid D G nm) : S.Enabled D .stop ∨ ∃ p, S.Enabled D (.first p) := by
  by_cases hstop : ∀ b', D.U b' ≤ S.ε
  · exact Or.inl hstop
  right
  have hv : S.ε < D.U D.gb := hD.hviol (by
    by_contra hne
    exact hstop fun b' => not_lt.mp fun h => hne ⟨b', h⟩)
  have hact : 3 * S.ε / 4 < D.b * Real.sqrt (qinv G (S.x D.gb - S.x D.a)) :=
    active_reserve hv (hD.hU D.gb) (hD.hroot D.gb)
  obtain ⟨p, hp⟩ := panel_fallback hG S.hlam S.Bp S.hBp S.cost S.w
    (fun p => ⟨S.hcmin.trans_le (S.hcost p).1, (S.hcost p).2⟩) S.hw S.hwc S.hμ0 S.hM
    (S.x D.gb - S.x D.a) (by have := S.hε; positivity) hact
  refine ⟨p, hv, ?_⟩
  have hT := S.gateT_pos D
  have h1 : S.gateT D < S.rate G p := hp
  have h2 := (hD.hLr p).2
  linarith

lemma gate_of_first [Inhabited P] {mv : ℕ → Move P Empty} {ck : ℕ → PCk r P Rt} {i : ℕ} {p : P}
    (hi : S.LegalAt mv ck i) (hp : mv i = .first p) :
    (0 < (ck i).b ∧ (ck i).b ^ 2 ≤ S.B0 + S.B1 * Real.log (1 + (mcount mv i : ℝ))) ∧
    (0 ≤ qinv (∑ p, S.w p • S.Bp p) (S.x (ck i).gb - S.x (ck i).a) ∧
      qinv (∑ p, S.w p • S.Bp p) (S.x (ck i).gb - S.x (ck i).a) ≤ S.Γ) ∧
    (3 * S.ε / 4) ^ 2 / ((ck i).b ^ 2 *
        qinv (∑ p, S.w p • S.Bp p) (S.x (ck i).gb - S.x (ck i).a) +
          S.cmax * (3 * S.ε / 4) ^ 2) / 2 ≤
      Real.log ((S.runG mv i + S.Bp p).det / (S.runG mv i).det) / S.cost p := by
  have hnm : ¬ (mv i).isMore := by rw [hp]; exact fun h => h
  obtain ⟨hD, hE⟩ := hi.2 hnm
  rw [hp] at hE
  obtain ⟨-, hgate⟩ := hE
  exact ⟨⟨hD.hb, hD.hgrow⟩, ⟨S.hM.qinv_nonneg S.hμ0 _, S.hΓ _ _⟩, hgate.trans (hD.hLr p).1⟩

lemma prefix_core [Inhabited P] (mv : ℕ → Move P Empty) (ck : ℕ → PCk r P Rt) (T : ℕ)
    (hleg : ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i) :
    ∃ (F : Finset ℕ) (g : ℕ → ℕ), F ⊆ range (mcount mv T) ∧
      (∀ j < mcount mv T, g j ∈ F ∧ g j ≤ j ∧ j < g j + S.H) ∧
      ∀ f ∈ F,
        (0 < (ck (menum mv f)).b ∧ (ck (menum mv f)).b ^ 2 ≤
          S.B0 + S.B1 * Real.log (1 + (mcount mv T : ℝ))) ∧
        (0 ≤ qinv (∑ p, S.w p • S.Bp p)
            (S.x (ck (menum mv f)).gb - S.x (ck (menum mv f)).a) ∧
          qinv (∑ p, S.w p • S.Bp p)
            (S.x (ck (menum mv f)).gb - S.x (ck (menum mv f)).a) ≤ S.Γ) ∧
        (3 * S.ε / 4) ^ 2 / ((ck (menum mv f)).b ^ 2 *
            qinv (∑ p, S.w p • S.Bp p)
              (S.x (ck (menum mv f)).gb - S.x (ck (menum mv f)).a) +
              S.cmax * (3 * S.ε / 4) ^ 2) / 2 ≤
          Real.log ((pdsg S.lam (fun j => S.Bp (mq mv j)) (f + 1)).det /
            (pdsg S.lam (fun j => S.Bp (mq mv j)) f).det) / S.cost (mq mv f) ∧
        ∃ i < T, (mv i).isFirst ∧ menum mv f = i := by
  have hblk : ∀ i < T, (mv i).isMeas → ∃ f, f ≤ i ∧ (mv f).isFirst ∧ i < f + S.H := by
    intro i hi hm
    by_cases hmore : (mv i).isMore
    · exact (hleg i hi).2.1 hmore
    · have hfirst : (mv i).isFirst := by
        cases hmi : mv i <;> simp_all [Move.isMeas, Move.isMore, Move.isFirst]
      have hH := S.hH
      exact ⟨i, le_rfl, hfirst, by omega⟩
  obtain ⟨F, g, hF, hg, hFi⟩ := block_transfer mv S.H T hblk
  refine ⟨F, g, hF, hg, fun f hf => ?_⟩
  obtain ⟨i, hi, hfirst, rfl⟩ := hFi f hf
  have he := menum_mcount mv hfirst.isMeas
  obtain ⟨p, hp⟩ := Move.isFirst_iff.mp hfirst
  have hq := mq_mcount mv hp
  have G := S.gate_of_first (hleg i hi).2 hp
  have hmono : S.B0 + S.B1 * Real.log (1 + (mcount mv i : ℝ)) ≤
      S.B0 + S.B1 * Real.log (1 + (mcount mv T : ℝ)) := by
    have h1 : (mcount mv i : ℝ) ≤ mcount mv T := by exact_mod_cast mcount_mono mv hi.le
    have h0 : (0 : ℝ) ≤ mcount mv i := Nat.cast_nonneg _
    have := Real.log_le_log (by linarith : (0 : ℝ) < 1 + mcount mv i)
      (by linarith : (1 : ℝ) + mcount mv i ≤ 1 + mcount mv T)
    nlinarith [S.hB1]
  rw [pdsg_succ, he, hq, ← S.runG_eq_pdsg]
  exact ⟨⟨G.1.1, G.1.2.trans hmono⟩, G.2.1, G.2.2, i, hi, hfirst, rfl⟩

/-- **`eq:panel-cost` for a legal run prefix** of `T` steps (`n` panels):
`C_panels ≤ (2 H c_max / c_min) (b̄² Γ / a_*² + c_max) r log (1 + n L_B / (r λ))`, `b̄` any
bound of the checkpoint radii.  This is `NewV13b.panel_cost`. -/
theorem prefix_cost [Nonempty r] [Inhabited P] {mv : ℕ → Move P Empty} {ck : ℕ → PCk r P Rt}
    {T : ℕ} (hleg : ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i) {bbar : ℝ}
    (hbb : ∀ i < T, (mv i).isFirst → (ck i).b ≤ bbar) :
    ∑ s ∈ range T, (mv s).val S.cost 0 ≤
      2 * S.H * S.cmax / S.cmin * (bbar ^ 2 * S.Γ / (3 * S.ε / 4) ^ 2 + S.cmax) *
        (Fintype.card r * Real.log (1 + mcount mv T * S.LB / (Fintype.card r * S.lam))) := by
  obtain ⟨F, g, hF, hg, hfacts⟩ := S.prefix_core mv ck T hleg
  have ha : 0 < 3 * S.ε / 4 := by have := S.hε; positivity
  rw [runSum_eq mv S.cost T]
  exact panel_cost S.hlam (fun j => S.Bp (mq mv j)) (fun t => S.hBp _) S.hLB0 (mcount mv T)
    (fun j _ => S.hLB _) F hF (fun j => S.cost (mq mv j)) S.hcmin (fun j _ => S.hcost _)
    S.H g hg ha (fun j => (ck (menum mv j)).b)
    (fun j => qinv (∑ p, S.w p • S.Bp p)
      (S.x (ck (menum mv j)).gb - S.x (ck (menum mv j)).a))
    (fun f hf => ⟨(hfacts f hf).1.1, by
      obtain ⟨i, hi, hfi, hmen⟩ := (hfacts f hf).2.2.2
      rw [hmen]
      exact hbb i hi hfi⟩)
    (fun f hf => (hfacts f hf).2.1) (fun f hf => (hfacts f hf).2.2.1)

/-- The panel-count bound `n < 256 K²` for a legal prefix with at least one panel
(`NewV13b.panel_sample_bound`). -/
theorem prefix_sample [Nonempty r] [Inhabited P] {mv : ℕ → Move P Empty}
    {ck : ℕ → PCk r P Rt} {T : ℕ} (hleg : ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i)
    (hN : 1 ≤ mcount mv T) : (mcount mv T : ℝ) < S.Nmax := by
  obtain ⟨F, g, hF, hg, hfacts⟩ := S.prefix_core mv ck T hleg
  have ha : 0 < 3 * S.ε / 4 := by have := S.hε; positivity
  exact panel_sample_bound S.hlam (fun j => S.Bp (mq mv j)) (fun t => S.hBp _) S.hLB0
    (mcount mv T) hN (fun j _ => S.hLB _) F hF (fun j => S.cost (mq mv j)) S.hcmin
    (fun j _ => S.hcost _) S.H g hg ha S.hB0 S.hB1 (fun j => (ck (menum mv j)).b)
    (fun j => qinv (∑ p, S.w p • S.Bp p)
      (S.x (ck (menum mv j)).gb - S.x (ck (menum mv j)).a))
    (fun f hf => (hfacts f hf).1) (fun f hf => (hfacts f hf).2.1)
    (fun f hf => (hfacts f hf).2.2.1)

/-- A legal prefix without a stop consists of panels only, hence has at most `256 K²`
steps. -/
theorem prefix_steps [Nonempty r] [Inhabited P] {mv : ℕ → Move P Empty} {ck : ℕ → PCk r P Rt}
    {T : ℕ} (hleg : ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i) :
    mcount mv T = T ∧ (T : ℝ) ≤ S.Nmax := by
  have h1 : T ≤ mcount mv T + Fintype.card Empty :=
    steps_le mv (fun i hi => (hleg i hi).1) (fun i _ j _ v _ => v.elim)
  have h1' : mcount mv T = T := by
    have := Nat.count_le (p := fun s => (mv s).isMeas) (n := T)
    simp only [Fintype.card_eq_zero, add_zero] at h1
    exact le_antisymm this h1
  refine ⟨h1', ?_⟩
  rcases Nat.eq_zero_or_pos T with h0 | h0
  · rw [h0]; simpa using S.Nmax_nonneg
  · have := S.prefix_sample hleg (by omega)
    rw [h1'] at this
    exact this.le

/-- **`thm:panel-complete`, run-level termination of the state machine**: every run of the
uncapped panel policy whose steps are legal as long as it has not stopped reaches a stop
state: there is a first stop step `T ≤ 256 K²` (all earlier steps are panels), its
checkpoint obeys the contract and its stopping check passes. -/
theorem run_terminates [Nonempty r] [Inhabited P] (mv : ℕ → Move P Empty)
    (ck : ℕ → PCk r P Rt) (hrun : ∀ i, (∀ j < i, mv j ≠ .stop) → S.LegalAt mv ck i) :
    ∃ T, mv T = .stop ∧ (∀ j < T, mv j ≠ .stop) ∧
      S.CkValid (ck T) (S.runG mv T) (mcount mv T) ∧ S.Enabled (ck T) .stop ∧
      mcount mv T = T ∧ (T : ℝ) ≤ S.Nmax := by
  classical
  have hpre : ∀ T, (∀ j < T, mv j ≠ .stop) → ∀ i < T, mv i ≠ .stop ∧ S.LegalAt mv ck i :=
    fun T hns i hi => ⟨hns i hi, hrun i fun j hj => hns j (hj.trans hi)⟩
  by_cases hex : ∃ T, mv T = .stop
  · refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj, ?_⟩
    have hns : ∀ j < Nat.find hex, mv j ≠ .stop := fun j hj => Nat.find_min hex hj
    have hnm : ¬ (mv (Nat.find hex)).isMore := by
      rw [Nat.find_spec hex]; exact fun h => h
    obtain ⟨hD, hE⟩ := (hrun _ hns).2 hnm
    rw [Nat.find_spec hex] at hE
    exact ⟨hD, hE, S.prefix_steps (hpre _ hns)⟩
  · exfalso
    have hns : ∀ T, mv T ≠ .stop := fun T h => hex ⟨T, h⟩
    have h := (S.prefix_steps (hpre (⌈S.Nmax⌉₊ + 1) fun j _ => hns j)).2
    have hc := Nat.le_ceil S.Nmax
    push_cast at h
    linarith

/-- **Correctness at a stop state of the panel protocol**, on the confidence event
`‖ξ̂ - ξ‖_G ≤ b`: every root difference satisfies `(x_b - x_a)ᵀ ξ ≤ ε`, i.e. the returned
root has regret at most `ε` (`shared_suffix_regret`).  This is `NewV13b.panel_sound`. -/
theorem stop_sound (D : PCk r P Rt) {G : Matrix r r ℝ} (hG : Coercive G S.lam) {nm : ℕ}
    (hD : S.CkValid D G nm) (hstop : S.Enabled D .stop) {ξ : r → ℝ}
    (hconf : (ξ - D.ξh) ⬝ᵥ G *ᵥ (ξ - D.ξh) ≤ D.b ^ 2) (b' : Rt) :
    (S.x b' - S.x D.a) ⬝ᵥ ξ ≤ S.ε :=
  panel_sound hG S.hlam S.x ξ D.ξh hD.hb.le hconf D.a D.U hD.hUl hstop b'

end PProto

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem `thm:panel-complete` as ONE run-level statement.**

For each outcome `ω` let `mv ω`, `ck ω` be a run of the restricted-panel protocol as a state
machine (checkpoint moves: stop / take a panel whose verified lower rate is at least
`T_n(g)/2`; follow-up panels in blocks of at most `H`), legal at every step as long as it
has not stopped (`PProto.LegalAt`).  Let the confidence contract hold with coverage `1 - δ`
at stopping checkpoints (`P(the run stops with ‖ξ̂ - ξ‖_G > b) ≤ δ`, implied by the
simultaneous event of `prop:panel-confidence`).  Then:

1. (termination) every run reaches a stop state: there is a first stop step `T`, all earlier
   steps are panels, `T ≤ 256 K²`, and the stopping check passes at `T`;
2. (`eq:panel-cost`) every prefix `T' ≤ T` satisfies
   `C_panels ≤ (2 H c_max / c_min) (b̄² Γ / a_*² + c_max) r log (1 + n L_B / (r λ))`;
3. (`(ε,δ)`-correctness) the probability that the run stops at a root `a` with
   `(x_b - x_a)ᵀ ξ > ε` for some root `b` (regret `> ε`) is at most `δ`;
4. (progress, the fallback) at every checkpoint obeying the contract some move is enabled.

Assembles `panel_fallback` (`PProto.progress`), `panel_cost`, `panel_sample_bound`
(hence `panel_terminates`) and `panel_sound`. -/
theorem panel_run_complete [Nonempty r] [Inhabited P] (S : PProto r P Rt)
    (mv : Ω → ℕ → Move P Empty) (ck : Ω → ℕ → PCk r P Rt)
    (hrun : ∀ ω i, (∀ j < i, mv ω j ≠ .stop) → S.LegalAt (mv ω) (ck ω) i)
    {δ : ℝ} (ξ : r → ℝ)
    (hconf : μ {ω | ∃ i, mv ω i = .stop ∧ (ck ω i).b < Real.sqrt ((ξ - (ck ω i).ξh) ⬝ᵥ
      S.runG (mv ω) i *ᵥ (ξ - (ck ω i).ξh))} ≤ ENNReal.ofReal δ) :
    (∀ ω, ∃ T, mv ω T = .stop ∧ (∀ j < T, mv ω j ≠ .stop) ∧ S.Enabled (ck ω T) .stop ∧
      mcount (mv ω) T = T ∧ (T : ℝ) ≤ S.Nmax ∧
      ∀ T' ≤ T, ∀ bbar : ℝ, (∀ i < T', (mv ω i).isFirst → (ck ω i).b ≤ bbar) →
        ∑ s ∈ range T', (mv ω s).val S.cost 0 ≤
          2 * S.H * S.cmax / S.cmin * (bbar ^ 2 * S.Γ / (3 * S.ε / 4) ^ 2 + S.cmax) *
            (Fintype.card r *
              Real.log (1 + mcount (mv ω) T' * S.LB / (Fintype.card r * S.lam)))) ∧
    μ {ω | ∃ T, mv ω T = .stop ∧ (∀ j < T, mv ω j ≠ .stop) ∧
      ∃ b', S.ε < (S.x b' - S.x (ck ω T).a) ⬝ᵥ ξ} ≤ ENNReal.ofReal δ ∧
    (∀ (D : PCk r P Rt) (G : Matrix r r ℝ) (nm : ℕ), Coercive G S.lam → S.CkValid D G nm →
      S.Enabled D .stop ∨ ∃ p, S.Enabled D (.first p)) := by
  have hpre : ∀ ω T, (∀ j < T, mv ω j ≠ .stop) →
      ∀ i < T, mv ω i ≠ .stop ∧ S.LegalAt (mv ω) (ck ω) i :=
    fun ω T hns i hi => ⟨hns i hi, hrun ω i fun j hj => hns j (hj.trans hi)⟩
  refine ⟨fun ω => ?_, ?_, fun D G nm hG hD => S.progress D hG hD⟩
  · obtain ⟨T, hT, hns, hD, hE, hcnt, hsteps⟩ := S.run_terminates (mv ω) (ck ω) (hrun ω)
    refine ⟨T, hT, hns, hE, hcnt, hsteps, ?_⟩
    intro T' hT' bbar hbb
    exact S.prefix_cost (fun i hi => hpre ω T hns i (lt_of_lt_of_le hi hT')) hbb
  · refine (measure_mono ?_).trans hconf
    rintro ω ⟨T, hT, hns, b', hbad⟩
    refine ⟨T, hT, ?_⟩
    by_contra hcon
    have hrad := not_lt.mp hcon
    have hnm : ¬ (mv ω T).isMore := by rw [hT]; exact fun h => h
    obtain ⟨hD, hE⟩ := (hrun ω T hns).2 hnm
    rw [hT] at hE
    have hc2 := (Real.sqrt_le_left hD.hb.le).mp hrad
    exact absurd hbad (not_lt.mpr
      (S.stop_sound (ck ω T) (S.runG_coercive (mv ω) T) hD hE hc2 b'))

end PMachine

/-! ### The run-level statements with the confidence contract discharged -/

section RunModels

open scoped ENNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem `v13-b-termination`, run-level statement in the ridge model** (`V₀ = λ I`,
conditionally `σ`-sub-Gaussian noise, `‖θ*‖ ≤ B`): the confidence contract of
`v13_b_run_complete` is derived from `ay_radius_whp`, not assumed.

The run is a family of state-machine runs `mv ω`, `ck ω` legal as long as not stopped; the
feature of measurement number `j` is predictable (the query is chosen from the past:
`hφ`), responses are `φ_j·θ* + η_j`; at stopping checkpoints the reference estimate is the
ridge estimate after the measurements taken so far and the verified radius is at least the
self-normalized radius `β` (`hrad`).  Conclusion: termination with the step bound, the
sample bound, `eq. v13-b-cost` for every prefix, and `(ε,δ)`-correctness of the returned
action. -/
theorem v13_b_run_ridge {n : Type*} [Fintype n] [DecidableEq n] {Nd : Type*} [Inhabited Nd]
    [Fintype Nd] [IsProbabilityMeasure μ] (S : VProto n Nd)
    (hV0 : S.V0 = S.lam • (1 : Matrix n n ℝ)) (ℱ : Filtration ℕ m0) {σ δ B : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (mv : Ω → ℕ → Move Nd Nd) (ck : Ω → ℕ → VCk n Nd)
    (hrun : ∀ ω i, (∀ j < i, mv ω j ≠ .stop) → S.LegalAt (mv ω) (ck ω) i)
    (hφ : ∀ j, Measurable[ℱ j] (fun ω => S.feat (mq (mv ω) j)))
    {η : ℕ → Ω → ℝ} (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μ (ℱ s) (η s) σ)
    (θs : n → ℝ) (hθ : θs ⬝ᵥ θs ≤ B ^ 2)
    (hrad : ∀ ω i, mv ω i = .stop →
      ridgeBeta S.lam σ δ B (fun j ω => S.feat (mq (mv ω) j)) (mcount (mv ω) i) ω ≤ (ck ω i).b)
    {Act : Type*} (mean : Nd → ℝ) (under : Act → Nd → Prop) (act : Ω → ℕ → Act)
    (hsound : ∀ ω i, mv ω i = .stop → (∀ j < i, mv ω j ≠ .stop) →
      S.StopSound (ck ω i) (S.runV (mv ω) i) θs
        (ridgeEst S.lam (fun j ω => S.feat (mq (mv ω) j)) η θs (mcount (mv ω) i) ω)
        mean under (act ω i)) :
    (∀ ω, ∃ T, mv ω T = .stop ∧ (∀ j < T, mv ω j ≠ .stop) ∧ S.Enabled (ck ω T) .stop ∧
      (T : ℝ) ≤ S.Nmax + Fintype.card Nd ∧
      (1 ≤ mcount (mv ω) T → (mcount (mv ω) T : ℝ) < S.Nmax) ∧
      ∀ T' ≤ T, ∀ (kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (bbar : ℝ),
        Function.Injective Ws.mulVec →
        (∀ i < T', (mv ω i).isFirst →
          Set.range (ck ω i).W.mulVec ⊆ Set.range Ws.mulVec) →
        (∀ i < T', (mv ω i).isFirst → (ck ω i).b ≤ bbar) →
        ∑ s ∈ range T', (mv ω s).val S.cost 0 ≤
          8 * S.H * S.cmax ^ 2 * (1 + S.Lsq / S.lam) * bbar ^ 2 /
            (S.cmin * (3 * S.ε / 4) ^ 2) *
              (kk * Real.log (1 + mcount (mv ω) T' * S.Lsq / S.lam))) ∧
    μ {ω | ∃ T, mv ω T = .stop ∧ (∀ j < T, mv ω j ≠ .stop) ∧ ∃ a' z', under a' z' ∧
      ∀ z, under (act ω T) z → mean z + S.ε < mean z'} ≤ ENNReal.ofReal δ := by
  have hconf : μ {ω | ∃ i, mv ω i = .stop ∧ (ck ω i).b < Real.sqrt
      ((θs - ridgeEst S.lam (fun j ω => S.feat (mq (mv ω) j)) η θs (mcount (mv ω) i) ω) ⬝ᵥ
        S.runV (mv ω) i *ᵥ
          (θs - ridgeEst S.lam (fun j ω => S.feat (mq (mv ω) j)) η θs
            (mcount (mv ω) i) ω))} ≤ ENNReal.ofReal δ := by
    refine (measure_mono ?_).trans (ay_radius_whp ℱ hσ S.hlam hδ hB θs hθ hφ hη hsub)
    rintro ω ⟨i, hi, hlt⟩
    refine ⟨mcount (mv ω) i, ?_⟩
    have hV : S.runV (mv ω) i =
        ridgeV S.lam (fun j ω => S.feat (mq (mv ω) j)) (mcount (mv ω) i) ω := by
      rw [S.runV_eq_dsg, hV0, ridgeV_eq_dsg]
    rw [hV, quad_neg_sub] at hlt
    exact lt_of_le_of_lt (hrad ω i hi) hlt
  have h := v13_b_run_complete S mv ck hrun θs
    (fun ω i => ridgeEst S.lam (fun j ω => S.feat (mq (mv ω) j)) η θs (mcount (mv ω) i) ω)
    hconf mean under act hsound
  exact ⟨h.1, h.2.1⟩

/-- **Theorem `thm:panel-complete`, run-level statement in the panel observation model**
(joint matrix proxies, predictable panels, recording errors): the confidence contract of
`panel_run_complete` is derived from `panel_radius_recording_whp`
(`prop:panel-confidence` with the recording allowance), not assumed.

The catalogue `K` supplies the information matrices of the protocol (`hSB`); the panel of
measurement number `j` is predictable (`hpt`); at stopping checkpoints the estimate is the
recorded-score estimate after the panels taken so far (`hest`) and the verified radius is at
least `β_n` plus the recording allowance (`hrad`).  Conclusion: termination with
`T ≤ 256 K²`, `eq:panel-cost` for every prefix, and `(ε,δ)`-correctness. -/
theorem panel_run_model {r : Type*} [Fintype r] [DecidableEq r] {P : Type*} [Fintype P]
    {Rt : Type*} [Nonempty r] [Inhabited P] [MeasurableSpace P] [MeasurableSingletonClass P]
    [IsProbabilityMeasure μ] (K : PanelCatG P r) (S : PProto r P Rt) (hSB : S.Bp = K.B)
    (ℱ : Filtration ℕ m0) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (mv : Ω → ℕ → Move P Empty) (ck : Ω → ℕ → PCk r P Rt)
    (hrun : ∀ ω i, (∀ j < i, mv ω j ≠ .stop) → S.LegalAt (mv ω) (ck ω) i)
    (hpt : ∀ j, Measurable[ℱ j] (fun ω => mq (mv ω) j))
    (η : ℕ → Ω → ℕ → ℝ) (hη : ∀ t i, Measurable[ℱ (t + 1)] (fun ω => η t ω i))
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A ∩ {ω | mq (mv ω) t = p0},
          ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ ≤
        ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) *
          μ (A ∩ {ω | mq (mv ω) t = p0}))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ)
    (e : ℕ → Ω → ℕ → ℝ)
    (hest : ∀ ω i, mv ω i = .stop → (ck ω i).ξh =
      K.est S.lam (fun j ω => mq (mv ω) j) (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff
        (mcount (mv ω) i) ω)
    (hrad : ∀ ω i, mv ω i = .stop →
      K.beta S.lam δ R (fun j ω => mq (mv ω) j) (mcount (mv ω) i) ω +
        Real.sqrt (recAllow K (fun j ω => mq (mv ω) j) e (mcount (mv ω) i) ω) ≤ (ck ω i).b) :
    (∀ ω, ∃ T, mv ω T = .stop ∧ (∀ j < T, mv ω j ≠ .stop) ∧ S.Enabled (ck ω T) .stop ∧
      mcount (mv ω) T = T ∧ (T : ℝ) ≤ S.Nmax ∧
      ∀ T' ≤ T, ∀ bbar : ℝ, (∀ i < T', (mv ω i).isFirst → (ck ω i).b ≤ bbar) →
        ∑ s ∈ range T', (mv ω s).val S.cost 0 ≤
          2 * S.H * S.cmax / S.cmin * (bbar ^ 2 * S.Γ / (3 * S.ε / 4) ^ 2 + S.cmax) *
            (Fintype.card r *
              Real.log (1 + mcount (mv ω) T' * S.LB / (Fintype.card r * S.lam)))) ∧
    μ {ω | ∃ T, mv ω T = .stop ∧ (∀ j < T, mv ω j ≠ .stop) ∧
      ∃ b', S.ε < (S.x b' - S.x (ck ω T).a) ⬝ᵥ ξ} ≤ ENNReal.ofReal δ := by
  have hconf : μ {ω | ∃ i, mv ω i = .stop ∧ (ck ω i).b < Real.sqrt ((ξ - (ck ω i).ξh) ⬝ᵥ
      S.runG (mv ω) i *ᵥ (ξ - (ck ω i).ξh))} ≤ ENNReal.ofReal δ := by
    refine (measure_mono ?_).trans (panel_radius_recording_whp K ℱ S.hlam hδ hR
      (fun j ω => mq (mv ω) j) hpt η hη hsub ξ ξ0 hξ hoff e)
    rintro ω ⟨i, hi, hlt⟩
    refine ⟨mcount (mv ω) i, ?_⟩
    have hG : S.runG (mv ω) i =
        K.G S.lam (fun j ω => mq (mv ω) j) (mcount (mv ω) i) ω := by
      rw [S.runG_eq_pdsg, hSB]
      rfl
    rw [hG, hest ω i hi, quad_neg_sub] at hlt
    exact lt_of_le_of_lt (hrad ω i hi) hlt
  have h := panel_run_complete S mv ck hrun ξ hconf
  exact ⟨h.1, h.2.1⟩

end RunModels

/-! ### A non-trivial run of the contrast safeguard -/

section DemoV

open scoped ENNReal

/-- A one-dimensional instance: node `0` is the leader terminal `y` (feature `0`, below the
action `true`), node `1` a terminal `z` (feature `1`, below the action `false`), node `2`
the frontier node hiding `z`.  `V₀ = I`, unit costs, `ε = 1/2`, `H = 1`, constant radius. -/
noncomputable def demoS : VProto (Fin 1) (Fin 3) where
  V0 := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  lam := 1
  Lsq := 1
  cmin := 1
  cmax := 1
  ε := 1 / 2
  B0 := 1
  B1 := 0
  H := 1
  feat := fun x => if x = 1 then fun _ => 1 else 0
  cost := fun _ => 1
  hV0 := coercive_smul_one
  hlam := one_pos
  hL := zero_le_one
  hcmin := one_pos
  hcost := fun _ => ⟨le_rfl, le_rfl⟩
  hfeat := fun x => by split_ifs <;> simp [dotProduct]
  hε := by norm_num
  hB0 := one_pos
  hB1 := le_rfl
  hH := one_pos

/-- The run: expand the frontier node, measure the revealed terminal, stop. -/
def demoMv : ℕ → Move (Fin 3) (Fin 3)
  | 0 => .expand 2
  | 1 => .first 1
  | _ => .stop

/-- Estimated mean differences to the leader along the run. -/
noncomputable def demoDm (i : ℕ) (z : Fin 3) : ℝ := if z = 1 ∧ 2 ≤ i then -1 else 0

/-- The singleton caps `m_z - m_y + b ‖φ_z - φ_y‖_{V⁻¹}` along the run (`b = 1`). -/
noncomputable def demoCap (i : ℕ) (z : Fin 3) : ℝ :=
  demoDm i z + 1 * Real.sqrt (qinv (demoS.runV demoMv i) (demoS.feat z - demoS.feat 0))

/-- The checkpoint data of the run: before the expansion the cover is `{y, frontier}`,
afterwards `{y, z}`; exact caps and exact rates. -/
noncomputable def demoCk (i : ℕ) : VCk (Fin 1) (Fin 3) where
  b := 1
  cmt := 1
  νmt := 1
  r := 1
  W := 1
  cov := fun z => if i = 0 then z ≠ 1 else z ≠ 2
  term := fun z => z ≠ 2
  y := 0
  U := fun z => if z = 2 then 2 else demoCap i z
  dm := demoDm i
  L := fun x => crate (demoS.runV demoMv i) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (demoS.feat x) (demoS.cost x)

lemma demo_feat0 : demoS.feat 0 = 0 := by
  show (if (0 : Fin 3) = 1 then (fun _ : Fin 1 => (1 : ℝ)) else 0) = 0
  simp

lemma demo_feat1 : demoS.feat 1 = fun _ => 1 := by
  show (if (1 : Fin 3) = 1 then (fun _ : Fin 1 => (1 : ℝ)) else 0) = _
  simp

lemma demoU_of_ne {i : ℕ} {z : Fin 3} (h : z ≠ 2) : (demoCk i).U z = demoCap i z := by
  show (if z = 2 then (2 : ℝ) else demoCap i z) = _
  simp [h]

lemma demo_cov {i : ℕ} (hi : 1 ≤ i) {z : Fin 3} (hz : z ≠ 2) : (demoCk i).cov z := by
  show (if i = 0 then z ≠ 1 else z ≠ 2)
  simp [show i ≠ 0 by omega, hz]

lemma demo_term {i : ℕ} {z : Fin 3} (hz : z ≠ 2) : (demoCk i).term z := hz

lemma demo_qinv_le (i : ℕ) (x : Fin 1 → ℝ) : qinv (demoS.runV demoMv i) x ≤ x ⬝ᵥ x := by
  have h := (demoS.runV_coercive demoMv i).qinv_le demoS.hlam x
  have h1 : demoS.lam = 1 := rfl
  rwa [h1, div_one] at h

lemma demo_runV_one : demoS.runV demoMv 1 = 1 := by
  show (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + ∑ s ∈ range 1,
    (demoMv s).val (fun x => vecMulVec (demoS.feat x) (demoS.feat x)) 0 = 1
  simp [demoMv, Move.val]

lemma demo_coercive_one : Coercive (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  have h := coercive_smul_one (n := Fin 1) (lam := (1 : ℝ))
  rwa [one_smul] at h

lemma demo_qinv_one : qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) = 1 := by
  simp [qinv, dotProduct]

lemma demo_gateT (i : ℕ) : demoS.gateT (demoCk i) = 9 / 512 := by
  show (3 * (1 / 2 : ℝ) / 4) ^ 2 / (4 * (1 : ℝ) ^ 2 * 1 * (1 + 1)) = 9 / 512
  norm_num

/-- The checkpoint contract holds along the demo run. -/
lemma demo_valid (i nm : ℕ) (expd : Fin 3 → Prop) (hexp : ∀ v, expd v → 1 ≤ i) :
    demoS.CkValid (demoCk i) (demoS.runV demoMv i) nm expd where
  hy := by
    constructor
    · show (if i = 0 then (0 : Fin 3) ≠ 1 else (0 : Fin 3) ≠ 2)
      split_ifs <;> decide
    · show (0 : Fin 3) ≠ 2
      decide
  hb := by show (0 : ℝ) < 1; norm_num
  hgrow := by show (1 : ℝ) ^ 2 ≤ 1 + 0 * _; norm_num
  hW := by
    show Function.Injective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec
    intro u v h
    simpa using h
  hc := fun x _ _ => le_refl (1 : ℝ)
  hcm := le_refl (1 : ℝ)
  hν := fun x _ _ => (demo_qinv_le i _).trans (demoS.hfeat x)
  hνm := by show (1 : ℝ) ≤ 1 / 1; norm_num
  hS := fun z _ _ => ⟨_, one_mulVec _⟩
  hcap := fun z _ ht => by
    rw [demoU_of_ne ht]
    show demoCap i z ≤ demoDm i z +
      1 * Real.sqrt (qinv (demoS.runV demoMv i) (demoS.feat z - demoS.feat 0)) + (1 / 2) / 8
    unfold demoCap
    linarith
  hlead := fun z _ _ => by
    show demoDm i z ≤ (1 / 2) / 8
    unfold demoDm
    split_ifs <;> norm_num
  hL := fun x _ _ => by
    refine ⟨le_refl _, ?_⟩
    show crate (demoS.runV demoMv i) (1 : Matrix (Fin 1) (Fin 1) ℝ) (demoS.feat x)
      (demoS.cost x) - crate (demoS.runV demoMv i) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (demoS.feat x) (demoS.cost x) ≤ demoS.gateT (demoCk i) / 8
    rw [sub_self, demo_gateT]
    norm_num
  hfresh := fun v hv hc => by
    have hi := hexp v hv
    have h2 : v = 2 := not_not.mp hc.2
    have h1 : (if i = 0 then v ≠ 1 else v ≠ 2) := hc.1
    rw [h2] at h1
    split_ifs at h1 with h0
    · omega
    · exact h1 rfl

/-- **The demo run is a legal run of the state machine**: step 0 expands the active frontier
node, step 1 measures the revealed terminal (the gate passes: `T/2 = 9/1024 ≤ log 2`),
step 2 stops. -/
theorem demoRun_legal (i : ℕ) (hns : ∀ j < i, demoMv j ≠ .stop) :
    demoS.LegalAt demoMv demoCk i := by
  match i, hns with
  | 0, _ =>
    refine ⟨fun h => h.elim, fun _ => ⟨demo_valid 0 _ _ fun v ⟨j, hj, _⟩ => by omega, ?_⟩⟩
    show (if (0 : ℕ) = 0 then (2 : Fin 3) ≠ 1 else (2 : Fin 3) ≠ 2) ∧ ¬ ((2 : Fin 3) ≠ 2) ∧
      (1 / 2 : ℝ) < (if (2 : Fin 3) = 2 then (2 : ℝ) else demoCap 0 2)
    refine ⟨by decide, by decide, by norm_num⟩
  | 1, _ =>
    refine ⟨fun h => h.elim, fun _ => ⟨demo_valid 1 _ _ fun _ _ => le_refl 1, ?_⟩⟩
    have hU1 : (demoCk 1).U 1 = 1 := by
      rw [demoU_of_ne (by decide)]
      unfold demoCap demoDm
      rw [demo_runV_one, demo_feat0, demo_feat1, sub_zero, demo_qinv_one]
      simp
    refine ⟨⟨1, demo_cov le_rfl (by decide), ?_⟩, demo_cov le_rfl (by decide),
      demo_term (by decide), ?_⟩
    · rw [hU1]
      show (1 / 2 : ℝ) < 1
      norm_num
    · rw [demo_gateT]
      show (9 / 512 : ℝ) / 2 ≤ crate (demoS.runV demoMv 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (demoS.feat 1) 1
      have hinj : Function.Injective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := fun u v h => by
        simpa using h
      have hsurj : Function.Surjective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := fun u =>
        ⟨u, one_mulVec u⟩
      unfold crate
      rw [demo_runV_one, demo_feat1, (cinfo_full demo_coercive_one one_pos hinj hsurj _).2,
        demo_qinv_one, div_one]
      have h2 := Real.log_two_gt_d9
      norm_num at h2 ⊢
      linarith
  | 2, _ =>
    refine ⟨fun h => h.elim, fun _ => ⟨demo_valid 2 _ _ fun _ _ => by omega, ?_⟩⟩
    intro z hz
    have hz2 : z ≠ 2 := hz
    rw [demoU_of_ne hz2]
    show demoCap 2 z ≤ 1 / 2
    unfold demoCap demoDm
    have hq := demo_qinv_le 2 (demoS.feat z - demoS.feat 0)
    have hs0 := Real.sqrt_nonneg (qinv (demoS.runV demoMv 2) (demoS.feat z - demoS.feat 0))
    by_cases h1 : z = 1
    · have hs : Real.sqrt (qinv (demoS.runV demoMv 2) (demoS.feat z - demoS.feat 0)) ≤ 1 :=
        Real.sqrt_le_one.mpr (hq.trans (by
          rw [h1, demo_feat0, demo_feat1, sub_zero]
          simp [dotProduct]))
      simp only [h1, true_and, show (2 : ℕ) ≤ 2 from le_rfl, ↓reduceIte] at hs ⊢
      linarith
    · have h0 : z = 0 := by omega
      have hq0 : qinv (demoS.runV demoMv 2) (demoS.feat z - demoS.feat 0) = 0 := by
        rw [h0, sub_self]
        simp [qinv]
      rw [hq0]
      simp [h1]
  | (k + 3), hns => exact absurd rfl (hns 2 (by omega))

/-- The true parameter of the demo: `θ* = -1` (so `z` has mean `-1 < 0 =` mean of `y`). -/
def demoθ : Fin 1 → ℝ := fun _ => -1

/-- `y` lies below the action `true`, `z` below the action `false`. -/
def demoUnder (a : Bool) (z : Fin 3) : Prop := if a then z = 0 else z = 1

lemma demo_stop_iff {T : ℕ} (hT : demoMv T = .stop) (hns : ∀ j < T, demoMv j ≠ .stop) :
    T = 2 := by
  rcases Nat.lt_trichotomy T 2 with h | h | h
  · interval_cases T <;> simp [demoMv] at hT
  · exact h
  · exact absurd rfl (hns 2 h)

/-- The sound-outside-cover contract holds at the stopping checkpoint of the demo (with the
exact estimate `θ̂ = θ*`). -/
lemma demo_sound : demoS.StopSound (demoCk 2) (demoS.runV demoMv 2) demoθ demoθ
    (fun z => demoS.feat z ⬝ᵥ demoθ) demoUnder true where
  hya := by show (if true then (0 : Fin 3) = 0 else (0 : Fin 3) = 1); simp
  hlin := fun z _ _ => rfl
  hcapL := fun z _ ht hu => by
    have hz2 : z ≠ 2 := ht
    have hz0 : z ≠ 0 := fun h => hu (by rw [h]; show (if true then (0 : Fin 3) = 0 else _); simp)
    have hz1 : z = 1 := by omega
    rw [demoU_of_ne hz2, hz1]
    have h1 : (demoS.feat 1 - demoS.feat 0) ⬝ᵥ demoθ = -1 := by
      rw [demo_feat0, demo_feat1, sub_zero]
      simp [dotProduct, demoθ]
    have h2 : demoDm 2 1 = -1 := by simp [demoDm]
    show (demoS.feat 1 - demoS.feat 0) ⬝ᵥ demoθ + 1 * Real.sqrt (qinv (demoS.runV demoMv 2)
      (demoS.feat 1 - demoS.feat 0)) ≤ demoCap 2 1
    unfold demoCap
    rw [h1, h2]
  hcover := fun _ z a' hz hn _ => by
    exfalso
    apply hn
    cases a'
    · have hz1 : z = 1 := hz
      rw [hz1]
      exact ⟨demo_cov (by omega) (by decide), demo_term (by decide)⟩
    · have hz0 : z = 0 := hz
      rw [hz0]
      exact ⟨demo_cov (by omega) (by decide), demo_term (by decide)⟩

/-- **A non-trivial run: all hypotheses of `v13_b_run_complete` are jointly satisfiable.**
The demo run (one expansion, one gate-accepted measurement, then stop) is legal, its
stopping checkpoint carries a sound outside cover, and the confidence contract holds; the
theorem then yields: the run stops at step `2` after one measurement, and the returned
action is `ε`-optimal except with probability at most `δ` (here: never). -/
theorem demoRun_complete (μ : Measure Unit) (δ : ℝ) :
    (∃ T, demoMv T = .stop ∧ (∀ j < T, demoMv j ≠ .stop) ∧ demoS.Enabled (demoCk T) .stop ∧
      T = 2 ∧ mcount demoMv T = 1) ∧
    μ {_ω : Unit | ∃ T, demoMv T = .stop ∧ (∀ j < T, demoMv j ≠ .stop) ∧
      ∃ a' z', demoUnder a' z' ∧ ∀ z, demoUnder true z →
        demoS.feat z ⬝ᵥ demoθ + demoS.ε < demoS.feat z' ⬝ᵥ demoθ} ≤ ENNReal.ofReal δ := by
  have hconf : μ {_ω : Unit | ∃ i, demoMv i = .stop ∧ (demoCk i).b < Real.sqrt
      ((demoθ - demoθ) ⬝ᵥ demoS.runV demoMv i *ᵥ (demoθ - demoθ))} ≤ ENNReal.ofReal δ := by
    have hempty : {_ω : Unit | ∃ i, demoMv i = .stop ∧ (demoCk i).b < Real.sqrt
        ((demoθ - demoθ) ⬝ᵥ demoS.runV demoMv i *ᵥ (demoθ - demoθ))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨i, _, hlt⟩ => ?_
      rw [sub_self, zero_dotProduct, Real.sqrt_zero] at hlt
      have hlt' : (1 : ℝ) < 0 := hlt
      norm_num at hlt'
    rw [hempty]
    simp
  have h := v13_b_run_complete (μ := μ) demoS (fun _ => demoMv) (fun _ => demoCk)
    (fun _ i hns => demoRun_legal i hns) (δ := δ) demoθ (fun _ _ => demoθ) hconf
    (fun z => demoS.feat z ⬝ᵥ demoθ) demoUnder (fun _ _ => true)
    (fun _ i hi hns => by
      have h2 := demo_stop_iff hi hns
      subst h2
      exact demo_sound)
  refine ⟨?_, h.2.1⟩
  obtain ⟨T, hT, hns, hE, -⟩ := h.1 ()
  have h2 := demo_stop_iff hT hns
  refine ⟨T, hT, hns, hE, h2, ?_⟩
  subst h2
  have h1 := mcount_succ_of_meas demoMv (i := 1) trivial
  have h0 := mcount_succ_of_not demoMv (i := 0) id
  have hz := mcount_zero demoMv
  norm_num at h0 h1
  omega

end DemoV

/-! ### A non-trivial run of the restricted-panel protocol -/

section DemoP

open scoped ENNReal

/-- A one-dimensional panel instance: one catalogue panel with information matrix `B = 1`
and unit cost (design weight `1`, `M_des = 1`), two roots with coordinates `1` (`true`) and
`0` (`false`), `λ = 1`, `ε = 1/2`, `H = 1`, constant radius. -/
noncomputable def demoP : PProto (Fin 1) Unit Bool where
  lam := 1
  LB := 1
  cmin := 1
  cmax := 1
  ε := 1 / 2
  B0 := 1
  B1 := 0
  Γ := 1
  μ0 := 1
  H := 1
  Bp := fun _ => 1
  cost := fun _ => 1
  w := fun _ => 1
  x := fun b => if b then fun _ => 1 else 0
  hlam := one_pos
  hBp := fun _ => PosSemidef.one
  hLB0 := zero_le_one
  hLB := fun _ => by simp
  hcmin := one_pos
  hcost := fun _ => ⟨le_rfl, le_rfl⟩
  hw := fun _ => zero_le_one
  hwc := by simp
  hμ0 := one_pos
  hM := by simpa using demo_coercive_one
  hΓ := fun a b => by
    have hM : Coercive (∑ _p : Unit, (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
      simpa using demo_coercive_one
    refine (hM.qinv_le one_pos _).trans ?_
    rw [div_one]
    cases a <;> cases b <;> simp [dotProduct]
  hε := by norm_num
  hB0 := one_pos
  hB1 := le_rfl
  hH := one_pos

/-- The run: take the catalogue panel once, then stop. -/
def demoPMv : ℕ → Move Unit Empty
  | 0 => .first ()
  | _ => .stop

/-- The true parameter `ξ = -1`: the root `false` (coordinate `0`) is the better one. -/
def demoξ : Fin 1 → ℝ := fun _ => -1

/-- The estimates along the run: the prior centre `0` before the panel, `ξ` afterwards. -/
noncomputable def demoPξh (i : ℕ) : Fin 1 → ℝ := if i = 0 then 0 else demoξ

/-- The exact upper bounds `(x_b - x_a)ᵀ ξ̂ + b ‖x_b - x_a‖_{G⁻¹}` for the root `a = false`. -/
noncomputable def demoPCap (i : ℕ) (b' : Bool) : ℝ :=
  (demoP.x b' - demoP.x false) ⬝ᵥ demoPξh i +
    1 * Real.sqrt (qinv (demoP.runG demoPMv i) (demoP.x b' - demoP.x false))

/-- The checkpoint data of the panel run. -/
noncomputable def demoPCk (i : ℕ) : PCk (Fin 1) Unit Bool where
  b := 1
  ξh := demoPξh i
  a := false
  gb := true
  U := demoPCap i
  Lr := fun p => demoP.rate (demoP.runG demoPMv i) p

lemma demoP_x_false : demoP.x false = 0 := rfl

lemma demoP_x_true : demoP.x true = fun _ => 1 := rfl

lemma demoP_runG_zero : demoP.runG demoPMv 0 = 1 := by
  show (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + ∑ s ∈ range 0,
    (demoPMv s).val demoP.Bp 0 = 1
  simp

lemma demoP_qinv_le (i : ℕ) (x : Fin 1 → ℝ) : qinv (demoP.runG demoPMv i) x ≤ x ⬝ᵥ x := by
  have h := (demoP.runG_coercive demoPMv i).qinv_le demoP.hlam x
  have h1 : demoP.lam = 1 := rfl
  rwa [h1, div_one] at h

lemma demoP_cap_false (i : ℕ) : demoPCap i false = 0 := by
  unfold demoPCap
  rw [sub_self]
  simp [qinv]

lemma demoP_gateT_le (i : ℕ) : demoP.gateT (demoPCk i) ≤ 1 := by
  have hq := demoP.hM.qinv_nonneg demoP.hμ0 (demoP.x true - demoP.x false)
  show (3 * (1 / 2 : ℝ) / 4) ^ 2 / ((1 : ℝ) ^ 2 *
    qinv (∑ p, demoP.w p • demoP.Bp p) (demoP.x true - demoP.x false) +
      1 * (3 * (1 / 2 : ℝ) / 4) ^ 2) ≤ 1
  refine div_le_one_of_le₀ ?_ ?_ <;> nlinarith

/-- The checkpoint contract holds along the panel demo run. -/
lemma demoP_valid (i nm : ℕ) :
    demoP.CkValid (demoPCk i) (demoP.runG demoPMv i) nm where
  hb := by show (0 : ℝ) < 1; norm_num
  hgrow := by show (1 : ℝ) ^ 2 ≤ 1 + 0 * _; norm_num
  hUl := fun b' => le_refl (demoPCap i b')
  hU := fun b' => by
    show demoPCap i b' ≤ demoPCap i b' + (1 / 2) / 8
    norm_num
  hroot := fun b' => by
    show (demoP.x b' - demoP.x false) ⬝ᵥ demoPξh i ≤ (1 / 2) / 8
    cases b'
    · rw [sub_self, zero_dotProduct]
      norm_num
    · rw [demoP_x_true, demoP_x_false, sub_zero]
      unfold demoPξh demoξ
      split_ifs <;> simp [dotProduct] <;> norm_num
  hviol := fun ⟨b', hb'⟩ => by
    cases b'
    · exfalso
      have h1 : demoP.ε < demoPCap i false := hb'
      rw [demoP_cap_false] at h1
      have h2 : (1 / 2 : ℝ) < 0 := h1
      norm_num at h2
    · exact hb'
  hLr := fun p => by
    refine ⟨le_refl _, ?_⟩
    show demoP.rate (demoP.runG demoPMv i) p - demoP.rate (demoP.runG demoPMv i) p ≤
      demoP.gateT (demoPCk i) / 8
    rw [sub_self]
    have := demoP.gateT_pos (demoPCk i)
    linarith

/-- **The panel demo run is a legal run of the state machine**: step 0 accepts the catalogue
panel (the root test fails for the contrast of the two roots, and the rate `log 2` passes
the gate), step 1 stops. -/
theorem demoPanel_legal (i : ℕ) (hns : ∀ j < i, demoPMv j ≠ .stop) :
    demoP.LegalAt demoPMv demoPCk i := by
  match i, hns with
  | 0, _ =>
    refine ⟨fun h => h.elim, fun _ => ⟨demoP_valid 0 _, ?_, ?_⟩⟩
    · show (1 / 2 : ℝ) < demoPCap 0 true
      unfold demoPCap demoPξh
      rw [demoP_runG_zero, demoP_x_true, demoP_x_false, sub_zero, demo_qinv_one]
      simp
      norm_num
    · have hT := demoP_gateT_le 0
      have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1).det = 2 := by
        simp
        norm_num
      show demoP.gateT (demoPCk 0) / 2 ≤
        Real.log ((demoP.runG demoPMv 0 + (1 : Matrix (Fin 1) (Fin 1) ℝ)).det /
          (demoP.runG demoPMv 0).det) / 1
      rw [demoP_runG_zero, hdet, det_one, div_one, div_one]
      have h2 := Real.log_two_gt_d9
      norm_num at h2
      linarith
  | 1, _ =>
    refine ⟨fun h => h.elim, fun _ => ⟨demoP_valid 1 _, ?_⟩⟩
    intro b'
    show demoPCap 1 b' ≤ 1 / 2
    cases b'
    · rw [demoP_cap_false]
      norm_num
    · unfold demoPCap
      have hq := demoP_qinv_le 1 (demoP.x true - demoP.x false)
      have hs : Real.sqrt (qinv (demoP.runG demoPMv 1) (demoP.x true - demoP.x false)) ≤ 1 :=
        Real.sqrt_le_one.mpr (hq.trans (by
          rw [demoP_x_true, demoP_x_false, sub_zero]
          simp [dotProduct]))
      have hd : (demoP.x true - demoP.x false) ⬝ᵥ demoPξh 1 = -1 := by
        rw [demoP_x_true, demoP_x_false, sub_zero]
        simp [dotProduct, demoPξh, demoξ]
      rw [hd]
      linarith
  | (k + 2), hns => exact absurd rfl (hns 1 (by omega))

lemma demoP_stop_iff {T : ℕ} (hT : demoPMv T = .stop) (hns : ∀ j < T, demoPMv j ≠ .stop) :
    T = 1 := by
  rcases Nat.lt_trichotomy T 1 with h | h | h
  · interval_cases T
    simp [demoPMv] at hT
  · exact h
  · exact absurd rfl (hns 1 h)

/-- **A non-trivial panel run: all hypotheses of `panel_run_complete` are jointly
satisfiable.**  The demo run (one gate-accepted panel, then stop) is legal and the
confidence contract holds at its stopping checkpoint; the theorem yields: the run stops at
step `1` after one panel, and the returned root has regret at most `ε` except with
probability at most `δ` (here: never). -/
theorem demoPanel_complete (μ : Measure Unit) (δ : ℝ) :
    (∃ T, demoPMv T = .stop ∧ (∀ j < T, demoPMv j ≠ .stop) ∧
      demoP.Enabled (demoPCk T) .stop ∧ T = 1 ∧ mcount demoPMv T = T) ∧
    μ {_ω : Unit | ∃ T, demoPMv T = .stop ∧ (∀ j < T, demoPMv j ≠ .stop) ∧
      ∃ b', demoP.ε < (demoP.x b' - demoP.x (demoPCk T).a) ⬝ᵥ demoξ} ≤ ENNReal.ofReal δ := by
  have hconf : μ {_ω : Unit | ∃ i, demoPMv i = .stop ∧ (demoPCk i).b < Real.sqrt
      ((demoξ - (demoPCk i).ξh) ⬝ᵥ demoP.runG demoPMv i *ᵥ (demoξ - (demoPCk i).ξh))} ≤
        ENNReal.ofReal δ := by
    have hempty : {_ω : Unit | ∃ i, demoPMv i = .stop ∧ (demoPCk i).b < Real.sqrt
        ((demoξ - (demoPCk i).ξh) ⬝ᵥ demoP.runG demoPMv i *ᵥ (demoξ - (demoPCk i).ξh))} =
          ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨i, hi, hlt⟩ => ?_
      have hi0 : i ≠ 0 := by
        rintro rfl
        simp [demoPMv] at hi
      have hξ : (demoPCk i).ξh = demoξ := by
        show (if i = 0 then 0 else demoξ) = demoξ
        simp [hi0]
      rw [hξ, sub_self, zero_dotProduct, Real.sqrt_zero] at hlt
      have hlt' : (1 : ℝ) < 0 := hlt
      norm_num at hlt'
    rw [hempty]
    simp
  have h := panel_run_complete (μ := μ) demoP (fun _ => demoPMv) (fun _ => demoPCk)
    (fun _ i hns => demoPanel_legal i hns) (δ := δ) demoξ hconf
  refine ⟨?_, h.2.1⟩
  obtain ⟨T, hT, hns, hE, hcnt, -⟩ := h.1 ()
  exact ⟨T, hT, hns, hE, demoP_stop_iff hT hns, hcnt⟩

end DemoP

end JointRootCert.FinalV13
