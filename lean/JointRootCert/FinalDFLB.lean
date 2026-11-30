/-
`prop:df-lower-bound` ("Nonparametric `[0,1]` distribution-free verification and multi-answer
PAC lower bounds", section "Information-Theoretic Limits of Root Certification"), in its
CORRECT form, on top of the shared machinery of `GenKL.lean` (adaptive procedures against
arbitrary observation laws, the stopped transport inequality, `KL_inf` on `[0,1]`).

## Model

* Terminals `ι` (finite) are the arms; an instance is `P : ι → Measure ℝ` with every `P x` a law
  on `[0,1]` (`GenKL.IsLaw01`), `mean (P x)` its mean.  Root actions `A`, supports
  `S : A → Finset ι`.
* `EpsOpt S ε m a` — `a` is `ε`-optimal for the mean vector `m`:
  `max_z m_z ≤ max_{y ∈ S(a)} m_y + ε` (the complement of `Alt_ε(a)`, `eq:active-alt`).
* A procedure is a `GenKL.Proc ι ℝ Sd` (randomised through a seed with law `ν`; it samples a
  terminal, may stop) with a decision rule `dec : Sd → List ℝ → A` (`MeasDec dec`:
  measurable fibres).  `PAC S Pr ν dec ε δ` — uniformly `(ε,δ)`-PAC over `𝒫([0,1])^M`: for EVERY
  instance `Q` of laws on `[0,1]`, the procedure stops and returns an `ε`-optimal action with
  probability at least `1 - δ` (`GenKL.probStop`).
* `expTau Pr ν P = ∑_x E_P[N_x(τ)] ∈ [0, ∞]` is `E_P[τ]` (`expTau_eq`: it is
  `sup_n ∑_{m<n} P(τ > m)`).  Nothing is assumed finite.
* `TDF P S ε` — the characteristic time `T_DF^*(P; S, ε)` of `eq:df-char-time`, as the inverse in
  `[0, ∞]` of `DFinv = sup_{w ∈ Δ} min_{z ∉ S} inf_{t ∈ [ε,1]} (w_z KL_inf⁺(P_z,t) +
  ∑_{y ∈ S, μ_y > t-ε} w_y KL_inf⁻(P_y,t-ε))`, with `KL_inf⁺ = GenKL.KinfUp`,
  `KL_inf⁻ = GenKL.KinfDown` (values in `[0,∞]`, `0 · ∞ = 0`).

## Results (all for `ε < 1`; see the remark on `ε = 1` at `df_core`)

* (a) `df_fixed_action`: `P(â = a) ≥ p_a > δ` ⟹ `E_P[τ] ≥ kl(p_a, δ) · T_DF^*(P; S(a), ε)`;
  `df_verification`, `df_unique_answer`: `E_P[τ] ≥ kl(1-δ, δ) · min_{a ∈ A_ε(P)} T_DF^*(P; S(a), ε)`.
* (b) `df_pac_union`, `df_pac_pigeonhole`, `df_pac_multi`: the two terms of `eq:df-pac-multi`
  and their maximum.
* (b), outsider-only bound, CORRECTED (manuscript error E1): `df_outsider`
  (`T_DF^* ≥ T_out^*` under `max_{y ∈ S} μ_y + ε ≤ 1`), `df_outsider_at`, `df_outsider_real`
  (the instance of `NewDF.df_outsider_bound` with `kp`, `km` the `KL_inf` quantities), and the
  formal counterexample `df_outsider_false` to the statement as printed.
* (b), Bernoulli ordering, CORRECTED (manuscript error E2): the intermediate claim
  `KL_inf⁺(P, ν) ≥ kl(μ, ν)` is false for `ν < μ` (`kinf_two_sided_false`); the final ordering
  `T_DF,Bern^* ≥ T_DF,NP^*` is nevertheless true as printed (`df_bern_ordering`), by a
  monotonicity argument that is not in the text; also for the one-sided replacement
  (`df_bern1_ordering`), and the Bernoulli instance with the same means is the hardest one
  (`TDF_bern01`, `df_bernoulli_hardest`).
* `pac_nonvacuous`: the hypothesis bundle is satisfiable.
-/
import JointRootCert.GenKL
import JointRootCert.NewDFb

namespace JointRootCert.FinalDFLB

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Topology
open JointRootCert.GenKL
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ## Definitions -/

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The objective of `eq:df-char-time` for abstract boundary divergences `kp` (upper, for the
outsider `z`) and `km` (lower, for the retained terminals) and means `m`:
`w_z kp_z(t) + ∑_{y ∈ S, m_y > t - ε} w_y km_y(t - ε)`. -/
def objG (kp km : ι → ℝ → ℝ≥0∞) (m : ι → ℝ) (S : Finset ι) (ε : ℝ) (w : ι → ℝ≥0∞) (z : ι)
    (t : ℝ) : ℝ≥0∞ :=
  w z * kp z t + ∑ y ∈ S.filter (fun y => t - ε < m y), w y * km y (t - ε)

/-- `sup_{w ∈ Δ} min_{z ∉ S} inf_{t ∈ [ε,1]} objG`: the inverse characteristic time. -/
def DFinvG (kp km : ι → ℝ → ℝ≥0∞) (m : ι → ℝ) (S : Finset ι) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (w : ι → ℝ≥0∞) (_ : ∑ i, w i = 1), ⨅ (z : ι) (_ : z ∉ S) (t : ℝ) (_ : t ∈ Set.Icc ε 1),
    objG kp km m S ε w z t

/-- The characteristic time for abstract boundary divergences, in `[0, ∞]`. -/
def TDFG (kp km : ι → ℝ → ℝ≥0∞) (m : ι → ℝ) (S : Finset ι) (ε : ℝ) : ℝ≥0∞ :=
  (DFinvG kp km m S ε)⁻¹

/-- `T_DF^*(P; S, ε)^{-1}` of `eq:df-char-time` (nonparametric: `KL_inf^±`). -/
def DFinv (P : ι → Measure ℝ) (S : Finset ι) (ε : ℝ) : ℝ≥0∞ :=
  DFinvG (fun z t => KinfUp (P z) t) (fun y t => KinfDown (P y) t) (fun y => mean (P y)) S ε

/-- **`T_DF^*(P; S, ε)`** of `eq:df-char-time`, in `[0, ∞]`.  (For `S = univ` the minimum over
`z ∉ S` is empty and `T_DF^* = 0`; the manuscript takes `S ⊊ [M]`.) -/
def TDF (P : ι → Measure ℝ) (S : Finset ι) (ε : ℝ) : ℝ≥0∞ :=
  TDFG (fun z t => KinfUp (P z) t) (fun y t => KinfDown (P y) t) (fun y => mean (P y)) S ε

/-- `T_DF,Bern^*`: `KL_inf^±(P_x, ν)` replaced by `kl(μ_x, ν)` (two-sided, as printed). -/
def TDFBern (μ : ι → ℝ) (S : Finset ι) (ε : ℝ) : ℝ≥0∞ :=
  TDFG (fun z t => bklE (μ z) t) (fun y t => bklE (μ y) t) μ S ε

/-- `T_DF,Bern^*` with the one-sided replacement `kl(μ_z, t) · 1[t > μ_z]` for the outsider. -/
def TDFBern1 (μ : ι → ℝ) (S : Finset ι) (ε : ℝ) : ℝ≥0∞ :=
  TDFG (fun z t => if μ z < t then bklE (μ z) t else 0) (fun y t => bklE (μ y) t) μ S ε

lemma TDF_eq (P : ι → Measure ℝ) (S : Finset ι) (ε : ℝ) : TDF P S ε = (DFinv P S ε)⁻¹ := rfl

variable {A : Type*} {Sd : Type*} [MeasurableSpace Sd]

/-- `a` is `ε`-optimal for the mean vector `m`: `max_z m_z ≤ max_{y ∈ S(a)} m_y + ε`. -/
def EpsOpt (S : A → Finset ι) (ε : ℝ) (m : ι → ℝ) (a : A) : Prop :=
  ∀ z, ∃ y ∈ S a, m z ≤ m y + ε

/-- Measurability of the decision rule (measurable fibres, for each history length). -/
def MeasDec (dec : Sd → List ℝ → A) : Prop :=
  ∀ (k : ℕ) (a : A), MeasurableSet {p : Sd × (Fin k → ℝ) | dec p.1 (List.ofFn p.2) = a}

/-- **Uniformly `(ε, δ)`-PAC over `𝒫([0,1])^M`**: on every instance `Q` of laws on `[0,1]` the
procedure stops and returns an `ε`-optimal root action with probability at least `1 - δ`. -/
def PAC (S : A → Finset ι) (Pr : Proc ι ℝ Sd) (ν : Measure Sd) (dec : Sd → List ℝ → A)
    (ε δ : ℝ) : Prop :=
  ∀ Q : ι → Measure ℝ, (∀ x, IsLaw01 (Q x)) →
    1 - δ ≤ (probStop Pr ν Q (fun s h => EpsOpt S ε (fun x => mean (Q x)) (dec s h))).toReal

/-- `E_P[τ] = ∑_x E_P[N_x(τ)] ∈ [0, ∞]`: expected number of samples before stopping. -/
def expTau (Pr : Proc ι ℝ Sd) (ν : Measure Sd) (P : ι → Measure ℝ) : ℝ≥0∞ :=
  ∑ i, expPullInf Pr ν P i

/-- `expTau` is `E_P[τ] = sup_n E_P[τ ∧ n] = sup_n ∑_{m<n} P(not halted before round m)`. -/
theorem expTau_eq (Pr : Proc ι ℝ Sd) (ν : Measure Sd) [IsProbabilityMeasure ν]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    expTau Pr ν P = ⨆ n, ∑ m ∈ range n, law Pr ν P m (hset Pr m)ᶜ := by
  unfold expTau expPullInf
  rw [ENNReal.finsetSum_iSup_of_monotone (fun i => expPull_mono Pr ν P i)]
  refine iSup_congr fun n => ?_
  unfold expPull
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have hU : (hset Pr m)ᶜ = ⋃ i ∈ (univ : Finset ι), pullSet Pr m i := by
    ext p; simp [pullSet_eq]
  rw [hU, measure_biUnion_finset ?_ (fun i _ => measurableSet_pullSet Pr m i)]
  intro i _ j _ hij
  refine Set.disjoint_left.2 fun p hp hq => hij ?_
  rw [mem_pullSet_iff] at hp hq
  exact hp.2.symm.trans hq.2

/-- Comparison of two characteristic times through their objectives. -/
lemma DFinvG_mono {kp km kp' km' : ι → ℝ → ℝ≥0∞} {m m' : ι → ℝ} {S : Finset ι} {ε : ℝ}
    (h : ∀ w z, z ∉ S → ∀ t ∈ Set.Icc ε 1, ∃ t' ∈ Set.Icc ε 1,
      objG kp km m S ε w z t' ≤ objG kp' km' m' S ε w z t) :
    DFinvG kp km m S ε ≤ DFinvG kp' km' m' S ε := by
  unfold DFinvG
  refine iSup₂_mono fun w _ => iInf₂_mono fun z hz => le_iInf₂ fun t ht => ?_
  obtain ⟨t', ht', hle⟩ := h w z hz t ht
  exact (iInf₂_le t' ht').trans hle

end Defs

/-! ## Infimum over product alternatives -/

section Combine

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sel {P : Measure ℝ} {Adm : Set (Measure ℝ)} (hne : Adm.Nonempty) {n e : ℝ≥0∞}
    (hn : n ≠ ⊤) (he : e ≠ 0) :
    ∃ Q ∈ Adm, n * klDiv P Q ≤ n * (⨅ Q ∈ Adm, klDiv P Q) + e := by
  obtain ⟨Q0, hQ0⟩ := hne
  by_cases hn0 : n = 0
  · exact ⟨Q0, hQ0, by simp [hn0]⟩
  by_cases hK : (⨅ Q ∈ Adm, klDiv P Q) = ⊤
  · refine ⟨Q0, hQ0, ?_⟩
    rw [hK, ENNReal.mul_top hn0, top_add]; exact le_top
  have hlt : (⨅ Q ∈ Adm, klDiv P Q) < (⨅ Q ∈ Adm, klDiv P Q) + e / n :=
    ENNReal.lt_add_right hK (ENNReal.div_pos he hn).ne'
  obtain ⟨Q, hQ⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hQA, hQ⟩ := iInf_lt_iff.1 hQ
  refine ⟨Q, hQA, ?_⟩
  calc n * klDiv P Q ≤ n * ((⨅ Q ∈ Adm, klDiv P Q) + e / n) := mul_le_mul' le_rfl hQ.le
    _ = n * (⨅ Q ∈ Adm, klDiv P Q) + e := by rw [mul_add, ENNReal.mul_div_cancel hn0 hn]

/-- If a bound `c ≤ ∑_x N_x KL(P_x ‖ Q_x)` holds for every alternative that moves the arm `z`
into `Az`, the arms of `F` into `Ay` and nothing else, then it holds with the infima of the
divergences (finite `N`, nonempty admissible sets). -/
lemma combine {P : ι → Measure ℝ} (hP : ∀ x, IsProbabilityMeasure (P x)) {N : ι → ℝ≥0∞}
    (hN : ∀ x, N x ≠ ⊤) {z : ι} {F : Finset ι} (hz : z ∉ F) {Az Ay : Set (Measure ℝ)}
    (hAz : Az.Nonempty) (hAy : Ay.Nonempty) {c : ℝ≥0∞}
    (h : ∀ Q : ι → Measure ℝ, Q z ∈ Az → (∀ y ∈ F, Q y ∈ Ay) →
      (∀ x, x ≠ z → x ∉ F → Q x = P x) → c ≤ ∑ x, N x * klDiv (P x) (Q x)) :
    c ≤ N z * (⨅ Q ∈ Az, klDiv (P z) Q) + ∑ y ∈ F, N y * ⨅ Q ∈ Ay, klDiv (P y) Q := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0∞, k = (F.card : ℝ≥0∞) + 1 := ⟨_, rfl⟩
  have hk0 : k ≠ 0 := by rw [hk]; simp
  have hkt : k ≠ ⊤ := by rw [hk]; simp
  obtain ⟨e, he⟩ : ∃ e : ℝ≥0∞, e = (η : ℝ≥0∞) / k := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by
    rw [he]; exact (ENNReal.div_pos (by exact_mod_cast hη.ne') hkt).ne'
  obtain ⟨Qz, hQz, hQz'⟩ := sel (P := P z) hAz (hN z) he0
  choose Qy hQy hQy' using fun y => sel (P := P y) hAy (hN y) he0
  obtain ⟨Q, hQdef⟩ : ∃ Q : ι → Measure ℝ,
      Q = fun x => if x = z then Qz else if x ∈ F then Qy x else P x := ⟨_, rfl⟩
  have hQzz : Q z = Qz := by rw [hQdef]; simp
  have hQF : ∀ y ∈ F, Q y = Qy y := fun y hy => by
    have : y ≠ z := fun h => hz (h ▸ hy)
    rw [hQdef]; simp [this, hy]
  have hQo : ∀ x, x ≠ z → x ∉ F → Q x = P x := fun x h1 h2 => by rw [hQdef]; simp [h1, h2]
  have h0 := h Q (hQzz ▸ hQz) (fun y hy => (hQF y hy) ▸ hQy y) hQo
  have hsum : ∑ x, N x * klDiv (P x) (Q x) = ∑ x ∈ insert z F, N x * klDiv (P x) (Q x) := by
    symm
    refine Finset.sum_subset (subset_univ _) fun x _ hx => ?_
    rw [mem_insert, not_or] at hx
    have := hP x
    rw [hQo x hx.1 hx.2, klDiv_self, mul_zero]
  rw [hsum, sum_insert hz, hQzz] at h0
  calc c ≤ N z * klDiv (P z) Qz + ∑ x ∈ F, N x * klDiv (P x) (Q x) := h0
    _ ≤ (N z * (⨅ Q ∈ Az, klDiv (P z) Q) + e)
          + ∑ y ∈ F, (N y * (⨅ Q ∈ Ay, klDiv (P y) Q) + e) := by
        refine add_le_add hQz' (sum_le_sum fun y hy => ?_)
        rw [hQF y hy]; exact hQy' y
    _ = (N z * (⨅ Q ∈ Az, klDiv (P z) Q) + ∑ y ∈ F, N y * ⨅ Q ∈ Ay, klDiv (P y) Q) + k * e := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, hk]; ring
    _ = (N z * (⨅ Q ∈ Az, klDiv (P z) Q) + ∑ y ∈ F, N y * ⨅ Q ∈ Ay, klDiv (P y) Q) + η := by
        rw [he, ENNReal.mul_div_cancel hk0 hkt]

end Combine

/-! ## The lower bounds -/

section Lower

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Countable A] {Sd : Type*}
  [MeasurableSpace Sd] (S : A → Finset ι) (Pr : Proc ι ℝ Sd) (ν : Measure Sd)
  [IsProbabilityMeasure ν] (dec : Sd → List ℝ → A)

/-- One alternative: if no action of the event `T` is `ε`-optimal under `Q`, the transport
inequality gives `kl(p, δ) ≤ ∑_x E_P[N_x(τ)] KL(P_x ‖ Q_x)`. -/
lemma alt_bound {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P Q : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hQ : ∀ x, IsLaw01 (Q x))
    {T : A → Prop} (hT : ∀ a, T a → ¬ EpsOpt S ε (fun x => mean (Q x)) a)
    {p : ℝ} (hδp : δ < p) (hp : p ≤ (probStop Pr ν P (fun s h => T (dec s h))).toReal) :
    ENNReal.ofReal (bkl p δ) ≤ ∑ x, expPullInf Pr ν P x * klDiv (P x) (Q x) := by
  have := fun x => (hP x).prob
  have := fun x => (hQ x).prob
  have hD : MeasPred fun s h => T (dec s h) := measPred_dec hdec T
  have hD' : MeasPred fun s h => EpsOpt S ε (fun x => mean (Q x)) (dec s h) :=
    measPred_dec hdec (EpsOpt S ε (fun x => mean (Q x)))
  have hsum := probStop_add_le_one Pr ν Q hD hD' (fun s h h1 h2 => hT _ h1 h2)
  have hq : (probStop Pr ν Q (fun s h => T (dec s h))).toReal ≤ δ := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hsum
    rw [ENNReal.toReal_add (probStop_ne_top _ _ _ _) (probStop_ne_top _ _ _ _),
      ENNReal.toReal_one] at h1
    have := hPAC Q hQ
    linarith
  have hq0 : 0 ≤ (probStop Pr ν Q (fun s h => T (dec s h))).toReal := ENNReal.toReal_nonneg
  have hp1 : (probStop Pr ν P (fun s h => T (dec s h))).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (probStop_le_one Pr ν P fun s h => T (dec s h))
    simpa using this
  exact (ofReal_bkl_le_bklE p δ).trans (((bklE_mono_left (hq0.trans hq) hδp.le hp hp1).trans
    (bklE_anti_left hq0 hq (hδp.le.trans hp) hp1)).trans (transport_stopped_pull Pr ν P Q hD))

/-- The pointwise bound: for every outsider `z ∉ U` and level `t ∈ [ε, 1]`,
`kl(p, δ) ≤ N_z KL_inf⁺(P_z, t) + ∑_{y ∈ U, μ_y > t-ε} N_y KL_inf⁻(P_y, t-ε)` with
`N_x = E_P[N_x(τ)] < ∞`.  For `t < 1` the alternatives have `mean Q_z > t`, `mean Q_y ≤ t - ε`
(strict and non-strict `KL_inf⁺` agree, `KinfUpS_eq_KinfUp`); for `t = 1` they have
`mean Q_z = 1`, `mean Q_y < 1 - ε` (`KinfDownS_eq_KinfDown`, using `ε < 1`). -/
lemma pointwise {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hε1 : ε < 1) {T : A → Prop} {U : Finset ι}
    (hTU : ∀ a, T a → S a ⊆ U) {p : ℝ} (hδp : δ < p)
    (hp : p ≤ (probStop Pr ν P (fun s h => T (dec s h))).toReal)
    (hN : ∀ x, expPullInf Pr ν P x ≠ ⊤) {z : ι} (hz : z ∉ U) {t : ℝ} (ht : t ∈ Set.Icc ε 1) :
    ENNReal.ofReal (bkl p δ) ≤ objG (fun z t => KinfUp (P z) t) (fun y t => KinfDown (P y) t)
      (fun y => mean (P y)) U ε (expPullInf Pr ν P) z t := by
  have hd0 : IsLaw01 (Measure.dirac (0 : ℝ)) := isLaw01_dirac ⟨le_rfl, zero_le_one⟩
  have hd1 : IsLaw01 (Measure.dirac (1 : ℝ)) := isLaw01_dirac ⟨zero_le_one, le_rfl⟩
  have hm0 : mean (Measure.dirac (0 : ℝ)) = 0 := by simp [mean]
  have hm1 : mean (Measure.dirac (1 : ℝ)) = 1 := by simp [mean]
  simp only [objG]
  rcases ht.2.lt_or_eq with ht1 | ht1
  · have hzF : z ∉ U.filter (fun y => t - ε < mean (P y)) := fun h => hz (mem_filter.1 h).1
    have hc := combine (fun x => (hP x).prob) hN hzF
      (Az := {Q | IsLaw01 Q ∧ t < mean Q}) (Ay := {Q | IsLaw01 Q ∧ mean Q ≤ t - ε})
      ⟨_, hd1, by rw [hm1]; exact ht1⟩ ⟨_, hd0, by rw [hm0]; linarith [ht.1]⟩
      (c := ENNReal.ofReal (bkl p δ)) ?_
    · refine hc.trans (add_le_add (mul_le_mul' le_rfl ?_)
        (sum_le_sum fun y _ => mul_le_mul' le_rfl ?_))
      · rw [← KinfUpS_eq_KinfUp (hP z).prob ht1]
        exact le_KinfUpS fun Q hQ hm => iInf₂_le Q ⟨hQ, hm⟩
      · exact le_KinfDown fun Q hQ hm => iInf₂_le Q ⟨hQ, hm⟩
    · intro Q hQz hQF hQo
      have hQ : ∀ x, IsLaw01 (Q x) := fun x => by
        by_cases h1 : x = z
        · rw [h1]; exact hQz.1
        · by_cases h2 : x ∈ U.filter (fun y => t - ε < mean (P y))
          · exact (hQF x h2).1
          · rw [hQo x h1 h2]; exact hP x
      refine alt_bound S Pr ν dec hdec hPAC hP hQ (fun a ha hopt => ?_) hδp hp
      obtain ⟨y, hy, hle⟩ := hopt z
      have hyU := hTU a ha hy
      have hyz : y ≠ z := fun h => hz (h ▸ hyU)
      have hmy : mean (Q y) ≤ t - ε := by
        by_cases h2 : y ∈ U.filter (fun y => t - ε < mean (P y))
        · exact (hQF y h2).2
        · rw [hQo y hyz h2]
          exact not_lt.1 fun h => h2 (mem_filter.2 ⟨hyU, h⟩)
      have hmz : t < mean (Q z) := hQz.2
      have hle' : mean (Q z) ≤ mean (Q y) + ε := hle
      linarith
  · have hpos : 0 < t - ε := by rw [ht1]; linarith
    have hzF : z ∉ U.filter (fun y => t - ε ≤ mean (P y)) := fun h => hz (mem_filter.1 h).1
    have hc := combine (fun x => (hP x).prob) hN hzF
      (Az := {Q | IsLaw01 Q ∧ t ≤ mean Q}) (Ay := {Q | IsLaw01 Q ∧ mean Q < t - ε})
      ⟨_, hd1, by rw [hm1]; exact ht.2⟩ ⟨_, hd0, by rw [hm0]; exact hpos⟩
      (c := ENNReal.ofReal (bkl p δ)) ?_
    · refine hc.trans (add_le_add (mul_le_mul' le_rfl ?_) ?_)
      · exact le_KinfUp fun Q hQ hm => iInf₂_le Q ⟨hQ, hm⟩
      · have hsub : U.filter (fun y => t - ε < mean (P y)) ⊆
            U.filter (fun y => t - ε ≤ mean (P y)) := fun y hy =>
          mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.le⟩
        calc ∑ y ∈ U.filter (fun y => t - ε ≤ mean (P y)), expPullInf Pr ν P y *
              ⨅ Q ∈ {Q | IsLaw01 Q ∧ mean Q < t - ε}, klDiv (P y) Q
            ≤ ∑ y ∈ U.filter (fun y => t - ε ≤ mean (P y)), expPullInf Pr ν P y *
              KinfDown (P y) (t - ε) := by
              refine sum_le_sum fun y _ => mul_le_mul' le_rfl ?_
              rw [← KinfDownS_eq_KinfDown (hP y).prob hpos]
              exact le_KinfDownS fun Q hQ hm => iInf₂_le Q ⟨hQ, hm⟩
          _ = ∑ y ∈ U.filter (fun y => t - ε < mean (P y)), expPullInf Pr ν P y *
              KinfDown (P y) (t - ε) := by
              symm
              refine sum_subset hsub fun y hy hny => ?_
              have hmy : mean (P y) ≤ t - ε := by
                by_contra hcon
                exact hny (mem_filter.2 ⟨(mem_filter.1 hy).1, not_le.1 hcon⟩)
              rw [KinfDown_eq_zero (hP y) hmy, mul_zero]
    · intro Q hQz hQF hQo
      have hQ : ∀ x, IsLaw01 (Q x) := fun x => by
        by_cases h1 : x = z
        · rw [h1]; exact hQz.1
        · by_cases h2 : x ∈ U.filter (fun y => t - ε ≤ mean (P y))
          · exact (hQF x h2).1
          · rw [hQo x h1 h2]; exact hP x
      refine alt_bound S Pr ν dec hdec hPAC hP hQ (fun a ha hopt => ?_) hδp hp
      obtain ⟨y, hy, hle⟩ := hopt z
      have hyU := hTU a ha hy
      have hyz : y ≠ z := fun h => hz (h ▸ hyU)
      have hmy : mean (Q y) < t - ε := by
        by_cases h2 : y ∈ U.filter (fun y => t - ε ≤ mean (P y))
        · exact (hQF y h2).2
        · rw [hQo y hyz h2]
          exact not_le.1 fun h => h2 (mem_filter.2 ⟨hyU, h⟩)
      have hmz : t ≤ mean (Q z) := hQz.2
      have hle' : mean (Q z) ≤ mean (Q y) + ε := hle
      linarith

/-- **Core of `prop:df-lower-bound`** (a) and (b).  Let the procedure be uniformly
`(ε, δ)`-PAC over `𝒫([0,1])^M`, `ε < 1`, `P` an instance of laws on `[0,1]`, `T` a set of
actions all of whose supports lie in `U`, and `P(τ < ∞, â ∈ T) ≥ p > δ`.  Then
`E_P[τ] ≥ kl(p, δ) · T_DF^*(P; U, ε)`, in `[0, ∞]`; `E_P[τ]` is not assumed finite.

Remark (`ε = 1`): the hypothesis `ε < 1` cannot be dropped for `T_DF^*` as defined in
`eq:df-char-time`: at `ε = 1`, `t = 1`, an outsider `δ_1` and retained laws `δ_0`, the objective
vanishes (`T_DF^* = ∞`) although every action is `1`-optimal on every instance and can be
returned without samples. -/
theorem df_core {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hε1 : ε < 1) {T : A → Prop} {U : Finset ι}
    (hTU : ∀ a, T a → S a ⊆ U) {p : ℝ} (hδp : δ < p)
    (hp : p ≤ (probStop Pr ν P (fun s h => T (dec s h))).toReal) :
    ENNReal.ofReal (bkl p δ) * TDF P U ε ≤ expTau Pr ν P := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = ENNReal.ofReal (bkl p δ) := ⟨_, rfl⟩
  rw [← hc]
  by_cases hTtop : expTau Pr ν P = ⊤
  · rw [hTtop]; exact le_top
  have hTdef : expTau Pr ν P = ∑ i, expPullInf Pr ν P i := rfl
  have hN : ∀ x, expPullInf Pr ν P x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hTtop (hTdef ▸ single_le_sum (f := expPullInf Pr ν P)
      (fun _ _ => zero_le) (mem_univ x))
  have hpt : ∀ z, z ∉ U → ∀ t ∈ Set.Icc ε 1, c ≤ objG (fun z t => KinfUp (P z) t)
      (fun y t => KinfDown (P y) t) (fun y => mean (P y)) U ε (expPullInf Pr ν P) z t :=
    fun z hz t ht => hc ▸ pointwise S Pr ν dec hdec hPAC hP hε1 hTU hδp hp hN hz ht
  by_cases hex : ∃ z, z ∉ U ∧ ∃ t, t ∈ Set.Icc ε 1
  · obtain ⟨z0, hz0, t0, ht0⟩ := hex
    by_cases hT0 : expTau Pr ν P = 0
    · have hN0 : expPullInf Pr ν P = fun _ => 0 := funext fun x =>
        (sum_eq_zero_iff.1 (hTdef ▸ hT0)) x (mem_univ x)
      have h := hpt z0 hz0 t0 ht0
      rw [hN0] at h
      simp only [objG, zero_mul, sum_const_zero, add_zero] at h
      rw [le_zero_iff.1 h, zero_mul]
      exact zero_le
    · obtain ⟨w, hw⟩ : ∃ w : ι → ℝ≥0∞, w = fun x => expPullInf Pr ν P x / expTau Pr ν P :=
        ⟨_, rfl⟩
      have hw1 : ∑ i, w i = 1 := by
        rw [hw]
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← hTdef]
        exact ENNReal.mul_inv_cancel hT0 hTtop
      have hNw : ∀ x, expPullInf Pr ν P x = expTau Pr ν P * w x := fun x => by
        rw [hw]; exact (ENNReal.mul_div_cancel hT0 hTtop).symm
      have hscale : ∀ z t, objG (fun z t => KinfUp (P z) t)
          (fun y t => KinfDown (P y) t) (fun y => mean (P y)) U ε (expPullInf Pr ν P) z t
          = expTau Pr ν P * objG (fun z t => KinfUp (P z) t)
          (fun y t => KinfDown (P y) t) (fun y => mean (P y)) U ε w z t := fun z t => by
        simp only [objG]
        rw [mul_add, mul_sum, ← mul_assoc, ← hNw z]
        congr 1
        refine sum_congr rfl fun y _ => ?_
        rw [← mul_assoc, ← hNw y]
      have hdiv : c / expTau Pr ν P ≤ DFinv P U ε := by
        unfold DFinv DFinvG
        refine le_iSup₂_of_le w hw1 (le_iInf₂ fun z hz => le_iInf₂ fun t ht => ?_)
        refine ENNReal.div_le_of_le_mul' ?_
        rw [← hscale]
        exact hpt z hz t ht
      have hmain : c ≤ expTau Pr ν P * DFinv P U ε := by
        calc c = expTau Pr ν P * (c / expTau Pr ν P) := (ENNReal.mul_div_cancel hT0 hTtop).symm
          _ ≤ expTau Pr ν P * DFinv P U ε := mul_le_mul' le_rfl hdiv
      rw [TDF_eq]
      calc c * (DFinv P U ε)⁻¹ ≤ expTau Pr ν P * DFinv P U ε * (DFinv P U ε)⁻¹ :=
            mul_le_mul' hmain le_rfl
        _ = expTau Pr ν P * (DFinv P U ε * (DFinv P U ε)⁻¹) := mul_assoc _ _ _
        _ ≤ expTau Pr ν P * 1 := mul_le_mul' le_rfl (ENNReal.mul_inv_le_one _)
        _ = expTau Pr ν P := mul_one _
  · -- no outsider (or no level): `T_DF^* = 0`
    obtain ⟨s⟩ : Nonempty Sd := ν.nonempty_of_neZero
    have htop : DFinv P U ε = ⊤ := by
      refine top_le_iff.1 ?_
      unfold DFinv DFinvG
      refine le_iSup₂_of_le (fun i => if i = Pr.next s [] then 1 else 0) (by simp)
        (le_iInf₂ fun z hz => le_iInf₂ fun t ht => absurd ⟨z, hz, t, ht⟩ hex)
    rw [TDF_eq, htop, ENNReal.inv_top, mul_zero]
    exact zero_le

/-- **`prop:df-lower-bound` (a), fixed-action verification bound.**  For a uniformly
`(ε, δ)`-PAC procedure over `𝒫([0,1])^M` (`ε < 1`) and an instance `P` of laws on `[0,1]`: if
`P(â = a) ≥ p_a > δ` then `E_P[τ] ≥ kl(p_a, δ) · T_DF^*(P; S(a), ε)`.  (The manuscript's
hypothesis `a ∈ A_ε(P)` is not needed: it follows from `p_a > δ`.)  Composition:
`GenKL.transport_stopped_pull` + `combine` (infimum over the alternatives, giving `KL_inf^±`) +
normalisation of `E_P[N_x(τ)]` to a point of the simplex. -/
theorem df_fixed_action {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hε1 : ε < 1) (a : A) {p : ℝ} (hδp : δ < p)
    (hp : p ≤ (probStop Pr ν P (fun s h => dec s h = a)).toReal) :
    ENNReal.ofReal (bkl p δ) * TDF P (S a) ε ≤ expTau Pr ν P :=
  df_core S Pr ν dec hdec hPAC hP hε1 (T := fun b => b = a) (U := S a)
    (by rintro b rfl; exact Subset.refl _) hδp hp

/-- **`prop:df-lower-bound` (a), verification of a fixed action**: if the `ε`-optimal action `a`
is returned with probability at least `1 - δ` (`δ < 1/2`), then
`E_P[τ] ≥ T_ver^* = kl(1-δ, δ) · min_{a ∈ A_ε(P)} T_DF^*(P; S(a), ε)`. -/
theorem df_verification {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hε1 : ε < 1) (hδ : δ < 1 / 2) (a : A)
    (ha : EpsOpt S ε (fun x => mean (P x)) a)
    (hver : 1 - δ ≤ (probStop Pr ν P (fun s h => dec s h = a)).toReal) :
    ENNReal.ofReal (bkl (1 - δ) δ) *
      (⨅ (b : A) (_ : EpsOpt S ε (fun x => mean (P x)) b), TDF P (S b) ε) ≤ expTau Pr ν P :=
  (mul_le_mul' le_rfl (iInf₂_le a ha)).trans
    (df_fixed_action S Pr ν dec hdec hPAC hP hε1 a (by linarith) hver)

lemma probStop_false (P : ι → Measure ℝ) : probStop Pr ν P (fun _ _ => False) = 0 := by
  have h : ∀ n, stopEv Pr (fun (_ : Sd) (_ : List ℝ) => False) n = ∅ := fun n =>
    Set.eq_empty_of_forall_notMem fun p hp => stoppedWith_false Pr p.1 _ hp
  simp [probStop, h]

/-- **`prop:df-lower-bound` (a), unique-answer bound**: when `|A_ε(P)| = 1` (at most one
`ε`-optimal action suffices), `E_P[τ] ≥ T_ver^*(P; ε, δ)
= kl(1-δ, δ) · min_{a ∈ A_ε(P)} T_DF^*(P; S(a), ε)`. -/
theorem df_unique_answer {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hε1 : ε < 1) (hδ : δ < 1 / 2)
    (huniq : ∀ a b, EpsOpt S ε (fun x => mean (P x)) a → EpsOpt S ε (fun x => mean (P x)) b →
      a = b) :
    ENNReal.ofReal (bkl (1 - δ) δ) *
      (⨅ (b : A) (_ : EpsOpt S ε (fun x => mean (P x)) b), TDF P (S b) ε) ≤ expTau Pr ν P := by
  have := fun x => (hP x).prob
  have h1 := hPAC P hP
  by_cases hex : ∃ a, EpsOpt S ε (fun x => mean (P x)) a
  · obtain ⟨a, ha⟩ := hex
    refine df_verification S Pr ν dec hdec hPAC hP hε1 hδ a ha (h1.trans ?_)
    exact ENNReal.toReal_mono (probStop_ne_top _ _ _ _)
      (probStop_mono Pr ν P fun s h hh => huniq _ _ hh ha)
  · have h2 : probStop Pr ν P (fun s h => EpsOpt S ε (fun x => mean (P x)) (dec s h)) ≤ 0 :=
      (probStop_mono Pr ν P fun s h hh => hex ⟨_, hh⟩).trans (probStop_false Pr ν P).le
    rw [le_zero_iff.1 h2] at h1
    simp only [ENNReal.toReal_zero] at h1
    linarith

end Lower

/-! ## Part (b): multi-answer bounds -/

section Multi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Fintype A] {Sd : Type*}
  [MeasurableSpace Sd] (S : A → Finset ι) (Pr : Proc ι ℝ Sd) (ν : Measure Sd)
  [IsProbabilityMeasure ν] (dec : Sd → List ℝ → A)

lemma stoppedWith_exists (T : A → Prop) (s : Sd) :
    ∀ h : List ℝ, stoppedWith Pr (fun s h => T (dec s h)) s h →
      ∃ a, T a ∧ stoppedWith Pr (fun s h => dec s h = a) s h
  | [] => fun hh => ⟨dec s [], hh.2, hh.1, rfl⟩
  | y :: h => fun hh => by
    rcases hh with hh | hh
    · obtain ⟨a, ha, h'⟩ := stoppedWith_exists T s h hh
      exact ⟨a, ha, Or.inl h'⟩
    · exact ⟨dec s (y :: h), hh.2.2, Or.inr ⟨hh.1, hh.2.1, rfl⟩⟩

open scoped Classical in
/-- Union bound over the returned action. -/
lemma probStop_le_sum (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (T : A → Prop) :
    probStop Pr ν P (fun s h => T (dec s h)) ≤
      ∑ a ∈ univ.filter T, probStop Pr ν P (fun s h => dec s h = a) := by
  refine iSup_le fun n => ?_
  have hsub : stopEv Pr (fun s h => T (dec s h)) n ⊆
      ⋃ a ∈ univ.filter T, stopEv Pr (fun s h => dec s h = a) n := by
    intro p hp
    obtain ⟨a, ha, h'⟩ := stoppedWith_exists Pr dec T p.1 _ hp
    exact Set.mem_biUnion (mem_filter.2 ⟨mem_univ a, ha⟩) h'
  calc law Pr ν P n (stopEv Pr (fun s h => T (dec s h)) n)
      ≤ law Pr ν P n (⋃ a ∈ univ.filter T, stopEv Pr (fun s h => dec s h = a) n) :=
        measure_mono hsub
    _ ≤ ∑ a ∈ univ.filter T, law Pr ν P n (stopEv Pr (fun s h => dec s h = a) n) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ univ.filter T, probStop Pr ν P (fun s h => dec s h = a) :=
        sum_le_sum fun a _ => le_probStop Pr ν P _ n

open scoped Classical in
/-- **`prop:df-lower-bound` (b), first term of `eq:df-pac-multi`**: for a uniformly
`(ε, δ)`-PAC procedure (`ε < 1`, `δ < 1/2`), whatever the number of `ε`-optimal actions and the
(randomised) selection among them,
`E_P[τ] ≥ kl(1-δ, δ) · T_DF^*(P; ⋃_{a ∈ A_ε(P)} S(a), ε)`. -/
theorem df_pac_union {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hε1 : ε < 1) (hδ : δ < 1 / 2) :
    ENNReal.ofReal (bkl (1 - δ) δ) *
      TDF P ((univ.filter fun a => EpsOpt S ε (fun x => mean (P x)) a).biUnion S) ε
        ≤ expTau Pr ν P :=
  df_core S Pr ν dec hdec hPAC hP hε1 (T := fun a => EpsOpt S ε (fun x => mean (P x)) a)
    (fun a ha => subset_biUnion_of_mem S (mem_filter.2 ⟨mem_univ a, ha⟩)) (by linarith)
    (hPAC P hP)

open scoped Classical in
/-- **`prop:df-lower-bound` (b), second term of `eq:df-pac-multi`** (pigeonhole over the
`ε`-optimal actions, then part (a)):
`E_P[τ] ≥ kl(max(δ, (1-δ)/|A_ε(P)|), δ) · min_{a ∈ A_ε(P)} T_DF^*(P; S(a), ε)`. -/
theorem df_pac_pigeonhole {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hε1 : ε < 1) (hδ : δ < 1 / 2) :
    ENNReal.ofReal (bkl (max δ ((1 - δ) /
        ((univ.filter fun a => EpsOpt S ε (fun x => mean (P x)) a).card : ℝ))) δ) *
      (⨅ (b : A) (_ : EpsOpt S ε (fun x => mean (P x)) b), TDF P (S b) ε) ≤ expTau Pr ν P := by
  have := fun x => (hP x).prob
  have h1 := hPAC P hP
  have hle1 : (probStop Pr ν P
      (fun s h => EpsOpt S ε (fun x => mean (P x)) (dec s h))).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (probStop_le_one Pr ν P
      fun s h => EpsOpt S ε (fun x => mean (P x)) (dec s h))
    simpa using this
  have hδ0 : 0 ≤ δ := by linarith
  obtain ⟨Ae, hAe⟩ : ∃ Ae : Finset A,
      Ae = univ.filter fun a => EpsOpt S ε (fun x => mean (P x)) a := ⟨_, rfl⟩
  rw [← hAe]
  by_cases hq : (1 - δ) / (Ae.card : ℝ) ≤ δ
  · rw [max_eq_left hq, bkl_self, ENNReal.ofReal_zero, zero_mul]
    exact zero_le
  · rw [not_le] at hq
    rw [max_eq_right hq.le]
    have hcard : (Ae.card : ℝ) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hq
      linarith
    have hne : Ae.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      exact hcard (by rw [h0]; simp)
    have hfin : ∀ a ∈ Ae, probStop Pr ν P (fun s h => dec s h = a) ≠ ⊤ :=
      fun a _ => probStop_ne_top _ _ _ _
    have h2 : (probStop Pr ν P (fun s h => EpsOpt S ε (fun x => mean (P x)) (dec s h))).toReal
        ≤ ∑ a ∈ Ae, (probStop Pr ν P (fun s h => dec s h = a)).toReal := by
      rw [← ENNReal.toReal_sum hfin]
      refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) ?_
      rw [hAe]
      exact probStop_le_sum Pr ν dec P _
    have h3 : ∑ _a ∈ Ae, (1 - δ) / (Ae.card : ℝ)
        ≤ ∑ a ∈ Ae, (probStop Pr ν P (fun s h => dec s h = a)).toReal := by
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
      linarith
    obtain ⟨a0, ha0, hpa0⟩ := exists_le_of_sum_le hne h3
    have ha0' : EpsOpt S ε (fun x => mean (P x)) a0 := by
      rw [hAe] at ha0; exact (mem_filter.1 ha0).2
    exact (mul_le_mul' le_rfl (iInf₂_le a0 ha0')).trans
      (df_fixed_action S Pr ν dec hdec hPAC hP hε1 a0 hq hpa0)

open scoped Classical in
/-- **`prop:df-lower-bound` (b), `eq:df-pac-multi`**: `E_P[τ] ≥ T̲_PAC(P; ε, δ)`, the maximum of
the union term and the pigeonhole term. -/
theorem df_pac_multi {ε δ : ℝ} (hdec : MeasDec dec) (hPAC : PAC S Pr ν dec ε δ)
    {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (hε1 : ε < 1) (hδ : δ < 1 / 2) :
    max (ENNReal.ofReal (bkl (1 - δ) δ) *
        TDF P ((univ.filter fun a => EpsOpt S ε (fun x => mean (P x)) a).biUnion S) ε)
      (ENNReal.ofReal (bkl (max δ ((1 - δ) /
          ((univ.filter fun a => EpsOpt S ε (fun x => mean (P x)) a).card : ℝ))) δ) *
        (⨅ (b : A) (_ : EpsOpt S ε (fun x => mean (P x)) b), TDF P (S b) ε))
      ≤ expTau Pr ν P :=
  max_le (df_pac_union S Pr ν dec hdec hPAC hP hε1 hδ)
    (df_pac_pigeonhole S Pr ν dec hdec hPAC hP hε1 hδ)

end Multi

/-! ## Part (b): the outsider-only bound (corrected) and the counterexample -/

section Outsider

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At a level `t₀ ∈ [ε, 1]` above all retained means plus `ε`, the retained sum is empty and
`min_{z ∉ S} inf_t (objective) · ∑_{z ∉ S} KL_inf⁺(P_z, t₀)^{-1} ≤ 1` for every `w ∈ Δ`. -/
lemma value_mul_sum_inv_le {P : ι → Measure ℝ} {S : Finset ι} {ε t0 : ℝ}
    (ht0 : t0 ∈ Set.Icc ε 1) (hS : ∀ y ∈ S, mean (P y) ≤ t0 - ε) {w : ι → ℝ≥0∞}
    (hw : ∑ i, w i = 1) :
    (⨅ (z : ι) (_ : z ∉ S) (t : ℝ) (_ : t ∈ Set.Icc ε 1),
      objG (fun z t => KinfUp (P z) t) (fun y t => KinfDown (P y) t) (fun y => mean (P y))
        S ε w z t) * ∑ z ∈ Sᶜ, (KinfUp (P z) t0)⁻¹ ≤ 1 := by
  have hfil : S.filter (fun y => t0 - ε < mean (P y)) = ∅ :=
    filter_eq_empty_iff.2 fun y hy => not_lt.2 (hS y hy)
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0∞, v = ⨅ (z : ι) (_ : z ∉ S) (t : ℝ) (_ : t ∈ Set.Icc ε 1),
      objG (fun z t => KinfUp (P z) t) (fun y t => KinfDown (P y) t) (fun y => mean (P y))
        S ε w z t := ⟨_, rfl⟩
  rw [← hv]
  have h1 : ∀ z ∈ Sᶜ, v * (KinfUp (P z) t0)⁻¹ ≤ w z := fun z hz => by
    have hz' : z ∉ S := by simpa using hz
    have hvz : v ≤ w z * KinfUp (P z) t0 := by
      rw [hv]
      refine (iInf₂_le_of_le z hz' (iInf₂_le t0 ht0)).trans ?_
      simp only [objG, hfil, sum_empty, add_zero]
      exact le_rfl
    calc v * (KinfUp (P z) t0)⁻¹ ≤ w z * KinfUp (P z) t0 * (KinfUp (P z) t0)⁻¹ :=
          mul_le_mul' hvz le_rfl
      _ = w z * (KinfUp (P z) t0 * (KinfUp (P z) t0)⁻¹) := mul_assoc _ _ _
      _ ≤ w z * 1 := mul_le_mul' le_rfl (ENNReal.mul_inv_le_one _)
      _ = w z := mul_one _
  calc v * ∑ z ∈ Sᶜ, (KinfUp (P z) t0)⁻¹ = ∑ z ∈ Sᶜ, v * (KinfUp (P z) t0)⁻¹ := mul_sum _ _ _
    _ ≤ ∑ z ∈ Sᶜ, w z := sum_le_sum h1
    _ ≤ ∑ z, w z := sum_le_sum_of_subset (subset_univ _)
    _ = 1 := hw

/-- **`prop:df-lower-bound` (b), outsider-only bound, general level**: for every `t₀ ∈ [ε, 1]`
with `μ_y ≤ t₀ - ε` for all retained `y ∈ S`,
`T_DF^*(P; S, ε) ≥ ∑_{z ∉ S} KL_inf⁺(P_z, t₀)^{-1}` (in `[0, ∞]`, `0^{-1} = ∞`, `∞^{-1} = 0`;
no finiteness or positivity assumption). -/
theorem df_outsider_at {P : ι → Measure ℝ} {S : Finset ι} {ε t0 : ℝ}
    (ht0 : t0 ∈ Set.Icc ε 1) (hS : ∀ y ∈ S, mean (P y) ≤ t0 - ε) :
    ∑ z ∈ Sᶜ, (KinfUp (P z) t0)⁻¹ ≤ TDF P S ε := by
  have h : DFinv P S ε ≤ (∑ z ∈ Sᶜ, (KinfUp (P z) t0)⁻¹)⁻¹ := by
    unfold DFinv DFinvG
    exact iSup₂_le fun w hw => ENNReal.le_inv_iff_mul_le.2 (value_mul_sum_inv_le ht0 hS hw)
  rw [TDF_eq, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact ENNReal.le_inv_iff_mul_le.1 h

/-- **`prop:df-lower-bound` (b), outsider-only bound — CORRECTED statement.**  With the
manuscript's `t₀ = min(1, max_{y ∈ S} μ_y + ε)` and under the additional hypothesis
`max_{y ∈ S} μ_y + ε ≤ 1` (missing in the manuscript; without it the claim is false,
`df_outsider_false`),
`T_DF^*(P; S, ε) ≥ T_out^*(P; S, ε) = ∑_{z ∉ S} KL_inf⁺(P_z, t₀)^{-1}`. -/
theorem df_outsider {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) {S : Finset ι}
    (hS : S.Nonempty) {ε : ℝ} (hle : S.sup' hS (fun y => mean (P y)) + ε ≤ 1) :
    ∑ z ∈ Sᶜ, (KinfUp (P z) (min 1 (S.sup' hS (fun y => mean (P y)) + ε)))⁻¹ ≤ TDF P S ε := by
  rw [min_eq_right hle]
  obtain ⟨y0, hy0⟩ := hS
  have h0 : 0 ≤ S.sup' ⟨y0, hy0⟩ (fun y => mean (P y)) :=
    (hP y0).mean_mem.1.trans (le_sup' (fun y => mean (P y)) hy0)
  refine df_outsider_at ⟨by linarith, hle⟩ fun y hy => ?_
  have := le_sup' (fun y => mean (P y)) hy
  linarith

/-- The real-valued algebraic bound `NewDF.df_outsider_bound` instantiated at the `KL_inf`
quantities: its abstract `kp z t`, `km y t` are `(KL_inf⁺(P_z, t)).toReal`,
`(KL_inf⁻(P_y, t)).toReal`, its `μ` the means.  (`df_outsider` is the complete statement in
`[0, ∞]`; this instance needs `0 < KL_inf⁺(P_z, t₀) < ∞` for the outsiders.) -/
theorem df_outsider_real {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) {S : Finset ι}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {ε : ℝ} {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i ≤ 1) (hle : S.sup' hS (fun y => mean (P y)) + ε ≤ 1)
    (hpos : ∀ z ∈ Sᶜ, 0 < (KinfUp (P z) (S.sup' hS (fun y => mean (P y)) + ε)).toReal) :
    Sᶜ.inf' hSc (fun z => sInf ((fun t => w z * (KinfUp (P z) t).toReal
        + ∑ y ∈ S.filter (fun y => t - ε < mean (P y)), w y * (KinfDown (P y) (t - ε)).toReal)
          '' Set.Icc ε 1))
      * ∑ z ∈ Sᶜ, ((KinfUp (P z) (S.sup' hS (fun y => mean (P y)) + ε)).toReal)⁻¹ ≤ 1 := by
  obtain ⟨y0, hy0⟩ := hS
  have h0 : 0 ≤ S.sup' ⟨y0, hy0⟩ (fun y => mean (P y)) :=
    (hP y0).mean_mem.1.trans (le_sup' (fun y => mean (P y)) hy0)
  exact NewDF.df_outsider_bound ⟨y0, hy0⟩ hSc (μ := fun y => mean (P y))
    (fun z t => (KinfUp (P z) t).toReal) (fun y t => (KinfDown (P y) t).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg) hw0 hw1 h0 hle hpos

/-- The instance of the counterexample: outsider `true` with law `δ_1`, retained terminal
`false` with law `Bernoulli(1 - ε/2)`. -/
def cexP (ε : ℝ) : Bool → Measure ℝ := fun b => if b then Measure.dirac 1 else bern01 (1 - ε / 2)

lemma cexP_law {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : ∀ b, IsLaw01 (cexP ε b) := by
  intro b
  cases b
  · exact isLaw01_bern01 (by linarith) (by linarith)
  · exact isLaw01_dirac ⟨zero_le_one, le_rfl⟩

/-- **Manuscript error E1, formal counterexample.**  For `0 < ε < 1`, the instance
`P_z = δ_1` (single outsider), `P_y = Bernoulli(1 - ε/2)` (single retained terminal) has
`max_{y ∈ S} μ_y + ε > 1`, `t₀ = min(1, max_S μ + ε) = 1`, `T_out^* = KL_inf⁺(δ_1, 1)^{-1} = ∞`
and `T_DF^* ≤ 1/kl(1-ε/2, 1-ε) < ∞`: the outsider-only bound `T_DF^* ≥ T_out^*` of
`prop:df-lower-bound` (b) FAILS as printed. -/
theorem df_outsider_false {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ b, IsLaw01 (cexP ε b)) ∧
    1 < ({false} : Finset Bool).sup' (singleton_nonempty false) (fun y => mean (cexP ε y)) + ε ∧
    ∑ z ∈ ({false} : Finset Bool)ᶜ, (KinfUp (cexP ε z) (min 1 (({false} : Finset Bool).sup'
      (singleton_nonempty false) (fun y => mean (cexP ε y)) + ε)))⁻¹ = ⊤ ∧
    TDF (cexP ε) {false} ε < ⊤ ∧
    ¬ (∑ z ∈ ({false} : Finset Bool)ᶜ, (KinfUp (cexP ε z) (min 1 (({false} : Finset Bool).sup'
      (singleton_nonempty false) (fun y => mean (cexP ε y)) + ε)))⁻¹ ≤ TDF (cexP ε) {false} ε) := by
  have hp0 : (0 : ℝ) ≤ 1 - ε / 2 := by linarith
  have hp1 : (1 : ℝ) - ε / 2 ≤ 1 := by linarith
  have hmf : mean (cexP ε false) = 1 - ε / 2 := by
    show mean (bern01 (1 - ε / 2)) = _
    exact mean_bern01 hp0 hp1
  have hsup : ({false} : Finset Bool).sup' (singleton_nonempty false)
      (fun y => mean (cexP ε y)) = 1 - ε / 2 := by
    rw [sup'_singleton]; exact hmf
  have hd1 : IsLaw01 (Measure.dirac (1 : ℝ)) := isLaw01_dirac ⟨zero_le_one, le_rfl⟩
  have hm1 : mean (Measure.dirac (1 : ℝ)) = 1 := by simp [mean]
  have hcompl : ({false} : Finset Bool)ᶜ = {true} := by decide
  have htop : ∑ z ∈ ({false} : Finset Bool)ᶜ, (KinfUp (cexP ε z)
      (min 1 (({false} : Finset Bool).sup' (singleton_nonempty false)
        (fun y => mean (cexP ε y)) + ε)))⁻¹ = ⊤ := by
    rw [hsup, min_eq_left (by linarith), hcompl, sum_singleton]
    have : KinfUp (cexP ε true) 1 = 0 := by
      show KinfUp (Measure.dirac 1) 1 = 0
      exact KinfUp_eq_zero hd1 (by rw [hm1])
    rw [this, ENNReal.inv_zero]
  have hbpos : 0 < bkl (1 - ε / 2) (1 - ε) := by
    have := pinsker (p := 1 - ε / 2) (q := 1 - ε) (by linarith) (by linarith) (by linarith)
      (by linarith)
    have h2 : 0 < 2 * ((1 - ε / 2) - (1 - ε)) ^ 2 := by
      have : (1 - ε / 2) - (1 - ε) = ε / 2 := by ring
      rw [this]; positivity
    linarith
  have hDF : ENNReal.ofReal (bkl (1 - ε / 2) (1 - ε)) ≤ DFinv (cexP ε) {false} ε := by
    unfold DFinv DFinvG
    refine le_iSup₂_of_le (fun b : Bool => if b then 0 else 1) (by simp)
      (le_iInf₂ fun z hz => le_iInf₂ fun t ht => ?_)
    simp only [objG]
    have hmem : false ∈ ({false} : Finset Bool).filter (fun y => t - ε < mean (cexP ε y)) := by
      rw [mem_filter]
      refine ⟨mem_singleton_self _, ?_⟩
      rw [hmf]; linarith [ht.2]
    refine le_trans ?_ (le_add_self)
    refine le_trans ?_ (single_le_sum (f := fun y => (if y then (0 : ℝ≥0∞) else 1) *
      KinfDown (cexP ε y) (t - ε)) (fun _ _ => zero_le) hmem)
    have hK : KinfDown (cexP ε false) (t - ε) = bklE (1 - ε / 2) (t - ε) := by
      show KinfDown (bern01 (1 - ε / 2)) (t - ε) = _
      exact KinfDown_bern01 (by linarith [ht.1]) (by linarith [ht.2]) hp1
    simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [hK, ← bklE_eq_ofReal (p := 1 - ε / 2) (q := 1 - ε) (by linarith) (by linarith)]
    exact bklE_anti_left (by linarith [ht.1]) (by linarith [ht.2]) (by linarith) hp1
  have hlt : TDF (cexP ε) {false} ε < ⊤ := by
    rw [TDF_eq, lt_top_iff_ne_top, Ne, ENNReal.inv_eq_top]
    intro h0
    rw [h0] at hDF
    exact absurd (ENNReal.ofReal_pos.2 hbpos) (not_lt.2 hDF)
  refine ⟨cexP_law hε0 hε1, by rw [hsup]; linarith, htop, hlt, ?_⟩
  rw [htop]
  exact not_le.2 hlt

end Outsider

/-! ## Part (b): the Bernoulli ordering (corrected) -/

section Bernoulli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Manuscript error E2, formal counterexample**: the intermediate claim
`KL_inf⁺(P, ν) ≥ kl(μ, ν)` of the proof of `prop:df-lower-bound` is false for `ν < μ`:
for `P = Bernoulli(3/4)`, `ν = 1/2` the left side is `0` and the right side is positive.  (The
true one-sided statements are `GenKL.bklE_le_KinfUp` for `ν ≥ μ`, `GenKL.bklE_le_KinfDown` for
`ν ≤ μ`.) -/
theorem kinf_two_sided_false :
    IsLaw01 (bern01 (3 / 4)) ∧ KinfUp (bern01 (3 / 4)) (1 / 2) = 0 ∧
      ¬ (bklE (mean (bern01 (3 / 4))) (1 / 2) ≤ KinfUp (bern01 (3 / 4)) (1 / 2)) := by
  have hl : IsLaw01 (bern01 (3 / 4)) := isLaw01_bern01 (by norm_num) (by norm_num)
  have hm : mean (bern01 (3 / 4)) = 3 / 4 := mean_bern01 (by norm_num) (by norm_num)
  have h0 : KinfUp (bern01 (3 / 4)) (1 / 2) = 0 := KinfUp_eq_zero hl (by rw [hm]; norm_num)
  refine ⟨hl, h0, ?_⟩
  rw [h0, hm, bklE_eq_ofReal (by norm_num) (by norm_num), not_le, ENNReal.ofReal_pos]
  have := pinsker (p := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this
  linarith

/-- **`prop:df-lower-bound` (b), Bernoulli ordering `T_DF,Bern^* ≥ T_DF,NP^*`** — true as printed
(with the two-sided `kl(μ_x, ν)` in place of `KL_inf^±(P_x, ν)`), but NOT by the printed argument
(`kinf_two_sided_false`).  Corrected proof: for `t ≥ μ_z` the one-sided bounds
`KL_inf⁺(P_z, t) ≥ kl(μ_z, t)`, `KL_inf⁻(P_y, t-ε) ≥ kl(μ_y, t-ε)` (`μ_y > t-ε`) apply; for
`t < μ_z` the nonparametric objective at `t` is at least the Bernoulli objective at `t' = μ_z`
(`kl(μ_z, μ_z) = 0`, `KL_inf⁻(P_y, ·)` nonincreasing, the retained index set shrinks), so the
inner infimum over `t` is not affected. -/
theorem df_bern_ordering {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (S : Finset ι) (ε : ℝ) :
    TDF P S ε ≤ TDFBern (fun x => mean (P x)) S ε := by
  unfold TDF TDFBern TDFG
  refine ENNReal.inv_le_inv.2 (DFinvG_mono fun w z hz t ht => ?_)
  by_cases hzt : mean (P z) ≤ t
  · refine ⟨t, ht, ?_⟩
    simp only [objG]
    exact add_le_add (mul_le_mul' le_rfl (bklE_le_KinfUp (hP z) hzt))
      (sum_le_sum fun y hy => mul_le_mul' le_rfl
        (bklE_le_KinfDown (hP y) (mem_filter.1 hy).2.le))
  · rw [not_le] at hzt
    refine ⟨mean (P z), ⟨ht.1.trans hzt.le, (hP z).mean_mem.2⟩, ?_⟩
    simp only [objG]
    have hself : bklE (mean (P z)) (mean (P z)) = 0 := by
      rw [bklE_of_cond id id, bkl_self, ENNReal.ofReal_zero]
    rw [hself, mul_zero, zero_add]
    have hsub : S.filter (fun y => mean (P z) - ε < mean (P y)) ⊆
        S.filter (fun y => t - ε < mean (P y)) := fun y hy =>
      mem_filter.2 ⟨(mem_filter.1 hy).1, by linarith [(mem_filter.1 hy).2]⟩
    calc ∑ y ∈ S.filter (fun y => mean (P z) - ε < mean (P y)),
          w y * bklE (mean (P y)) (mean (P z) - ε)
        ≤ ∑ y ∈ S.filter (fun y => mean (P z) - ε < mean (P y)),
          w y * KinfDown (P y) (t - ε) := by
          refine sum_le_sum fun y hy => mul_le_mul' le_rfl ?_
          exact (bklE_le_KinfDown (hP y) (mem_filter.1 hy).2.le).trans
            (KinfDown_anti (P y) (by linarith))
      _ ≤ ∑ y ∈ S.filter (fun y => t - ε < mean (P y)), w y * KinfDown (P y) (t - ε) :=
          sum_le_sum_of_subset hsub
      _ ≤ w z * KinfUp (P z) t
          + ∑ y ∈ S.filter (fun y => t - ε < mean (P y)), w y * KinfDown (P y) (t - ε) :=
          le_add_self

/-- The one-sided Bernoulli characteristic time dominates the two-sided one. -/
theorem TDFBern_le_TDFBern1 (μ : ι → ℝ) (S : Finset ι) (ε : ℝ) :
    TDFBern μ S ε ≤ TDFBern1 μ S ε := by
  unfold TDFBern TDFBern1 TDFG
  refine ENNReal.inv_le_inv.2 (DFinvG_mono fun w z hz t ht => ⟨t, ht, ?_⟩)
  simp only [objG]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- **Bernoulli ordering with the one-sided replacement** `kl(μ_z, t) · 1[t > μ_z]`:
`T_DF,NP^*(P) ≤ T_DF,Bern1^*(μ(P))`. -/
theorem df_bern1_ordering {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (S : Finset ι) (ε : ℝ) :
    TDF P S ε ≤ TDFBern1 (fun x => mean (P x)) S ε :=
  (df_bern_ordering hP S ε).trans (TDFBern_le_TDFBern1 _ S ε)

/-- For a Bernoulli instance the nonparametric characteristic time IS the one-sided Bernoulli
one: `KL_inf⁺(Bernoulli(p), t) = kl(p, t) · 1[t > p]`, `KL_inf⁻(Bernoulli(p), x) = kl(p, x)` for
`x ≤ p`. -/
theorem TDF_bern01 {μ : ι → ℝ} (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1) (S : Finset ι) (ε : ℝ) :
    TDF (fun x => bern01 (μ x)) S ε = TDFBern1 μ S ε := by
  have hm : (fun y => mean (bern01 (μ y))) = μ :=
    funext fun y => mean_bern01 (hμ y).1 (hμ y).2
  have hobj : ∀ w z, ∀ t ∈ Set.Icc ε 1,
      objG (fun z t => KinfUp (bern01 (μ z)) t) (fun y t => KinfDown (bern01 (μ y)) t) μ S ε w z t
        = objG (fun z t => if μ z < t then bklE (μ z) t else 0) (fun y t => bklE (μ y) t)
          μ S ε w z t := by
    intro w z t ht
    simp only [objG]
    congr 1
    · congr 1
      split_ifs with h
      · exact KinfUp_bern01 (hμ z).1 h.le ht.2
      · exact KinfUp_eq_zero (isLaw01_bern01 (hμ z).1 (hμ z).2)
          (by rw [mean_bern01 (hμ z).1 (hμ z).2]; exact not_lt.1 h)
    · refine sum_congr rfl fun y hy => ?_
      rw [KinfDown_bern01 (by linarith [ht.1]) (mem_filter.1 hy).2.le (hμ y).2]
  show TDFG (fun z t => KinfUp (bern01 (μ z)) t) (fun y t => KinfDown (bern01 (μ y)) t)
    (fun y => mean (bern01 (μ y))) S ε = _
  rw [hm]
  unfold TDFBern1 TDFG
  congr 1
  exact le_antisymm (DFinvG_mono fun w z _ t ht => ⟨t, ht, (hobj w z t ht).le⟩)
    (DFinvG_mono fun w z _ t ht => ⟨t, ht, (hobj w z t ht).ge⟩)

/-- **Bernoulli instances are the hardest** (the content of "`T_DF,Bern^* ≥ T_DF,NP^*`"): the
characteristic time of an instance of laws on `[0,1]` is at most that of the Bernoulli instance
with the same means. -/
theorem df_bernoulli_hardest {P : ι → Measure ℝ} (hP : ∀ x, IsLaw01 (P x)) (S : Finset ι)
    (ε : ℝ) : TDF P S ε ≤ TDF (fun x => bern01 (mean (P x))) S ε := by
  rw [TDF_bern01 (μ := fun x => mean (P x)) (fun x => (hP x).mean_mem)]
  exact df_bern1_ordering hP S ε

end Bernoulli

/-! ## Non-vacuity -/

section NonVacuous

/-- The procedure that stops immediately. -/
def stopNow : Proc Bool ℝ Unit where
  next := fun _ _ => true
  stop := fun _ _ => true
  cens := fun _ _ => false
  free := fun _ => Kernel.const _ (Measure.dirac 0)
  free_markov := fun _ => inferInstance
  meas_next := fun _ _ => MeasurableSet.const _
  meas_stop := fun _ => MeasurableSet.const _
  meas_cens := fun _ => MeasurableSet.const _

/-- **Non-vacuity**: the hypotheses of the lower bounds are jointly satisfiable.  With two
terminals and a single root action whose support is everything, the procedure that stops at once
is uniformly `(ε, δ)`-PAC over `𝒫([0,1])^2` for all `ε, δ ≥ 0`, its decision rule is measurable,
and it returns the action with probability `1` on every instance.  (A degenerate instance:
`T_DF^* = 0` there.) -/
theorem pac_nonvacuous {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    MeasDec (fun (_ : Unit) (_ : List ℝ) => ()) ∧
    PAC (fun _ : Unit => (univ : Finset Bool)) stopNow (Measure.dirac ())
      (fun _ _ => ()) ε δ ∧
    ∀ P : Bool → Measure ℝ, (∀ x, IsLaw01 (P x)) →
      1 ≤ (probStop stopNow (Measure.dirac ()) P (fun _ h => (() : Unit) = ())).toReal := by
  have key : ∀ (P : Bool → Measure ℝ), (∀ x, IsLaw01 (P x)) → ∀ D : Unit → List ℝ → Prop,
      (∀ s h, D s h) → probStop stopNow (Measure.dirac ()) P D = 1 := by
    intro P hP D hD
    have := fun x => (hP x).prob
    refine le_antisymm (probStop_le_one _ _ _ _) ?_
    have h0 : stopEv stopNow D 0 = Set.univ := by
      ext p
      simp only [stopEv, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [List.ofFn_zero]
      exact ⟨rfl, hD _ _⟩
    have := le_probStop stopNow (Measure.dirac ()) P D 0
    rwa [h0, measure_univ] at this
  refine ⟨fun _ _ => MeasurableSet.const _, fun Q hQ => ?_, fun P hP => ?_⟩
  · have h := key Q hQ (fun _ _ => EpsOpt (fun _ : Unit => (univ : Finset Bool)) ε
      (fun x => mean (Q x)) ()) (fun s h z => ⟨z, mem_univ z, le_add_of_nonneg_right hε⟩)
    show 1 - δ ≤ (probStop stopNow (Measure.dirac ()) Q (fun _ _ => EpsOpt
      (fun _ : Unit => (univ : Finset Bool)) ε (fun x => mean (Q x)) ())).toReal
    rw [h, ENNReal.toReal_one]
    linarith
  · rw [key P hP _ (fun _ _ => rfl)]
    simp

end NonVacuous

end

end JointRootCert.FinalDFLB
