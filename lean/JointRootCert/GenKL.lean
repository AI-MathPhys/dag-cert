/-
Shared machinery: change of measure / KL chain rule for adaptively sampled transcripts with
ARBITRARY observation laws, and `KL_inf` for laws on `[0,1]`.

Built for the two manuscript results that need it (audit round 3, section 2):
`prop:df-lower-bound` (stopped change of measure for general laws on `[0,1]`, `KL_inf`) and
`thm:joint-lower-bound`(a) for general observation laws (KL chain rule for adaptive censored
transcripts).  Nothing here is a manuscript result by itself; the file generalises
`lem:active-com` ("stopped change of measure", proved for Bernoulli tapes in `Randomised.lean`,
`rstopped_transport`, and for Gaussian observations in `RandomisedGauss.lean`,
`rgauss_transport`) to arbitrary probability laws, with Mathlib's `InformationTheory.klDiv`
(values in `[0, ∞]`, `⊤` allowed, `0 * ⊤ = 0`).  Everything is in `namespace JointRootCert.GenKL`.

## Model (sections C, D)

Sequential (kernel) model, the one of `GaussStopped.law` / `RandG`: arms `ι` (a `Fintype`),
observation space `E` (any measurable space), seed space `Sd` (any measurable space), seed law
`ν`, environment `P : ι → Measure E` (probability measures).  Histories are `List E`, most
recent first; the horizon-`n` transcript is a point of `Sd × (Fin n → E)` (coordinate `0` most
recent, read as a list with `List.ofFn`).  There is no single probability space for the
unbounded run: quantities of the unbounded run are suprema / limits over the horizon, as in
`StoppedProcess.lean` and `GaussianStopped.lean`.  (A tape model on `Measure.infinitePi` is not
constructed.)

* `Proc ι E Sd` — structure: `next s h : ι` (arm pulled), `stop s h : Bool`, `cens s h : Bool`
  (the response to this pull is censored: environment-free), `free n : Kernel (Sd × (Fin n → E)) E`
  (Markov; law of censored responses and of the padding after halting; a `Kernel.deterministic`
  / Dirac for a deterministic reply), with joint measurability in (seed, history of length `k`).
* `halted Pr s h : Bool` — stopped at `h` or earlier.  `hset Pr n` — halted pairs of length `n`.
* `act Pr n p : Option ι` — `some i`: not halted, uncensored pull of `i`; `none`: environment-free.
* `obsSet Pr n i` / `pullSet Pr n i` — round-`n` events "uncensored pull of `i` before halting" /
  "pull of `i` before halting"; `obsSet_subset_pullSet`, `obsSet_eq_pullSet` (no censoring).
* `kern Pr P n` — one-step Markov kernel; `law Pr ν P n : Measure (Sd × (Fin n → E))` — joint
  law of seed and horizon-`n` transcript (probability measure, `law_prob`); `law_zero`,
  `law_succ`, `law_map_jtail` (consistency of horizons), `lintegral_law_succ` (Tonelli).
* `expObs Pr ν P n i`, `expPull Pr ν P n i : ℝ≥0∞` — `E_P[N_i^obs(τ ∧ n)]`, `E_P[N_i(τ ∧ n)]`
  (sum over rounds `m < n` of `law m (obsSet m i)`, resp. `pullSet`); `expObsInf`, `expPullInf`
  — their suprema over `n`, i.e. `E_P[N_i^obs(τ)]`, `E_P[N_i(τ)] ∈ [0, ∞]`.
  `expObs_le_expPull`, `expObsInf_le_expPullInf`, `expObs_mono`, `expPull_mono`,
  `expObs_le_expObsInf`, `expPull_le_expPullInf`, `expPull_le` (`≤ n`), `expObs_ne_top`,
  `expPull_ne_top`, `expObs_eq_expPull`, `expObsInf_eq_expPullInf` (no censoring).
* `cntObs Pr i s h`, `cntPull Pr i s h : ℕ` — the counts along a history;
  `lintegral_cntObs`, `lintegral_cntPull`: `∫⁻ count d(law n) = expObs n i` (resp. `expPull`).
* `stoppedWith Pr D s h`, `stopEv Pr D n` — "stopped within the history / within `n` rounds, and
  `D s h'` holds at the stopping history `h'`" (`D s h := dec s h = a` for a decision rule);
  `MeasPred D` (measurability), `MeasPred.true`, `measPred_dec`, `measurableSet_stopEv`,
  `stopEv_true` (`= hset`), `stoppedWith_and`, `stoppedWith_mono`, `stoppedWith_false`.
* `probStop Pr ν P D : ℝ≥0∞` — `P(τ < ∞, D at τ)`, nondecreasing limit over horizons;
  `law_stopEv_mono`, `tendsto_probStop`, `tendsto_probStop_real`, `le_probStop`,
  `probStop_le_one`, `probStop_ne_top`, `probStop_mono`, `probStop_add_le_one` (exclusive `D`).

## Chain rule and transport inequalities (sections A–D, H)

* `bklE p q : ℝ≥0∞` — extended binary relative entropy: `ofReal (bkl p q)` if
  `(0 < p → 0 < q) ∧ (p < 1 → q < 1)`, else `⊤`.  `bklE_of_cond`, `bklE_eq_ofReal` (`0 < q < 1`),
  `ofReal_bkl_le_bklE`, `bkl_le_of_bklE_le`, `bkl_le_toReal` (back to the real `bkl`),
  `bklE_compl`, `bklE_mono_right`, `bklE_anti_left`, `bklE_mono_left`, `bklE_le_of_tendsto`
  (lower semicontinuity along sequences).
* `bklE_le_klDiv` — `kl(μ(A), ν(A)) ≤ KL(μ ‖ ν)` for probability measures, no hypotheses.
* `stepKernel a ha φ P`, `klDiv_step_of_ac`, `klDiv_step_le` — one adaptive step:
  `KL(μ ⊗ κ_P ‖ μ ⊗ κ_Q) ≤ ∑ᵢ μ{a = some i} · KL(Pᵢ ‖ Qᵢ)` (equality if all `Pᵢ ≪ Qᵢ`).
* `klDiv_law_succ_le`, `klDiv_law_le` — **chain rule**:
  `KL(law_P n ‖ law_Q n) ≤ ∑ᵢ E_P[N_i^obs(τ ∧ n)] · KL(Pᵢ ‖ Qᵢ)`.
* `transport_finite` — for measurable `A ⊆ Sd × (Fin n → E)`:
  `bklE (P_n(A)) (Q_n(A)) ≤ ∑ᵢ expObs n i * klDiv (P i) (Q i)`; `transport_finite_pull` (with
  `expPull`); `transport_finite_real` (real `bkl`, `toReal`s, when all `klDiv (P i) (Q i) ≠ ⊤`).
* `transport_tendsto` — if `P_n(A_n) → p`, `Q_n(A_n) → q` then
  `bklE p q ≤ ∑ᵢ expObsInf i * klDiv (P i) (Q i)`; `transport_tendsto_pull`.
* `transport_stopped` — `bklE (probStop P D).toReal (probStop Q D).toReal ≤
  ∑ᵢ expObsInf P i * klDiv (P i) (Q i)` (unbounded stopping time, nothing assumed finite);
  `transport_stopped_pull`.
* Censoring: all bounds count only *uncensored* pulls before halting (`expObs`); censored pulls
  and post-halting padding use `Pr.free` in both environments and contribute `0`.
* `ofReal_bkl_delta_le` — `p ≥ 1 - δ`, `q ≤ δ < 1/2` ⟹ `ofReal (bkl (1-δ) δ) ≤ bklE p q`;
  `transport_stopped_delta` — the `δ`-correct form; `sum_klDiv_eq_single` — `Q` differs from `P`
  on one arm.

## Two-point laws, mean bound, `KL_inf` on `[0,1]` (sections E, F)

* `bernB p : Measure Bool`; `klDiv_bernB` — `klDiv (bernB p) (bernB q) = bklE p q` on `[0,1]²`.
* `bklE_integral_le_klDiv` — `f` measurable `[0,1]`-valued ⟹
  `bklE (∫ f dP) (∫ f dQ) ≤ klDiv P Q` (randomised rounding).
* `klDiv_mix_le` — `klDiv P ((1-ε) • Q + ε • R) ≤ klDiv P Q + ofReal (log (1/(1-ε)))`.
* `IsLaw01 P` (probability measure on `ℝ` with `P (Icc 0 1)ᶜ = 0`), `mean P = ∫ x dP`,
  `IsLaw01.mean_mem`, `isLaw01_dirac`, `isLaw01_mix`, `mean_mix`.
* `bklE_mean_le_klDiv` — `bklE (mean P) (mean Q) ≤ klDiv P Q` for laws on `[0,1]`.
* `KinfUp P x = ⨅ Q law on [0,1], x ≤ mean Q, klDiv P Q`; `KinfUpS` (`x < mean Q`);
  `KinfDown` (`mean Q ≤ x`); `KinfDownS` (`mean Q < x`).  `KinfUp_le`, `le_KinfUp` (and the three
  analogues).
* `KinfUp_eq_zero` (`x ≤ mean P`), `KinfUpS_eq_zero` (`x < mean P`), `KinfDown_eq_zero`
  (`mean P ≤ x`), `KinfDownS_eq_zero`.
* `bklE_le_KinfUp`, `bklE_le_KinfUpS` — `bklE (mean P) x ≤ KinfUp P x` for `mean P ≤ x`
  (ONE-SIDED, as the audit records); `bklE_le_KinfDown`, `bklE_le_KinfDownS` for `x ≤ mean P`.
* `KinfUp_mono`, `KinfUpS_mono`, `KinfDown_anti`, `KinfDownS_anti`; `KinfUp_le_KinfUpS`,
  `KinfUpS_le_KinfUp_of_lt`, `KinfDown_le_KinfDownS`, `KinfDownS_le_KinfDown_of_lt`.
* `bern01 p : Measure ℝ`, `isLaw01_bern01`, `mean_bern01`, `klDiv_bern01`;
  `KinfUp_bern01` — `KinfUp (bern01 p) x = bklE p x` for `0 ≤ p ≤ x ≤ 1`; `KinfDown_bern01`.
* Limit `η ↓ 0`: `KinfUpS_eq_KinfUp` (`x < 1`: strict and non-strict alternatives give the same
  infimum), `KinfUp_eq_iInf_add` (`KinfUp P x = ⨅ η > 0, KinfUp P (x + η)`, right-continuity);
  `KinfDownS_eq_KinfDown` (`0 < x`), `KinfDown_eq_iInf_sub`.
  NOT proved: lower semicontinuity of `KinfUp P ·` from the left (needs weak compactness), the
  Honda–Takemura dual formula.

## Correspondence with the repository's samplers (section G)

* `gaussArm μ v`, `ofRGSampler R : Proc X ℝ Sd`, `ofGSampler S` — `RandG.RGSampler` /
  `GaussStopped.GSampler` as procedures; `halted_ofRGSampler`, `cntPull_ofRGSampler`,
  `kern_ofRGSampler` (`= GaussStopped.stepM`), `lintegral_law_ofRGSampler` (the law disintegrates
  over the seed into `GaussStopped.law (R.run s)`), `law_ofRGSampler_apply`,
  `rlaw_eq_law` (`RandG.rlaw ν R μ v n A = (law (ofRGSampler R) ν (gaussArm μ v) n).real A`),
  `expPull_ofRGSampler`.
* `bernArm μ`, `ofRSampler R : Proc Z Bool Sd` — `Rand.RSampler` as a procedure;
  `kern_ofRSampler` (one-step transition probabilities are the factors `Stopped.bern` of
  `Stopped.lik`).  The identity between `Stopped.prob` (a sum over the stopped-history tree) and
  the law of the stopped prefix under `law (ofRSampler R)` is NOT proved here.
-/
import JointRootCert.RandomisedGauss
import JointRootCert.Randomised

namespace JointRootCert.GenKL

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ## A. Extended binary relative entropy -/

open scoped Classical in
/-- **Extended binary relative entropy** `kl(p, q) ∈ [0, ∞]` for `p, q ∈ [0,1]`: the repository's
real-valued `bkl p q` when `q` charges every outcome that `p` charges, and `⊤` otherwise. -/
def bklE (p q : ℝ) : ℝ≥0∞ :=
  if (0 < p → 0 < q) ∧ (p < 1 → q < 1) then ENNReal.ofReal (bkl p q) else ⊤

lemma bklE_of_cond {p q : ℝ} (h0 : 0 < p → 0 < q) (h1 : p < 1 → q < 1) :
    bklE p q = ENNReal.ofReal (bkl p q) := by
  unfold bklE; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, h1⟩)]

/-- For an interior second argument `bklE` is the real binary divergence `bkl`. -/
lemma bklE_eq_ofReal {p q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    bklE p q = ENNReal.ofReal (bkl p q) := bklE_of_cond (fun _ => h0) (fun _ => h1)

lemma ofReal_bkl_le_bklE (p q : ℝ) : ENNReal.ofReal (bkl p q) ≤ bklE p q := by
  unfold bklE; split_ifs
  · exact le_rfl
  · exact le_top

lemma cond_of_bklE_ne_top {p q : ℝ} (h : bklE p q ≠ ⊤) : (0 < p → 0 < q) ∧ (p < 1 → q < 1) := by
  by_contra hc
  exact h (by unfold bklE; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)])

/-- A finite bound on `bklE` is a bound on the real divergence `bkl`. -/
lemma bkl_le_of_bklE_le {p q K : ℝ} (hK : 0 ≤ K) (h : bklE p q ≤ ENNReal.ofReal K) :
    bkl p q ≤ K :=
  (ENNReal.ofReal_le_ofReal_iff hK).1 ((ofReal_bkl_le_bklE p q).trans h)

/-- The real divergence is bounded by `toReal` of any finite bound on `bklE`. -/
lemma bkl_le_toReal {p q : ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤) (h : bklE p q ≤ K) :
    bkl p q ≤ K.toReal :=
  bkl_le_of_bklE_le ENNReal.toReal_nonneg (by rwa [ENNReal.ofReal_toReal hK])

lemma bklE_compl (p q : ℝ) : bklE (1 - p) (1 - q) = bklE p q := by
  unfold bklE
  rw [bkl_compl]
  have e : ((0 < 1 - p → 0 < 1 - q) ∧ (1 - p < 1 → 1 - q < 1)) ↔
      ((0 < p → 0 < q) ∧ (p < 1 → q < 1)) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => by linarith [h2 (by linarith)], fun h => by linarith [h1 (by linarith)]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => by linarith [h2 (by linarith)], fun h => by linarith [h1 (by linarith)]⟩
  simp only [e]

lemma real_pos_of_ac {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ ≪ ν) {A : Set Ω} (hp : 0 < μ.real A) : 0 < ν.real A := by
  by_contra hq
  have hq0 : ν.real A = 0 := le_antisymm (not_lt.1 hq) measureReal_nonneg
  have h1 : ν A = 0 := (measureReal_eq_zero_iff (measure_ne_top ν A)).1 hq0
  have h2 : μ.real A = 0 := by simp [Measure.real, h h1]
  linarith

/-- **Binary data processing, extended form**: for probability measures `μ`, `ν` and a
measurable event `A`, `kl(μ(A), ν(A)) ≤ KL(μ ‖ ν)` in `[0, ∞]` (no absolute continuity or
integrability hypothesis; the right side is Mathlib's `klDiv`). -/
theorem bklE_le_klDiv {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set Ω} (hA : MeasurableSet A) :
    bklE (μ.real A) (ν.real A) ≤ klDiv μ ν := by
  by_cases htop : klDiv μ ν = ⊤
  · rw [htop]; exact le_top
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 htop
  have c0 : 0 < μ.real A → 0 < ν.real A := real_pos_of_ac hac
  have c1 : μ.real A < 1 → ν.real A < 1 := by
    intro h
    have h1 : 0 < μ.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    have h2 := real_pos_of_ac hac h1
    rw [probReal_compl_eq_one_sub hA] at h2
    linarith
  rw [bklE_of_cond c0 c1, klDiv_of_ac_of_integrable hac hint]
  refine ENNReal.ofReal_le_ofReal ?_
  have := bkl_le_integral_llr μ ν hac hint hA
  simp only [probReal_univ]
  linarith

/-- Lower semicontinuity of the extended binary divergence along sequences, in the form used for
the passage to an unbounded horizon. -/
theorem bklE_le_of_tendsto {p q : ℕ → ℝ} {P Q : ℝ} {K : ℝ≥0∞}
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (hp01 : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hq01 : ∀ n, 0 ≤ q n ∧ q n ≤ 1)
    (h : ∀ n, bklE (p n) (q n) ≤ K) : bklE P Q ≤ K := by
  by_cases hK : K = ⊤
  · rw [hK]; exact le_top
  have hP0 : 0 ≤ P := ge_of_tendsto' hp fun n => (hp01 n).1
  have hP1 : P ≤ 1 := le_of_tendsto' hp fun n => (hp01 n).2
  have hQ0 : 0 ≤ Q := ge_of_tendsto' hq fun n => (hq01 n).1
  have hQ1 : Q ≤ 1 := le_of_tendsto' hq fun n => (hq01 n).2
  have h2 : ∀ n a b, a * p n + b * (1 - p n)
      - Real.log (Real.exp a * q n + Real.exp b * (1 - q n)) ≤ K.toReal := by
    intro n a b
    have hc := cond_of_bklE_ne_top (ne_top_of_le_ne_top hK (h n))
    exact (Rand.two_point_le_bkl (hp01 n).1 (hp01 n).2 (hq01 n).1 (hq01 n).2 hc.1 hc.2 a b).trans
      (bkl_le_toReal hK (h n))
  have hlim : ∀ a b : ℝ, a * P + b * (1 - P)
      - Real.log (Real.exp a * Q + Real.exp b * (1 - Q)) ≤ K.toReal := by
    intro a b
    have hpos : Real.exp a * Q + Real.exp b * (1 - Q) ≠ 0 := by
      have ha := Real.exp_pos a
      have hb := Real.exp_pos b
      have : 0 < Real.exp a * Q + Real.exp b * (1 - Q) := by
        rcases hQ0.eq_or_lt with h0 | h0
        · rw [← h0]; simpa using hb
        · have := mul_pos ha h0
          have := mul_nonneg hb.le (sub_nonneg.2 hQ1)
          linarith
      exact this.ne'
    have hT : Tendsto (fun n => a * p n + b * (1 - p n)
        - Real.log (Real.exp a * q n + Real.exp b * (1 - q n))) atTop
        (𝓝 (a * P + b * (1 - P) - Real.log (Real.exp a * Q + Real.exp b * (1 - Q)))) :=
      ((hp.const_mul a).add ((hp.const_sub 1).const_mul b)).sub
        (((hq.const_mul (Real.exp a)).add ((hq.const_sub 1).const_mul (Real.exp b))).log hpos)
    exact le_of_tendsto' hT fun n => h2 n a b
  have hk0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  have c0 : 0 < P → 0 < Q := by
    intro hP
    by_contra hQ
    have hQz : Q = 0 := le_antisymm (not_lt.1 hQ) hQ0
    have := hlim ((K.toReal + 1) / P) 0
    rw [hQz] at this
    simp only [zero_mul, mul_zero, zero_add, Real.exp_zero, sub_zero, mul_one, Real.log_one]
      at this
    rw [div_mul_cancel₀ _ hP.ne'] at this
    linarith
  have c1 : P < 1 → Q < 1 := by
    intro hP
    by_contra hQ
    have hQz : Q = 1 := le_antisymm hQ1 (not_lt.1 hQ)
    have := hlim 0 ((K.toReal + 1) / (1 - P))
    rw [hQz] at this
    simp only [zero_mul, mul_zero, zero_add, Real.exp_zero, sub_self, mul_one, add_zero,
      Real.log_one, sub_zero] at this
    rw [div_mul_cancel₀ _ (sub_pos.2 hP).ne'] at this
    linarith
  rw [bklE_of_cond c0 c1, ← ENNReal.ofReal_toReal hK]
  exact ENNReal.ofReal_le_ofReal (bkl_le_of_two_point hP0 hP1 hQ0 hQ1 c0 c1 hlim)

/-! ## B. One adaptive step: KL of a finitely branching kernel -/

section Step

variable {X : Type*} [MeasurableSpace X] {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]

/-- A function of a point with countably many values and measurable fibres, combined with a
family of measurable functions of a second variable, is jointly measurable. -/
lemma measurable_fiber_prod {Y β : Type*} [Countable Y] [MeasurableSpace β] {a : X → Y}
    (ha : ∀ y, MeasurableSet {x | a x = y}) {g : Y → E → β} (hg : ∀ y, Measurable (g y)) :
    Measurable fun p : X × E => g (a p.1) p.2 := by
  intro T hT
  have : (fun p : X × E => g (a p.1) p.2) ⁻¹' T = ⋃ y, {x | a x = y} ×ˢ (g y ⁻¹' T) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨a p.1, rfl, h⟩
    · rintro ⟨y, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun y => (ha y).prod (hg y hT)

/-- **The one-step kernel.**  At the point `x` the instruction `a x` is either `some i` (the
next observation is drawn from the environment law `P i`) or `none` (it is drawn from the
environment-free kernel `φ`). -/
def stepKernel (a : X → Option ι) (ha : ∀ o, MeasurableSet {x | a x = o}) (φ : Kernel X E)
    (P : ι → Measure E) : Kernel X E where
  toFun x := (a x).elim (φ x) P
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun x => ((a x).elim (φ x) P) B) =
        fun x => if a x = none then φ x B
          else (fun o : Option ι => o.elim 0 fun i => P i B) (a x) := by
      funext x
      cases h : a x <;> simp
    rw [e]
    exact Measurable.ite (ha none) (Kernel.measurable_coe φ hB)
      (Rand.measurable_comp_of_fibers ha (fun o : Option ι => o.elim 0 fun i => P i B))

lemma stepKernel_some {a : X → Option ι} (ha : ∀ o, MeasurableSet {x | a x = o}) (φ : Kernel X E)
    (P : ι → Measure E) {x : X} {i : ι} (h : a x = some i) : stepKernel a ha φ P x = P i := by
  show (a x).elim (φ x) P = P i
  rw [h]; rfl

lemma stepKernel_none {a : X → Option ι} (ha : ∀ o, MeasurableSet {x | a x = o}) (φ : Kernel X E)
    (P : ι → Measure E) {x : X} (h : a x = none) : stepKernel a ha φ P x = φ x := by
  show (a x).elim (φ x) P = φ x
  rw [h]; rfl

instance stepKernel_markov (a : X → Option ι) (ha : ∀ o, MeasurableSet {x | a x = o})
    (φ : Kernel X E) [IsMarkovKernel φ] (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] :
    IsMarkovKernel (stepKernel a ha φ P) := by
  refine ⟨fun x => ?_⟩
  cases h : a x with
  | none => rw [stepKernel_none ha φ P h]; infer_instance
  | some i => rw [stepKernel_some ha φ P h]; infer_instance

/-- One step, absolutely continuous case (an equality). -/
lemma klDiv_step_of_ac (μ : Measure X) [IsFiniteMeasure μ] (a : X → Option ι)
    (ha : ∀ o, MeasurableSet {x | a x = o}) (φ : Kernel X E) [IsMarkovKernel φ]
    (P Q : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hac : ∀ i, P i ≪ Q i) :
    klDiv (μ ⊗ₘ stepKernel a ha φ P) (μ ⊗ₘ stepKernel a ha φ Q)
      = ∑ i, μ {x | a x = some i} * klDiv (P i) (Q i) := by
  classical
  set f : X × E → ℝ≥0∞ := fun p =>
    (fun (o : Option ι) (y : E) => o.elim 1 fun i => (P i).rnDeriv (Q i) y) (a p.1) p.2 with hfdef
  have hf : Measurable f := by
    refine measurable_fiber_prod ha (β := ℝ≥0∞)
      (g := fun (o : Option ι) (y : E) => o.elim 1 fun i => (P i).rnDeriv (Q i) y) fun o => ?_
    cases o with
    | none => exact measurable_const
    | some i => exact Measure.measurable_rnDeriv _ _
  have hwd : μ ⊗ₘ stepKernel a ha φ P = (μ ⊗ₘ stepKernel a ha φ Q).withDensity f := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.compProd_apply (μ := μ) (κ := stepKernel a ha φ P) hs, withDensity_apply f hs,
      ← lintegral_indicator hs]
    rw [Measure.lintegral_compProd (f := s.indicator f) (hf.indicator hs)]
    refine lintegral_congr fun x => ?_
    have hsec : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
    cases h : a x with
    | none =>
      rw [stepKernel_none ha φ P h, stepKernel_none ha φ Q h]
      have e : (fun y => s.indicator f (x, y)) =
          (Prod.mk x ⁻¹' s).indicator fun _ => (1 : ℝ≥0∞) := by
        funext y
        by_cases hy : (x, y) ∈ s
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ Prod.mk x ⁻¹' s from hy)]
          simp [hfdef, h]
        · rw [Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' s from hy)]
      rw [e, lintegral_indicator hsec]
      simp
    | some i =>
      rw [stepKernel_some ha φ P h, stepKernel_some ha φ Q h]
      have e : (fun y => s.indicator f (x, y)) =
          (Prod.mk x ⁻¹' s).indicator fun y => (P i).rnDeriv (Q i) y := by
        funext y
        by_cases hy : (x, y) ∈ s
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ Prod.mk x ⁻¹' s from hy)]
          simp [hfdef, h]
        · rw [Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' s from hy)]
      rw [e, lintegral_indicator hsec, Measure.setLIntegral_rnDeriv (hac i)]
  have hac2 : μ ⊗ₘ stepKernel a ha φ P ≪ μ ⊗ₘ stepKernel a ha φ Q := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  rw [klDiv_eq_lintegral_klFun_of_ac hac2]
  have e1 : ∫⁻ p, ENNReal.ofReal (klFun (((μ ⊗ₘ stepKernel a ha φ P).rnDeriv
      (μ ⊗ₘ stepKernel a ha φ Q)) p).toReal) ∂(μ ⊗ₘ stepKernel a ha φ Q)
      = ∫⁻ p, ENNReal.ofReal (klFun (f p).toReal) ∂(μ ⊗ₘ stepKernel a ha φ Q) := by
    refine lintegral_congr_ae ?_
    have := Measure.rnDeriv_withDensity (μ ⊗ₘ stepKernel a ha φ Q) hf
    rw [← hwd] at this
    filter_upwards [this] with p hp
    rw [hp]
  rw [e1, Measure.lintegral_compProd (f := fun p => ENNReal.ofReal (klFun (f p).toReal))
    ((measurable_klFun.comp hf.ennreal_toReal).ennreal_ofReal)]
  have e2 : ∀ x, ∫⁻ y, ENNReal.ofReal (klFun (f (x, y)).toReal) ∂(stepKernel a ha φ Q x)
      = ∑ i, ({x | a x = some i} : Set X).indicator (fun _ => klDiv (P i) (Q i)) x := by
    intro x
    cases h : a x with
    | none =>
      have : ∀ y, f (x, y) = 1 := fun y => by simp [hfdef, h]
      simp [this, h, klFun_one]
    | some j =>
      rw [stepKernel_some ha φ Q h]
      have : ∀ y, f (x, y) = (P j).rnDeriv (Q j) y := fun y => by simp [hfdef, h]
      simp_rw [this]
      rw [← klDiv_eq_lintegral_klFun_of_ac (hac j)]
      rw [Finset.sum_eq_single j]
      · simp [h]
      · intro i _ hij
        have : x ∉ {x | a x = some i} := by
          simp only [Set.mem_ofPred_eq, h, Option.some.injEq]
          exact fun hh => hij hh.symm
        exact Set.indicator_of_notMem this _
      · intro hj; exact absurd (mem_univ j) hj
  simp_rw [e2]
  rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (ha (some i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const (ha (some i)), mul_comm]

/-- **KL of one adaptive step.**  For a finite measure `μ` on the past and two environments
`P`, `Q`, the conditional divergence of the next observation is at most
`∑ᵢ μ{instruction = i} · KL(Pᵢ ‖ Qᵢ)`; environment-free steps contribute nothing.  No absolute
continuity is assumed (`klDiv` may be `⊤`, and `0 * ⊤ = 0`). -/
theorem klDiv_step_le (μ : Measure X) [IsFiniteMeasure μ] (a : X → Option ι)
    (ha : ∀ o, MeasurableSet {x | a x = o}) (φ : Kernel X E) [IsMarkovKernel φ]
    (P Q : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (μ ⊗ₘ stepKernel a ha φ P) (μ ⊗ₘ stepKernel a ha φ Q)
      ≤ ∑ i, μ {x | a x = some i} * klDiv (P i) (Q i) := by
  classical
  by_cases hbad : ∃ i, μ {x | a x = some i} ≠ 0 ∧ ¬ P i ≪ Q i
  · obtain ⟨i, hi, hnac⟩ := hbad
    refine le_top.trans ?_
    calc (⊤ : ℝ≥0∞) = μ {x | a x = some i} * klDiv (P i) (Q i) := by
          rw [klDiv_of_not_ac hnac, ENNReal.mul_top hi]
      _ ≤ ∑ i, μ {x | a x = some i} * klDiv (P i) (Q i) :=
          Finset.single_le_sum (f := fun i => μ {x | a x = some i} * klDiv (P i) (Q i))
            (fun _ _ => bot_le) (mem_univ i)
  · push Not at hbad
    set R : ι → Measure E := fun i => if P i ≪ Q i then P i else Q i with hR
    have hprob : ∀ i, IsProbabilityMeasure (R i) := by
      intro i
      simp only [hR]
      split_ifs <;> infer_instance
    have hac : ∀ i, R i ≪ Q i := by
      intro i
      simp only [hR]
      split_ifs with h
      · exact h
      · exact Measure.AbsolutelyContinuous.rfl
    have hae : ∀ᵐ x ∂μ, ∀ i, ¬ P i ≪ Q i → a x ≠ some i := by
      rw [ae_all_iff]
      intro i
      by_cases h : P i ≪ Q i
      · exact ae_of_all _ fun x hn => absurd h hn
      · have h0 : μ {x | a x = some i} = 0 := by
          by_contra hne
          exact h (hbad i hne)
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _
        exact hx
    have hker : (stepKernel a ha φ P : X → Measure E) =ᵐ[μ] stepKernel a ha φ R := by
      filter_upwards [hae] with x hx
      cases h : a x with
      | none => rw [stepKernel_none ha φ P h, stepKernel_none ha φ R h]
      | some i =>
        rw [stepKernel_some ha φ P h, stepKernel_some ha φ R h]
        have : P i ≪ Q i := by
          by_contra hn
          exact hx i hn h
        simp only [hR, this, ite_true]
    rw [Measure.compProd_congr hker, klDiv_step_of_ac μ a ha φ R Q hac]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : P i ≪ Q i
    · have : R i = P i := by simp only [hR, h, ite_true]
      rw [this]
    · have : R i = Q i := by simp only [hR, h, ite_false]
      rw [this, klDiv_self]
      simp

end Step

/-! ## C. Randomised adaptive procedures against arbitrary observation laws -/

section Model

variable {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E] {Sd : Type*} [MeasurableSpace Sd]

/-- A **randomised adaptive sampling-and-stopping procedure** with arm set `ι`, observation space
`E` and seed space `Sd`.  Histories are lists of observations, most recent first (the convention
of `GaussStopped.GSampler` and `Stopped.Sampler`).  Given the seed `s` and the history `h`:

* `next s h` is the arm pulled next;
* `stop s h` says whether the procedure stops at `h` (it is *halted* from the first such history
  on);
* `cens s h` says that the response to the next pull is *censored*: it is not drawn from the
  environment law of the arm but from the environment-free kernel `free`;
* `free n (s, y)` is the environment-free law of the next response after the length-`n` history
  `y`: it is used for censored pulls and to pad the transcript after halting (a Dirac mass for a
  deterministic reply, a fixed law for padding).

All four are jointly measurable in the seed and the history of each fixed length. -/
structure Proc (ι E Sd : Type*) [MeasurableSpace E] [MeasurableSpace Sd] where
  /-- the arm pulled after a history -/
  next : Sd → List E → ι
  /-- whether to stop at a history -/
  stop : Sd → List E → Bool
  /-- whether the response to the next pull is censored (environment-free) -/
  cens : Sd → List E → Bool
  /-- the environment-free law of the next response (censored pulls, padding after halting) -/
  free : (n : ℕ) → Kernel (Sd × (Fin n → E)) E
  free_markov : ∀ n, IsMarkovKernel (free n)
  meas_next : ∀ (k : ℕ) (i : ι),
    MeasurableSet {p : Sd × (Fin k → E) | next p.1 (List.ofFn p.2) = i}
  meas_stop : ∀ k : ℕ, MeasurableSet {p : Sd × (Fin k → E) | stop p.1 (List.ofFn p.2) = true}
  meas_cens : ∀ k : ℕ, MeasurableSet {p : Sd × (Fin k → E) | cens p.1 (List.ofFn p.2) = true}

attribute [instance] Proc.free_markov

/-- Forget the most recent observation. -/
def jtail (n : ℕ) (p : Sd × (Fin (n + 1) → E)) : Sd × (Fin n → E) := (p.1, Fin.tail p.2)

/-- Append a new (most recent) observation. -/
def jcons (n : ℕ) (q : (Sd × (Fin n → E)) × E) : Sd × (Fin (n + 1) → E) :=
  (q.1.1, Fin.cons q.2 q.1.2)

lemma measurable_jtail (n : ℕ) : Measurable (jtail (Sd := Sd) (E := E) n) :=
  measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun _ => measurable_pi_apply _ :
      Measurable fun y : Fin (n + 1) → E => (Fin.tail y : Fin n → E)).comp measurable_snd)

lemma measurable_jcons (n : ℕ) : Measurable (jcons (Sd := Sd) (E := E) n) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_snd
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

lemma jtail_jcons (n : ℕ) (q : (Sd × (Fin n → E)) × E) : jtail n (jcons n q) = q.1 := by
  rcases q with ⟨⟨s, y⟩, t⟩
  simp [jtail, jcons]

lemma ofFn_tail (n : ℕ) (y : Fin (n + 1) → E) :
    List.ofFn y = y 0 :: List.ofFn (Fin.tail y) := by
  rw [List.ofFn_succ]; rfl

lemma ofFn_jcons (n : ℕ) (q : (Sd × (Fin n → E)) × E) :
    List.ofFn (jcons n q).2 = q.2 :: List.ofFn q.1.2 := by
  rw [ofFn_tail]
  simp [jcons]

/-- The procedure has stopped at this history or at an earlier one. -/
def halted (Pr : Proc ι E Sd) (s : Sd) : List E → Bool
  | [] => Pr.stop s []
  | y :: h => halted Pr s h || Pr.stop s (y :: h)

/-- The halted (seed, history) pairs of length `n`. -/
def hset (Pr : Proc ι E Sd) (n : ℕ) : Set (Sd × (Fin n → E)) :=
  {p | halted Pr p.1 (List.ofFn p.2) = true}

lemma measurableSet_hset (Pr : Proc ι E Sd) : ∀ n, MeasurableSet (hset Pr n)
  | 0 => by
    have : hset Pr 0 = {p : Sd × (Fin 0 → E) | Pr.stop p.1 (List.ofFn p.2) = true} := by
      ext p; simp [hset, halted]
    rw [this]; exact Pr.meas_stop 0
  | n + 1 => by
    have : hset Pr (n + 1) = jtail n ⁻¹' (hset Pr n) ∪
        {p : Sd × (Fin (n + 1) → E) | Pr.stop p.1 (List.ofFn p.2) = true} := by
      ext p
      simp only [hset, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, jtail]
      rw [ofFn_tail n p.2, halted, Bool.or_eq_true, ← ofFn_tail n p.2]
    rw [this]
    exact (measurable_jtail n (measurableSet_hset Pr n)).union (Pr.meas_stop (n + 1))

/-- The instruction at a (seed, history) pair: `some i` when the procedure, not yet halted, pulls
arm `i` and observes an uncensored response from the environment; `none` when the next response
is environment-free (halted, or censored pull). -/
def act (Pr : Proc ι E Sd) (n : ℕ) (p : Sd × (Fin n → E)) : Option ι :=
  if halted Pr p.1 (List.ofFn p.2) = true ∨ Pr.cens p.1 (List.ofFn p.2) = true then none
  else some (Pr.next p.1 (List.ofFn p.2))

/-- Round-`n` event "not halted, pulls arm `i`, response observed from the environment". -/
def obsSet (Pr : Proc ι E Sd) (n : ℕ) (i : ι) : Set (Sd × (Fin n → E)) :=
  {p | act Pr n p = some i}

/-- Round-`n` event "not halted, pulls arm `i`" (censored or not). -/
def pullSet (Pr : Proc ι E Sd) (n : ℕ) (i : ι) : Set (Sd × (Fin n → E)) :=
  {p | halted Pr p.1 (List.ofFn p.2) = false ∧ Pr.next p.1 (List.ofFn p.2) = i}

lemma obsSet_eq (Pr : Proc ι E Sd) (n : ℕ) (i : ι) :
    obsSet Pr n i = ((hset Pr n)ᶜ ∩ {p | Pr.cens p.1 (List.ofFn p.2) = true}ᶜ) ∩
      {p | Pr.next p.1 (List.ofFn p.2) = i} := by
  ext p
  simp only [obsSet, act, hset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
  by_cases h1 : halted Pr p.1 (List.ofFn p.2) = true
  · simp [h1]
  · by_cases h2 : Pr.cens p.1 (List.ofFn p.2) = true
    · simp [h2]
    · simp [h1, h2]

lemma pullSet_eq (Pr : Proc ι E Sd) (n : ℕ) (i : ι) :
    pullSet Pr n i = (hset Pr n)ᶜ ∩ {p | Pr.next p.1 (List.ofFn p.2) = i} := by
  ext p
  simp [pullSet, hset]

lemma measurableSet_obsSet (Pr : Proc ι E Sd) (n : ℕ) (i : ι) : MeasurableSet (obsSet Pr n i) := by
  rw [obsSet_eq]
  exact ((measurableSet_hset Pr n).compl.inter (Pr.meas_cens n).compl).inter (Pr.meas_next n i)

lemma measurableSet_pullSet (Pr : Proc ι E Sd) (n : ℕ) (i : ι) :
    MeasurableSet (pullSet Pr n i) := by
  rw [pullSet_eq]
  exact (measurableSet_hset Pr n).compl.inter (Pr.meas_next n i)

lemma obsSet_subset_pullSet (Pr : Proc ι E Sd) (n : ℕ) (i : ι) : obsSet Pr n i ⊆ pullSet Pr n i := by
  rw [obsSet_eq, pullSet_eq]
  exact fun p hp => ⟨hp.1.1, hp.2⟩

/-- If nothing is ever censored, the observed pulls are all the pulls. -/
lemma obsSet_eq_pullSet (Pr : Proc ι E Sd) (hc : ∀ s h, Pr.cens s h = false) (n : ℕ) (i : ι) :
    obsSet Pr n i = pullSet Pr n i := by
  rw [obsSet_eq, pullSet_eq]
  ext p
  simp [hc]

lemma measurableSet_act (Pr : Proc ι E Sd) (n : ℕ) (o : Option ι) :
    MeasurableSet {p | act Pr n p = o} := by
  cases o with
  | none =>
    have : {p | act Pr n p = none} = (⋃ i, obsSet Pr n i)ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, obsSet, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases act Pr n p <;> simp
    rw [this]
    exact (MeasurableSet.iUnion fun i => measurableSet_obsSet Pr n i).compl
  | some i => exact measurableSet_obsSet Pr n i

/-- The one-step transition kernel from (seed, history) pairs of length `n` in the environment
`P`: the law `P i` of the pulled arm at an uncensored pull before halting, `Pr.free n`
otherwise. -/
def kern (Pr : Proc ι E Sd) (P : ι → Measure E) (n : ℕ) : Kernel (Sd × (Fin n → E)) E :=
  stepKernel (act Pr n) (measurableSet_act Pr n) (Pr.free n) P

instance kern_markov (Pr : Proc ι E Sd) (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)]
    (n : ℕ) : IsMarkovKernel (kern Pr P n) := by
  unfold kern; infer_instance

/-- **Joint law of the seed and the transcript at horizon `n`** in the environment `P`, the seed
being drawn from `ν`.  Coordinate `0` of the transcript is the most recent observation; after
halting the transcript is padded with environment-free draws. -/
def law (Pr : Proc ι E Sd) (ν : Measure Sd) (P : ι → Measure E) :
    (n : ℕ) → Measure (Sd × (Fin n → E))
  | 0 => ν.map fun s => (s, (Fin.elim0 : Fin 0 → E))
  | n + 1 => ((law Pr ν P n) ⊗ₘ (kern Pr P n)).map (jcons n)

lemma law_zero (Pr : Proc ι E Sd) (ν : Measure Sd) (P : ι → Measure E) :
    law Pr ν P 0 = ν.map fun s => (s, (Fin.elim0 : Fin 0 → E)) := rfl

lemma law_succ (Pr : Proc ι E Sd) (ν : Measure Sd) (P : ι → Measure E) (n : ℕ) :
    law Pr ν P (n + 1) = ((law Pr ν P n) ⊗ₘ (kern Pr P n)).map (jcons n) := rfl

variable (Pr : Proc ι E Sd) (ν : Measure Sd) [IsProbabilityMeasure ν]
  (P Q : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

instance law_prob : ∀ n, IsProbabilityMeasure (law Pr ν P n)
  | 0 => by
    rw [law_zero]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_id.prodMk measurable_const).aemeasurable).2 inferInstance
  | n + 1 => by
    have := law_prob n
    rw [law_succ]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_jcons n).aemeasurable).2 inferInstance

/-- Consistency of the horizons: forgetting the last observation of the `(n+1)`-transcript gives
the `n`-transcript. -/
theorem law_map_jtail (n : ℕ) : (law Pr ν P (n + 1)).map (jtail n) = law Pr ν P n := by
  rw [law_succ, Measure.map_map (measurable_jtail n) (measurable_jcons n)]
  have : (jtail (Sd := Sd) (E := E) n ∘ jcons n) = Prod.fst := by
    funext q; exact jtail_jcons n q
  rw [this]
  exact Measure.fst_compProd _ _

/-- One-step disintegration of the transcript law (Tonelli form). -/
theorem lintegral_law_succ (n : ℕ) {F : Sd × (Fin (n + 1) → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(law Pr ν P (n + 1)) =
      ∫⁻ x, ∫⁻ t, F (jcons n (x, t)) ∂(kern Pr P n x) ∂(law Pr ν P n) := by
  rw [law_succ, lintegral_map hF (measurable_jcons n),
    Measure.lintegral_compProd (f := fun q => F (jcons n q)) (hF.comp (measurable_jcons n))]

/-! ### The chain rule along the transcript -/

/-- `E_P[N_i^obs(τ ∧ n)]`: expected number of *uncensored* pulls of arm `i` before halting, among
the first `n` rounds (the sum over rounds of the probability of such a pull; see
`lintegral_cntObs`). -/
def expObs (n : ℕ) (i : ι) : ℝ≥0∞ := ∑ m ∈ range n, law Pr ν P m (obsSet Pr m i)

/-- `E_P[N_i(τ ∧ n)]`: expected number of pulls of arm `i` before halting, among the first `n`
rounds (see `lintegral_cntPull`). -/
def expPull (n : ℕ) (i : ι) : ℝ≥0∞ := ∑ m ∈ range n, law Pr ν P m (pullSet Pr m i)

/-- `E_P[N_i^obs(τ)] ∈ [0, ∞]`: expected number of uncensored pulls of arm `i` before halting. -/
def expObsInf (i : ι) : ℝ≥0∞ := ⨆ n, expObs Pr ν P n i

/-- `E_P[N_i(τ)] ∈ [0, ∞]`: expected number of pulls of arm `i` before halting. -/
def expPullInf (i : ι) : ℝ≥0∞ := ⨆ n, expPull Pr ν P n i

lemma expObs_le_expPull (n : ℕ) (i : ι) : expObs Pr ν P n i ≤ expPull Pr ν P n i :=
  Finset.sum_le_sum fun m _ => measure_mono (obsSet_subset_pullSet Pr m i)

lemma expObs_mono (i : ι) : Monotone fun n => expObs Pr ν P n i := fun _ _ h =>
  Finset.sum_le_sum_of_subset (range_mono h)

lemma expPull_mono (i : ι) : Monotone fun n => expPull Pr ν P n i := fun _ _ h =>
  Finset.sum_le_sum_of_subset (range_mono h)

lemma expObs_le_expObsInf (n : ℕ) (i : ι) : expObs Pr ν P n i ≤ expObsInf Pr ν P i :=
  le_iSup (fun n => expObs Pr ν P n i) n

lemma expPull_le_expPullInf (n : ℕ) (i : ι) : expPull Pr ν P n i ≤ expPullInf Pr ν P i :=
  le_iSup (fun n => expPull Pr ν P n i) n

lemma expObsInf_le_expPullInf (i : ι) : expObsInf Pr ν P i ≤ expPullInf Pr ν P i :=
  iSup_mono fun n => expObs_le_expPull Pr ν P n i

lemma expPull_le (n : ℕ) (i : ι) : expPull Pr ν P n i ≤ n := by
  unfold expPull
  calc ∑ m ∈ range n, law Pr ν P m (pullSet Pr m i) ≤ ∑ _m ∈ range n, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun m _ => prob_le_one
    _ = n := by simp

lemma expPull_ne_top (n : ℕ) (i : ι) : expPull Pr ν P n i ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (expPull_le Pr ν P n i)

lemma expObs_ne_top (n : ℕ) (i : ι) : expObs Pr ν P n i ≠ ⊤ :=
  ne_top_of_le_ne_top (expPull_ne_top Pr ν P n i) (expObs_le_expPull Pr ν P n i)

/-- If nothing is ever censored, `expObs = expPull`. -/
lemma expObs_eq_expPull (hc : ∀ s h, Pr.cens s h = false) (n : ℕ) (i : ι) :
    expObs Pr ν P n i = expPull Pr ν P n i := by
  unfold expObs expPull
  simp_rw [obsSet_eq_pullSet Pr hc]

lemma expObsInf_eq_expPullInf (hc : ∀ s h, Pr.cens s h = false) (i : ι) :
    expObsInf Pr ν P i = expPullInf Pr ν P i := by
  unfold expObsInf expPullInf
  simp_rw [expObs_eq_expPull Pr ν P hc]

/-- One step of the chain rule for the transcript laws. -/
theorem klDiv_law_succ_le (n : ℕ) :
    klDiv (law Pr ν P (n + 1)) (law Pr ν Q (n + 1)) ≤
      klDiv (law Pr ν P n) (law Pr ν Q n) +
        ∑ i, law Pr ν P n (obsSet Pr n i) * klDiv (P i) (Q i) := by
  rw [law_succ, law_succ]
  refine (klDiv_map_le _ _ (measurable_jcons n)).trans ?_
  rw [klDiv_compProd_eq_add]
  gcongr
  exact klDiv_step_le (law Pr ν P n) (act Pr n) (measurableSet_act Pr n) (Pr.free n) P Q

/-- **KL chain rule for adaptively sampled transcripts, arbitrary observation laws.**  The
divergence between the horizon-`n` laws of (seed, transcript) in the environments `P` and `Q` is
at most `∑ᵢ E_P[N_i^obs(τ ∧ n)] · KL(Pᵢ ‖ Qᵢ)`, with Mathlib's `klDiv` (possibly `⊤`) and
`0 * ⊤ = 0`.  Censored pulls and rounds after halting do not contribute. -/
theorem klDiv_law_le (n : ℕ) :
    klDiv (law Pr ν P n) (law Pr ν Q n) ≤ ∑ i, expObs Pr ν P n i * klDiv (P i) (Q i) := by
  induction n with
  | zero =>
    have : law Pr ν Q 0 = law Pr ν P 0 := rfl
    rw [this, klDiv_self]
    exact bot_le
  | succ n ih =>
    refine (klDiv_law_succ_le Pr ν P Q n).trans ?_
    calc klDiv (law Pr ν P n) (law Pr ν Q n) +
          ∑ i, law Pr ν P n (obsSet Pr n i) * klDiv (P i) (Q i)
        ≤ ∑ i, expObs Pr ν P n i * klDiv (P i) (Q i) +
          ∑ i, law Pr ν P n (obsSet Pr n i) * klDiv (P i) (Q i) := by gcongr
      _ = ∑ i, expObs Pr ν P (n + 1) i * klDiv (P i) (Q i) := by
        simp only [expObs, sum_range_succ, add_mul, sum_add_distrib]

/-! ### Transport inequalities -/

/-- **Transport inequality at a finite horizon** (general observation laws, randomised
procedure, censoring).  For every measurable event `A` of the seed and the horizon-`n`
transcript,
`kl(P(A), Q(A)) ≤ ∑ᵢ E_P[N_i^obs(τ ∧ n)] · KL(Pᵢ ‖ Qᵢ)`. -/
theorem transport_finite (n : ℕ) {A : Set (Sd × (Fin n → E))} (hA : MeasurableSet A) :
    bklE ((law Pr ν P n).real A) ((law Pr ν Q n).real A) ≤
      ∑ i, expObs Pr ν P n i * klDiv (P i) (Q i) :=
  (bklE_le_klDiv _ _ hA).trans (klDiv_law_le Pr ν P Q n)

/-- The same with all pulls counted: `kl(P(A), Q(A)) ≤ ∑ᵢ E_P[N_i(τ ∧ n)] · KL(Pᵢ ‖ Qᵢ)`. -/
theorem transport_finite_pull (n : ℕ) {A : Set (Sd × (Fin n → E))} (hA : MeasurableSet A) :
    bklE ((law Pr ν P n).real A) ((law Pr ν Q n).real A) ≤
      ∑ i, expPull Pr ν P n i * klDiv (P i) (Q i) :=
  (transport_finite Pr ν P Q n hA).trans
    (Finset.sum_le_sum fun i _ => by gcongr; exact expObs_le_expPull Pr ν P n i)

/-- Real-valued form of `transport_finite` when all the arm divergences are finite. -/
theorem transport_finite_real (hK : ∀ i, klDiv (P i) (Q i) ≠ ⊤) (n : ℕ)
    {A : Set (Sd × (Fin n → E))} (hA : MeasurableSet A) :
    bkl ((law Pr ν P n).real A) ((law Pr ν Q n).real A) ≤
      ∑ i, (expObs Pr ν P n i).toReal * (klDiv (P i) (Q i)).toReal := by
  have hne : ∑ i, expObs Pr ν P n i * klDiv (P i) (Q i) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (expObs_ne_top Pr ν P n i) (hK i)
  have h := bkl_le_toReal hne (transport_finite Pr ν P Q n hA)
  rwa [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (expObs_ne_top Pr ν P n i) (hK i),
    Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul] at h

/-- **Transport inequality in the limit of the horizons.**  `A n` is the horizon-`n` version of
an event of the run; if its probabilities converge to `p` under `P` and to `q` under `Q`, then
`kl(p, q) ≤ ∑ᵢ E_P[N_i^obs(τ)] · KL(Pᵢ ‖ Qᵢ)`.  Nothing is assumed finite: `E_P[N_i^obs(τ)]`
and `KL(Pᵢ ‖ Qᵢ)` live in `[0, ∞]`. -/
theorem transport_tendsto {A : ∀ n, Set (Sd × (Fin n → E))} (hA : ∀ n, MeasurableSet (A n))
    {p q : ℝ} (hp : Tendsto (fun n => (law Pr ν P n).real (A n)) atTop (𝓝 p))
    (hq : Tendsto (fun n => (law Pr ν Q n).real (A n)) atTop (𝓝 q)) :
    bklE p q ≤ ∑ i, expObsInf Pr ν P i * klDiv (P i) (Q i) := by
  refine bklE_le_of_tendsto hp hq (fun n => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun n => ⟨measureReal_nonneg, measureReal_le_one⟩) fun n => ?_
  refine (transport_finite Pr ν P Q n (hA n)).trans (Finset.sum_le_sum fun i _ => ?_)
  gcongr
  exact expObs_le_expObsInf Pr ν P n i

/-- `transport_tendsto` with all pulls counted. -/
theorem transport_tendsto_pull {A : ∀ n, Set (Sd × (Fin n → E))}
    (hA : ∀ n, MeasurableSet (A n)) {p q : ℝ}
    (hp : Tendsto (fun n => (law Pr ν P n).real (A n)) atTop (𝓝 p))
    (hq : Tendsto (fun n => (law Pr ν Q n).real (A n)) atTop (𝓝 q)) :
    bklE p q ≤ ∑ i, expPullInf Pr ν P i * klDiv (P i) (Q i) :=
  (transport_tendsto Pr ν P Q hA hp hq).trans
    (Finset.sum_le_sum fun i _ => by gcongr; exact expObsInf_le_expPullInf Pr ν P i)

end Model

/-! ## D. Counts, stopped events and the unbounded-horizon transport inequality -/

section Stopped

variable {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E] {Sd : Type*} [MeasurableSpace Sd]

lemma mem_obsSet_iff (Pr : Proc ι E Sd) (n : ℕ) (i : ι) (p : Sd × (Fin n → E)) :
    p ∈ obsSet Pr n i ↔ halted Pr p.1 (List.ofFn p.2) = false ∧
      Pr.cens p.1 (List.ofFn p.2) = false ∧ Pr.next p.1 (List.ofFn p.2) = i := by
  rw [obsSet_eq]
  simp [hset, and_assoc]

lemma mem_pullSet_iff (Pr : Proc ι E Sd) (n : ℕ) (i : ι) (p : Sd × (Fin n → E)) :
    p ∈ pullSet Pr n i ↔ halted Pr p.1 (List.ofFn p.2) = false ∧
      Pr.next p.1 (List.ofFn p.2) = i := Iff.rfl

open scoped Classical in
/-- Number of uncensored pulls of arm `i` before halting along a history. -/
def cntObs (Pr : Proc ι E Sd) (i : ι) (s : Sd) : List E → ℕ
  | [] => 0
  | _ :: h => cntObs Pr i s h +
      if halted Pr s h = false ∧ Pr.cens s h = false ∧ Pr.next s h = i then 1 else 0

open scoped Classical in
/-- Number of pulls of arm `i` before halting along a history. -/
def cntPull (Pr : Proc ι E Sd) (i : ι) (s : Sd) : List E → ℕ
  | [] => 0
  | _ :: h => cntPull Pr i s h + if halted Pr s h = false ∧ Pr.next s h = i then 1 else 0

lemma cntObs_le_cntPull (Pr : Proc ι E Sd) (i : ι) (s : Sd) :
    ∀ h : List E, cntObs Pr i s h ≤ cntPull Pr i s h
  | [] => le_rfl
  | _ :: h => by
    classical
    simp only [cntObs, cntPull]
    refine add_le_add (cntObs_le_cntPull Pr i s h) ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.2⟩ h2
    · exact Nat.zero_le _
    · exact le_rfl

variable (Pr : Proc ι E Sd) (ν : Measure Sd) [IsProbabilityMeasure ν]
  (P Q : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

/-- Expectation of a count that increases by the indicator of a round event. -/
lemma lintegral_count (S : ∀ n, Set (Sd × (Fin n → E))) (hS : ∀ n, MeasurableSet (S n))
    (c : ∀ n, Sd × (Fin n → E) → ℝ≥0∞) (h0 : ∀ p, c 0 p = 0)
    (hs : ∀ n p, c (n + 1) p = c n (jtail n p) + (S n).indicator 1 (jtail n p)) :
    ∀ n, Measurable (c n) ∧
      ∫⁻ p, c n p ∂(law Pr ν P n) = ∑ m ∈ range n, law Pr ν P m (S m)
  | 0 => by
    have : c 0 = fun _ => 0 := funext h0
    rw [this]
    exact ⟨measurable_const, by simp⟩
  | n + 1 => by
    obtain ⟨hm, hi⟩ := lintegral_count S hS c h0 hs n
    have hG : Measurable fun x : Sd × (Fin n → E) => c n x + (S n).indicator 1 x :=
      hm.add (measurable_const.indicator (hS n))
    have e : c (n + 1) = (fun x : Sd × (Fin n → E) => c n x + (S n).indicator 1 x) ∘ jtail n :=
      funext fun p => hs n p
    refine ⟨by rw [e]; exact hG.comp (measurable_jtail n), ?_⟩
    rw [e]
    have := lintegral_map (μ := law Pr ν P (n + 1)) hG (measurable_jtail n)
    rw [law_map_jtail] at this
    show ∫⁻ p, (fun x : Sd × (Fin n → E) => c n x + (S n).indicator 1 x) (jtail n p)
      ∂(law Pr ν P (n + 1)) = _
    rw [← this, lintegral_add_left hm, hi, sum_range_succ, lintegral_indicator_one (hS n)]

lemma cntObs_step (i : ι) (n : ℕ) (p : Sd × (Fin (n + 1) → E)) :
    (cntObs Pr i p.1 (List.ofFn p.2) : ℝ≥0∞) =
      (cntObs Pr i (jtail n p).1 (List.ofFn (jtail n p).2) : ℝ≥0∞) +
        (obsSet Pr n i).indicator 1 (jtail n p) := by
  classical
  rw [ofFn_tail n p.2, cntObs]
  by_cases h : jtail n p ∈ obsSet Pr n i
  · have hc : halted Pr p.1 (List.ofFn (Fin.tail p.2)) = false ∧
        Pr.cens p.1 (List.ofFn (Fin.tail p.2)) = false ∧
          Pr.next p.1 (List.ofFn (Fin.tail p.2)) = i :=
      (mem_obsSet_iff Pr n i (jtail n p)).1 h
    rw [Set.indicator_of_mem h, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    simp [jtail]
  · have hc : ¬ (halted Pr p.1 (List.ofFn (Fin.tail p.2)) = false ∧
        Pr.cens p.1 (List.ofFn (Fin.tail p.2)) = false ∧
          Pr.next p.1 (List.ofFn (Fin.tail p.2)) = i) :=
      fun hh => h ((mem_obsSet_iff Pr n i (jtail n p)).2 hh)
    rw [Set.indicator_of_notMem h, ite_eq_right_of_eq_false _ _ (eq_false hc)]
    simp [jtail]

lemma cntPull_step (i : ι) (n : ℕ) (p : Sd × (Fin (n + 1) → E)) :
    (cntPull Pr i p.1 (List.ofFn p.2) : ℝ≥0∞) =
      (cntPull Pr i (jtail n p).1 (List.ofFn (jtail n p).2) : ℝ≥0∞) +
        (pullSet Pr n i).indicator 1 (jtail n p) := by
  classical
  rw [ofFn_tail n p.2, cntPull]
  by_cases h : jtail n p ∈ pullSet Pr n i
  · have hc : halted Pr p.1 (List.ofFn (Fin.tail p.2)) = false ∧
        Pr.next p.1 (List.ofFn (Fin.tail p.2)) = i :=
      (mem_pullSet_iff Pr n i (jtail n p)).1 h
    rw [Set.indicator_of_mem h, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    simp [jtail]
  · have hc : ¬ (halted Pr p.1 (List.ofFn (Fin.tail p.2)) = false ∧
        Pr.next p.1 (List.ofFn (Fin.tail p.2)) = i) :=
      fun hh => h ((mem_pullSet_iff Pr n i (jtail n p)).2 hh)
    rw [Set.indicator_of_notMem h, ite_eq_right_of_eq_false _ _ (eq_false hc)]
    simp [jtail]

/-- `expObs` is the expectation of the number of uncensored pulls of arm `i` before halting among
the first `n` rounds; the count is jointly measurable. -/
theorem lintegral_cntObs (n : ℕ) (i : ι) :
    ∫⁻ p, (cntObs Pr i p.1 (List.ofFn p.2) : ℝ≥0∞) ∂(law Pr ν P n) = expObs Pr ν P n i :=
  (lintegral_count Pr ν P (fun n => obsSet Pr n i) (fun n => measurableSet_obsSet Pr n i)
    (fun n p => (cntObs Pr i p.1 (List.ofFn p.2) : ℝ≥0∞)) (fun p => by simp [cntObs])
    (fun n p => cntObs_step Pr i n p) n).2

/-- `expPull` is the expectation of the number of pulls of arm `i` before halting among the first
`n` rounds. -/
theorem lintegral_cntPull (n : ℕ) (i : ι) :
    ∫⁻ p, (cntPull Pr i p.1 (List.ofFn p.2) : ℝ≥0∞) ∂(law Pr ν P n) = expPull Pr ν P n i :=
  (lintegral_count Pr ν P (fun n => pullSet Pr n i) (fun n => measurableSet_pullSet Pr n i)
    (fun n p => (cntPull Pr i p.1 (List.ofFn p.2) : ℝ≥0∞)) (fun p => by simp [cntPull])
    (fun n p => cntPull_step Pr i n p) n).2

/-! ### Events of the stopped run -/

/-- The run has stopped along the history, and the predicate `D` holds of the seed and the
history *at the stopping time* (for instance `D s h := dec s h = a` for a decision rule). -/
def stoppedWith (Pr : Proc ι E Sd) (D : Sd → List E → Prop) (s : Sd) : List E → Prop
  | [] => Pr.stop s [] = true ∧ D s []
  | y :: h => stoppedWith Pr D s h ∨
      (halted Pr s h = false ∧ Pr.stop s (y :: h) = true ∧ D s (y :: h))

/-- The horizon-`n` event "stopped within `n` rounds, with `D` at the stopping time". -/
def stopEv (Pr : Proc ι E Sd) (D : Sd → List E → Prop) (n : ℕ) : Set (Sd × (Fin n → E)) :=
  {p | stoppedWith Pr D p.1 (List.ofFn p.2)}

/-- Seed-and-history measurability of a predicate on stopped histories. -/
def MeasPred (D : Sd → List E → Prop) : Prop :=
  ∀ k : ℕ, MeasurableSet {p : Sd × (Fin k → E) | D p.1 (List.ofFn p.2)}

lemma MeasPred.true : MeasPred (fun (_ : Sd) (_ : List E) => True) := fun _ => MeasurableSet.univ

/-- Events described through a jointly measurable decision rule with countably many values. -/
lemma measPred_dec {A : Type*} [Countable A] {dec : Sd → List E → A}
    (hdec : ∀ (k : ℕ) (a : A), MeasurableSet {p : Sd × (Fin k → E) | dec p.1 (List.ofFn p.2) = a})
    (T : A → Prop) : MeasPred fun s h => T (dec s h) := fun k =>
  measurableSet_setOfPred.2 (Rand.measurable_comp_of_fibers (hdec k) T)

lemma stoppedWith_halted (D : Sd → List E → Prop) (s : Sd) :
    ∀ h : List E, stoppedWith Pr D s h → halted Pr s h = true
  | [] => fun hh => hh.1
  | y :: h => fun hh => by
    rw [halted, Bool.or_eq_true]
    rcases hh with hh | hh
    · exact Or.inl (stoppedWith_halted D s h hh)
    · exact Or.inr hh.2.1

lemma stoppedWith_true (s : Sd) :
    ∀ h : List E, stoppedWith Pr (fun _ _ => True) s h ↔ halted Pr s h = true
  | [] => by simp [stoppedWith, halted]
  | y :: h => by
    rw [stoppedWith, halted, Bool.or_eq_true, stoppedWith_true s h]
    cases halted Pr s h <;> simp

lemma stoppedWith_and (D D' : Sd → List E → Prop) (s : Sd) :
    ∀ h : List E, stoppedWith Pr D s h → stoppedWith Pr D' s h →
      stoppedWith Pr (fun s h => D s h ∧ D' s h) s h
  | [] => fun h1 h2 => ⟨h1.1, h1.2, h2.2⟩
  | y :: h => fun h1 h2 => by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (stoppedWith_and D D' s h h1 h2)
      · have := stoppedWith_halted Pr D s h h1
        rw [h2.1] at this
        exact absurd this (by simp)
    · rcases h2 with h2 | h2
      · have := stoppedWith_halted Pr D' s h h2
        rw [h1.1] at this
        exact absurd this (by simp)
      · exact Or.inr ⟨h1.1, h1.2.1, h1.2.2, h2.2.2⟩

lemma stoppedWith_mono {D D' : Sd → List E → Prop} (hDD : ∀ s h, D s h → D' s h) (s : Sd) :
    ∀ h : List E, stoppedWith Pr D s h → stoppedWith Pr D' s h
  | [] => fun hh => ⟨hh.1, hDD _ _ hh.2⟩
  | y :: h => fun hh => by
    rcases hh with hh | hh
    · exact Or.inl (stoppedWith_mono hDD s h hh)
    · exact Or.inr ⟨hh.1, hh.2.1, hDD _ _ hh.2.2⟩

lemma stoppedWith_false (s : Sd) :
    ∀ h : List E, ¬ stoppedWith Pr (fun _ _ => False) s h
  | [] => fun hh => hh.2
  | y :: h => fun hh => by
    rcases hh with hh | hh
    · exact stoppedWith_false s h hh
    · exact hh.2.2

lemma stopEv_true (n : ℕ) : stopEv Pr (fun _ _ => True) n = hset Pr n := by
  ext p
  exact stoppedWith_true Pr p.1 _

lemma stopEv_succ (D : Sd → List E → Prop) (n : ℕ) :
    stopEv Pr D (n + 1) = jtail n ⁻¹' (stopEv Pr D n) ∪
      (((jtail n ⁻¹' (hset Pr n))ᶜ ∩
        {p : Sd × (Fin (n + 1) → E) | Pr.stop p.1 (List.ofFn p.2) = true}) ∩
        {p : Sd × (Fin (n + 1) → E) | D p.1 (List.ofFn p.2)}) := by
  ext p
  simp only [stopEv, hset, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_inter_iff,
    Set.mem_compl_iff, jtail, Bool.not_eq_true]
  rw [ofFn_tail n p.2, stoppedWith, ← ofFn_tail n p.2, and_assoc]

lemma measurableSet_stopEv {D : Sd → List E → Prop} (hD : MeasPred D) :
    ∀ n, MeasurableSet (stopEv Pr D n)
  | 0 => by
    have : stopEv Pr D 0 = {p : Sd × (Fin 0 → E) | Pr.stop p.1 (List.ofFn p.2) = true} ∩
        {p : Sd × (Fin 0 → E) | D p.1 (List.ofFn p.2)} := by
      ext p; simp [stopEv, stoppedWith]
    rw [this]
    exact (Pr.meas_stop 0).inter (hD 0)
  | n + 1 => by
    rw [stopEv_succ]
    exact (measurable_jtail n (measurableSet_stopEv hD n)).union
      ((((measurable_jtail n (measurableSet_hset Pr n)).compl).inter (Pr.meas_stop (n + 1))).inter
        (hD (n + 1)))

lemma stopEv_subset_succ (D : Sd → List E → Prop) (n : ℕ) :
    jtail n ⁻¹' (stopEv Pr D n) ⊆ stopEv Pr D (n + 1) := by
  rw [stopEv_succ]
  exact Set.subset_union_left

lemma law_stopEv_mono {D : Sd → List E → Prop} (hD : MeasPred D) :
    Monotone fun n => law Pr ν P n (stopEv Pr D n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  calc law Pr ν P n (stopEv Pr D n)
      = law Pr ν P (n + 1) (jtail n ⁻¹' (stopEv Pr D n)) := by
        rw [← law_map_jtail Pr ν P n,
          Measure.map_apply (measurable_jtail n) (measurableSet_stopEv Pr hD n)]
    _ ≤ law Pr ν P (n + 1) (stopEv Pr D (n + 1)) := measure_mono (stopEv_subset_succ Pr D n)

/-- **Probability of an event of the stopped run** (unbounded horizon):
`P(τ < ∞ and D holds at τ)`, the nondecreasing limit over the horizons. -/
def probStop (D : Sd → List E → Prop) : ℝ≥0∞ := ⨆ n, law Pr ν P n (stopEv Pr D n)

lemma probStop_le_one (D : Sd → List E → Prop) : probStop Pr ν P D ≤ 1 :=
  iSup_le fun _ => prob_le_one

lemma probStop_ne_top (D : Sd → List E → Prop) : probStop Pr ν P D ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (probStop_le_one Pr ν P D)

lemma le_probStop (D : Sd → List E → Prop) (n : ℕ) :
    law Pr ν P n (stopEv Pr D n) ≤ probStop Pr ν P D :=
  le_iSup (fun n => law Pr ν P n (stopEv Pr D n)) n

lemma probStop_mono {D D' : Sd → List E → Prop} (hDD : ∀ s h, D s h → D' s h) :
    probStop Pr ν P D ≤ probStop Pr ν P D' :=
  iSup_mono fun _ => measure_mono fun p hp => stoppedWith_mono Pr hDD p.1 _ hp

lemma tendsto_probStop {D : Sd → List E → Prop} (hD : MeasPred D) :
    Tendsto (fun n => law Pr ν P n (stopEv Pr D n)) atTop (𝓝 (probStop Pr ν P D)) :=
  tendsto_atTop_iSup (law_stopEv_mono Pr ν P hD)

lemma tendsto_probStop_real {D : Sd → List E → Prop} (hD : MeasPred D) :
    Tendsto (fun n => (law Pr ν P n).real (stopEv Pr D n)) atTop
      (𝓝 (probStop Pr ν P D).toReal) :=
  (ENNReal.tendsto_toReal (probStop_ne_top Pr ν P D)).comp (tendsto_probStop Pr ν P hD)

/-- Mutually exclusive stopped events have total probability at most one. -/
lemma probStop_add_le_one {D D' : Sd → List E → Prop} (hD : MeasPred D) (hD' : MeasPred D')
    (hex : ∀ s h, D s h → D' s h → False) :
    probStop Pr ν P D + probStop Pr ν P D' ≤ 1 := by
  unfold probStop
  rw [ENNReal.iSup_add_iSup_of_monotone (law_stopEv_mono Pr ν P hD) (law_stopEv_mono Pr ν P hD')]
  refine iSup_le fun n => ?_
  have hdisj : Disjoint (stopEv Pr D n) (stopEv Pr D' n) := by
    rw [Set.disjoint_left]
    intro p h1 h2
    exact stoppedWith_false Pr p.1 _
      (stoppedWith_mono Pr (fun s h hh => hex s h hh.1 hh.2) p.1 _
        (stoppedWith_and Pr D D' p.1 _ h1 h2))
  rw [← measure_union hdisj (measurableSet_stopEv Pr hD' n)]
  exact prob_le_one

/-- **Transport inequality for the stopped run, unbounded stopping time** (general observation
laws, randomised procedure, censoring).  For every event of the stopped run ("stopped, and `D`
at the stopping time"),
`kl(P(τ<∞, D), Q(τ<∞, D)) ≤ ∑ᵢ E_P[N_i^obs(τ)] · KL(Pᵢ ‖ Qᵢ)` in `[0, ∞]`; no integrability is
assumed. -/
theorem transport_stopped {D : Sd → List E → Prop} (hD : MeasPred D) :
    bklE (probStop Pr ν P D).toReal (probStop Pr ν Q D).toReal ≤
      ∑ i, expObsInf Pr ν P i * klDiv (P i) (Q i) :=
  transport_tendsto Pr ν P Q (fun n => measurableSet_stopEv Pr hD n)
    (tendsto_probStop_real Pr ν P hD) (tendsto_probStop_real Pr ν Q hD)

/-- `transport_stopped` with all pulls counted:
`kl(P(τ<∞, D), Q(τ<∞, D)) ≤ ∑ᵢ E_P[N_i(τ)] · KL(Pᵢ ‖ Qᵢ)`. -/
theorem transport_stopped_pull {D : Sd → List E → Prop} (hD : MeasPred D) :
    bklE (probStop Pr ν P D).toReal (probStop Pr ν Q D).toReal ≤
      ∑ i, expPullInf Pr ν P i * klDiv (P i) (Q i) :=
  transport_tendsto_pull Pr ν P Q (fun n => measurableSet_stopEv Pr hD n)
    (tendsto_probStop_real Pr ν P hD) (tendsto_probStop_real Pr ν Q hD)

end Stopped

/-! ## E. Two-point laws, the mean bound and mixtures -/

section TwoPoint

/-- The Bernoulli law with parameter `p` on `Bool`. -/
def bernB (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma bernB_true (p : ℝ) : bernB p {true} = ENNReal.ofReal p := by
  simp [bernB]

lemma bernB_false (p : ℝ) : bernB p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernB]

lemma bernB_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (bernB p) := by
  refine ⟨?_⟩
  simp only [bernB, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]
  simp

lemma lintegral_bernB (p : ℝ) (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂(bernB p) = ENNReal.ofReal p * g true + ENNReal.ofReal (1 - p) * g false := by
  simp [bernB, lintegral_add_measure, lintegral_smul_measure]

lemma bernB_one : bernB 1 = Measure.dirac true := by
  simp [bernB]

lemma mul_klFun_div {p q : ℝ} (hq0 : 0 ≤ q) (h : 0 < p → 0 < q) (hp0 : 0 ≤ p) :
    q * klFun (p / q) = p * Real.log (p / q) + q - p := by
  rcases hq0.eq_or_lt with hq | hq
  · have hp : p = 0 := by
      by_contra hne
      have := h (lt_of_le_of_ne hp0 (Ne.symm hne))
      linarith
    simp [← hq, hp]
  · unfold klFun
    field_simp

/-- **KL divergence between two Bernoulli laws** is the extended binary relative entropy. -/
theorem klDiv_bernB {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    klDiv (bernB p) (bernB q) = bklE p q := by
  have := bernB_prob hp0 hp1
  have := bernB_prob hq0 hq1
  by_cases hc : (0 < p → 0 < q) ∧ (p < 1 → q < 1)
  · obtain ⟨c0, c1⟩ := hc
    rw [bklE_of_cond c0 c1]
    set g : Bool → ℝ≥0∞ := fun b =>
      if b then ENNReal.ofReal p / ENNReal.ofReal q
      else ENNReal.ofReal (1 - p) / ENNReal.ofReal (1 - q) with hg
    have hgm : Measurable g := measurable_of_countable g
    have hwd : bernB p = (bernB q).withDensity g := by
      refine Measure.ext_of_singleton fun b => ?_
      rw [withDensity_apply g (measurableSet_singleton b), lintegral_singleton]
      cases b
      · rw [bernB_false, bernB_false]
        simp only [hg, Bool.false_eq_true, ite_false]
        rcases (sub_nonneg.2 hq1).eq_or_lt with h | h
        · have hp : 1 - p = 0 := by
            by_contra hne
            have := c1 (by
              have : 0 ≤ 1 - p := sub_nonneg.2 hp1
              have := lt_of_le_of_ne this (Ne.symm hne)
              linarith)
            linarith
          simp [← h, hp]
        · rw [ENNReal.div_mul_cancel (by simpa using h) ENNReal.ofReal_ne_top]
      · rw [bernB_true, bernB_true]
        simp only [hg, ite_true]
        rcases hq0.eq_or_lt with h | h
        · have hp : p = 0 := by
            by_contra hne
            have := c0 (lt_of_le_of_ne hp0 (Ne.symm hne))
            linarith
          simp [← h, hp]
        · rw [ENNReal.div_mul_cancel (by simpa using h) ENNReal.ofReal_ne_top]
    have hac : bernB p ≪ bernB q := by
      rw [hwd]; exact withDensity_absolutelyContinuous _ _
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have e1 : ∫⁻ b, ENNReal.ofReal (klFun (((bernB p).rnDeriv (bernB q)) b).toReal) ∂(bernB q)
        = ∫⁻ b, ENNReal.ofReal (klFun (g b).toReal) ∂(bernB q) := by
      refine lintegral_congr_ae ?_
      have := Measure.rnDeriv_withDensity (bernB q) hgm
      rw [← hwd] at this
      filter_upwards [this] with b hb
      rw [hb]
    rw [e1, lintegral_bernB]
    have gt : (g true).toReal = p / q := by
      simp only [hg, ite_true]
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0]
    have gf : (g false).toReal = (1 - p) / (1 - q) := by
      simp only [hg, Bool.false_eq_true, ite_false]
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (sub_nonneg.2 hp1),
        ENNReal.toReal_ofReal (sub_nonneg.2 hq1)]
    rw [gt, gf, ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul (sub_nonneg.2 hq1),
      ← ENNReal.ofReal_add (mul_nonneg hq0 (klFun_nonneg (div_nonneg hp0 hq0)))
        (mul_nonneg (sub_nonneg.2 hq1)
          (klFun_nonneg (div_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hq1))))]
    congr 1
    rw [mul_klFun_div hq0 c0 hp0,
      mul_klFun_div (sub_nonneg.2 hq1) (fun h => by linarith [c1 (by linarith)])
        (sub_nonneg.2 hp1)]
    unfold bkl
    ring
  · have hb : bklE p q = ⊤ := by
      unfold bklE; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    rw [hb]
    refine klDiv_of_not_ac fun hac => hc ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hq
      have hqz : q = 0 := le_antisymm (not_lt.1 hq) hq0
      have h1 : bernB q {true} = 0 := by rw [bernB_true, hqz]; simp
      have h2 := hac h1
      rw [bernB_true] at h2
      have := ENNReal.ofReal_eq_zero.1 h2
      linarith
    · by_contra hq
      have hqz : q = 1 := le_antisymm hq1 (not_lt.1 hq)
      have h1 : bernB q {false} = 0 := by rw [bernB_false, hqz]; simp
      have h2 := hac h1
      rw [bernB_false] at h2
      have := ENNReal.ofReal_eq_zero.1 h2
      linarith

variable {α : Type*} [MeasurableSpace α]

/-- **Data processing through a randomised rounding.**  For probability measures `P`, `Q` and a
measurable `f` with values in `[0,1]`, `kl(∫ f dP, ∫ f dQ) ≤ KL(P ‖ Q)`: the binary divergence
between the laws of a `Bernoulli(f(X))` variable.  (Realised with an independent uniform `U` and
the event `{U < f(X)}`.) -/
theorem bklE_integral_le_klDiv (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → ℝ} (hf : Measurable f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    bklE (∫ x, f x ∂P) (∫ x, f x ∂Q) ≤ klDiv P Q := by
  set U : Measure ℝ := volume.restrict (Set.Icc 0 1) with hU
  have : IsProbabilityMeasure U := ⟨by simp [hU]⟩
  set A : Set (α × ℝ) := {z | z.2 < f z.1} with hAdef
  have hA : MeasurableSet A := measurableSet_lt measurable_snd (hf.comp measurable_fst)
  have key : ∀ (R : Measure α) [IsProbabilityMeasure R], (R.prod U).real A = ∫ x, f x ∂R := by
    intro R _
    have h1 : (R.prod U) A = ∫⁻ x, ENNReal.ofReal (f x) ∂R := by
      rw [Measure.prod_apply hA]
      refine lintegral_congr fun x => ?_
      have hs : Prod.mk x ⁻¹' A = Set.Iio (f x) := by
        ext u; simp [hAdef]
      rw [hs, hU, Measure.restrict_apply measurableSet_Iio]
      have hs2 : Set.Iio (f x) ∩ Set.Icc 0 1 = Set.Ico 0 (f x) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [(h01 x).2]⟩
      rw [hs2, Real.volume_Ico, sub_zero]
    rw [Measure.real, h1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (h01 x).1)
      hf.aestronglyMeasurable]
  have hkl : klDiv (P.prod U) (Q.prod U) = klDiv P Q := by
    rw [← Measure.compProd_const, ← Measure.compProd_const]
    exact klDiv_compProd_left P Q (Kernel.const α U)
  rw [← key P, ← key Q, ← hkl]
  exact bklE_le_klDiv _ _ hA

/-- **KL to a mixture.**  For probability measures `P`, `Q`, `R` and `0 < ε < 1`,
`KL(P ‖ (1-ε) Q + ε R) ≤ KL(P ‖ Q) + log(1/(1-ε))`. -/
theorem klDiv_mix_le (P Q R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    klDiv P (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • R) ≤
      klDiv P Q + ENNReal.ofReal (Real.log (1 / (1 - ε))) := by
  set a : Bool → Option Unit := fun b => if b then some () else none with ha_def
  have ha : ∀ o, MeasurableSet {b | a b = o} := fun o => MeasurableSet.of_discrete
  set κP : Kernel Bool α := stepKernel a ha (Kernel.const Bool R) (fun _ => P) with hκP
  set κQ : Kernel Bool α := stepKernel a ha (Kernel.const Bool R) (fun _ => Q) with hκQ
  have hat : a true = some () := by simp [ha_def]
  have haf : a false = none := by simp [ha_def]
  have κPt : κP true = P := stepKernel_some ha _ _ hat
  have κQt : κQ true = Q := stepKernel_some ha _ _ hat
  have κQf : κQ false = R := by
    rw [hκQ, stepKernel_none ha _ _ haf]; rfl
  have := bernB_prob (p := 1 - ε) (by linarith) (by linarith)
  have e1 : ((Measure.dirac true) ⊗ₘ κP).map Prod.snd = P := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
      lintegral_dirac]
    show κP true s = P s
    rw [κPt]
  have e2 : ((bernB (1 - ε)) ⊗ₘ κQ).map Prod.snd
      = ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • R := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
      lintegral_bernB]
    show ENNReal.ofReal (1 - ε) * κQ true s + ENNReal.ofReal (1 - (1 - ε)) * κQ false s = _
    rw [κQt, κQf]
    simp
  calc klDiv P (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • R)
      = klDiv (((Measure.dirac true) ⊗ₘ κP).map Prod.snd)
          (((bernB (1 - ε)) ⊗ₘ κQ).map Prod.snd) := by rw [e1, e2]
    _ ≤ klDiv ((Measure.dirac true) ⊗ₘ κP) ((bernB (1 - ε)) ⊗ₘ κQ) :=
        klDiv_map_le _ _ measurable_snd
    _ = klDiv (Measure.dirac true) (bernB (1 - ε)) +
          klDiv ((Measure.dirac true) ⊗ₘ κP) ((Measure.dirac true) ⊗ₘ κQ) :=
        klDiv_compProd_eq_add _ _ _ _
    _ ≤ ENNReal.ofReal (Real.log (1 / (1 - ε))) + klDiv P Q := by
        refine add_le_add ?_ ?_
        · rw [← bernB_one, klDiv_bernB zero_le_one le_rfl (by linarith) (by linarith),
            bklE_eq_ofReal (by linarith) (by linarith)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          simp [bkl]
        · refine (klDiv_step_le (Measure.dirac true) a ha (Kernel.const Bool R)
            (fun _ => P) (fun _ => Q)).trans ?_
          simp [Set.indicator, hat]
    _ = klDiv P Q + ENNReal.ofReal (Real.log (1 / (1 - ε))) := add_comm _ _

end TwoPoint

/-! ## F. Laws on `[0,1]`: the mean bound and `KL_inf` -/

section Unit01

/-- A probability law on `[0,1]`, as a measure on `ℝ`. -/
structure IsLaw01 (P : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure P
  supp : P (Set.Icc (0 : ℝ) 1)ᶜ = 0

/-- The mean of a law on the real line. -/
def mean (P : Measure ℝ) : ℝ := ∫ x, x ∂P

/-- Truncation to `[0,1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

lemma measurable_clamp01 : Measurable clamp01 :=
  measurable_const.max (measurable_id.min measurable_const)

lemma clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp01_of_mem {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_left h.2, max_eq_right h.1]

variable {P Q : Measure ℝ}

lemma IsLaw01.ae_mem (h : IsLaw01 P) : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.supp] with x hx
  by_contra hn
  exact hx hn

lemma IsLaw01.integrable_id (h : IsLaw01 P) : Integrable (fun x : ℝ => x) P := by
  have := h.prob
  exact Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable h.ae_mem

lemma IsLaw01.mean_eq (h : IsLaw01 P) : mean P = ∫ x, clamp01 x ∂P :=
  integral_congr_ae (h.ae_mem.mono fun _ hx => (clamp01_of_mem hx).symm)

lemma IsLaw01.mean_mem (h : IsLaw01 P) : 0 ≤ mean P ∧ mean P ≤ 1 := by
  have := h.prob
  rw [h.mean_eq]
  refine ⟨integral_nonneg fun x => (clamp01_mem x).1, ?_⟩
  have hi : Integrable clamp01 P :=
    Integrable.of_mem_Icc 0 1 measurable_clamp01.aemeasurable
      (ae_of_all _ fun x => ⟨(clamp01_mem x).1, (clamp01_mem x).2⟩)
  have := integral_mono hi (integrable_const (1 : ℝ)) fun x => (clamp01_mem x).2
  simpa using this

/-- **Mean-based lower bound** for laws on `[0,1]`: `KL(P ‖ Q) ≥ kl(mean P, mean Q)`, by data
processing through the randomised rounding `x ↦ Bernoulli(x)`. -/
theorem bklE_mean_le_klDiv (hP : IsLaw01 P) (hQ : IsLaw01 Q) :
    bklE (mean P) (mean Q) ≤ klDiv P Q := by
  have := hP.prob
  have := hQ.prob
  rw [hP.mean_eq, hQ.mean_eq]
  exact bklE_integral_le_klDiv P Q measurable_clamp01 clamp01_mem

/-- `kl(p, ·)` is nondecreasing to the right of `p`. -/
lemma bklE_mono_right {p q r : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hr1 : r ≤ 1) :
    bklE p q ≤ bklE p r := by
  rcases hr1.eq_or_lt with hr | hr
  · rcases (hpq.trans (hqr.trans hr1)).eq_or_lt with hp | hp
    · have hq : q = 1 := le_antisymm (hqr.trans hr1) (hp ▸ hpq)
      rw [hq, hr]
    · have : bklE p r = ⊤ := by
        unfold bklE
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => by linarith [h.2 hp])]
      rw [this]; exact le_top
  · have hq1 : q < 1 := lt_of_le_of_lt hqr hr
    rw [bklE_of_cond (fun h => lt_of_lt_of_le h hpq) (fun _ => hq1),
      bklE_of_cond (fun h => lt_of_lt_of_le h (hpq.trans hqr)) (fun _ => hr)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp1 : p ≤ 1 := hpq.trans hq1.le
    rcases (hp0.trans hpq).eq_or_lt with hq0 | hq0
    · have hpz : p = 0 := le_antisymm (hq0 ▸ hpq) hp0
      rcases (hq0 ▸ hqr : (0 : ℝ) ≤ r).eq_or_lt with hr0 | hr0
      · rw [← hq0, ← hr0]
      · rw [← hq0, hpz, bkl_self]
        exact bkl_nonneg le_rfl zero_le_one hr0 hr
    · exact bkl_mono_right hp0 hp1 hq0 hq1 (lt_of_lt_of_le hq0 hqr) hr
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

/-- `kl(p, ·)` is nonincreasing to the left of `p`. -/
lemma bklE_anti_left {p q r : ℝ} (hq0 : 0 ≤ q) (hqr : q ≤ r) (hrp : r ≤ p) (hp1 : p ≤ 1) :
    bklE p r ≤ bklE p q := by
  rw [← bklE_compl p r, ← bklE_compl p q]
  exact bklE_mono_right (by linarith) (by linarith) (by linarith) (by linarith)

/-! ### `KL_inf` -/

/-- `KL_inf⁺(P, x) = inf { KL(P ‖ Q) : Q a law on [0,1] with mean ≥ x }`. -/
def KinfUp (P : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure ℝ) (_ : IsLaw01 Q) (_ : x ≤ mean Q), klDiv P Q

/-- `inf { KL(P ‖ Q) : Q a law on [0,1] with mean > x }` (strict version of `KinfUp`). -/
def KinfUpS (P : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure ℝ) (_ : IsLaw01 Q) (_ : x < mean Q), klDiv P Q

/-- `KL_inf⁻(P, x) = inf { KL(P ‖ Q) : Q a law on [0,1] with mean ≤ x }`. -/
def KinfDown (P : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure ℝ) (_ : IsLaw01 Q) (_ : mean Q ≤ x), klDiv P Q

/-- `inf { KL(P ‖ Q) : Q a law on [0,1] with mean < x }` (strict version of `KinfDown`). -/
def KinfDownS (P : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure ℝ) (_ : IsLaw01 Q) (_ : mean Q < x), klDiv P Q

variable {x y : ℝ}

lemma KinfUp_le (hQ : IsLaw01 Q) (h : x ≤ mean Q) : KinfUp P x ≤ klDiv P Q :=
  iInf_le_of_le Q (iInf_le_of_le hQ (iInf_le _ h))

lemma KinfUpS_le (hQ : IsLaw01 Q) (h : x < mean Q) : KinfUpS P x ≤ klDiv P Q :=
  iInf_le_of_le Q (iInf_le_of_le hQ (iInf_le _ h))

lemma KinfDown_le (hQ : IsLaw01 Q) (h : mean Q ≤ x) : KinfDown P x ≤ klDiv P Q :=
  iInf_le_of_le Q (iInf_le_of_le hQ (iInf_le _ h))

lemma KinfDownS_le (hQ : IsLaw01 Q) (h : mean Q < x) : KinfDownS P x ≤ klDiv P Q :=
  iInf_le_of_le Q (iInf_le_of_le hQ (iInf_le _ h))

lemma le_KinfUp {c : ℝ≥0∞} (h : ∀ Q, IsLaw01 Q → x ≤ mean Q → c ≤ klDiv P Q) :
    c ≤ KinfUp P x :=
  le_iInf fun Q => le_iInf fun hQ => le_iInf fun hx => h Q hQ hx

lemma le_KinfUpS {c : ℝ≥0∞} (h : ∀ Q, IsLaw01 Q → x < mean Q → c ≤ klDiv P Q) :
    c ≤ KinfUpS P x :=
  le_iInf fun Q => le_iInf fun hQ => le_iInf fun hx => h Q hQ hx

lemma le_KinfDown {c : ℝ≥0∞} (h : ∀ Q, IsLaw01 Q → mean Q ≤ x → c ≤ klDiv P Q) :
    c ≤ KinfDown P x :=
  le_iInf fun Q => le_iInf fun hQ => le_iInf fun hx => h Q hQ hx

lemma le_KinfDownS {c : ℝ≥0∞} (h : ∀ Q, IsLaw01 Q → mean Q < x → c ≤ klDiv P Q) :
    c ≤ KinfDownS P x :=
  le_iInf fun Q => le_iInf fun hQ => le_iInf fun hx => h Q hQ hx

/-- `KL_inf⁺(P, x) = 0` for `x ≤ mean P`. -/
theorem KinfUp_eq_zero (hP : IsLaw01 P) (h : x ≤ mean P) : KinfUp P x = 0 := by
  have := hP.prob
  exact le_antisymm ((KinfUp_le hP h).trans (klDiv_self P).le) bot_le

theorem KinfUpS_eq_zero (hP : IsLaw01 P) (h : x < mean P) : KinfUpS P x = 0 := by
  have := hP.prob
  exact le_antisymm ((KinfUpS_le hP h).trans (klDiv_self P).le) bot_le

/-- `KL_inf⁻(P, x) = 0` for `x ≥ mean P`. -/
theorem KinfDown_eq_zero (hP : IsLaw01 P) (h : mean P ≤ x) : KinfDown P x = 0 := by
  have := hP.prob
  exact le_antisymm ((KinfDown_le hP h).trans (klDiv_self P).le) bot_le

theorem KinfDownS_eq_zero (hP : IsLaw01 P) (h : mean P < x) : KinfDownS P x = 0 := by
  have := hP.prob
  exact le_antisymm ((KinfDownS_le hP h).trans (klDiv_self P).le) bot_le

/-- `KL_inf⁺(P, ·)` is nondecreasing. -/
theorem KinfUp_mono (P : Measure ℝ) (h : x ≤ y) : KinfUp P x ≤ KinfUp P y :=
  le_KinfUp fun _ hQ hy => KinfUp_le hQ (h.trans hy)

theorem KinfUpS_mono (P : Measure ℝ) (h : x ≤ y) : KinfUpS P x ≤ KinfUpS P y :=
  le_KinfUpS fun _ hQ hy => KinfUpS_le hQ (lt_of_le_of_lt h hy)

/-- `KL_inf⁻(P, ·)` is nonincreasing. -/
theorem KinfDown_anti (P : Measure ℝ) (h : x ≤ y) : KinfDown P y ≤ KinfDown P x :=
  le_KinfDown fun _ hQ hx => KinfDown_le hQ (hx.trans h)

theorem KinfDownS_anti (P : Measure ℝ) (h : x ≤ y) : KinfDownS P y ≤ KinfDownS P x :=
  le_KinfDownS fun _ hQ hx => KinfDownS_le hQ (lt_of_lt_of_le hx h)

theorem KinfUp_le_KinfUpS (P : Measure ℝ) (x : ℝ) : KinfUp P x ≤ KinfUpS P x :=
  le_KinfUpS fun _ hQ hx => KinfUp_le hQ hx.le

theorem KinfUpS_le_KinfUp_of_lt (P : Measure ℝ) (h : x < y) : KinfUpS P x ≤ KinfUp P y :=
  le_KinfUp fun _ hQ hy => KinfUpS_le hQ (lt_of_lt_of_le h hy)

theorem KinfDown_le_KinfDownS (P : Measure ℝ) (x : ℝ) : KinfDown P x ≤ KinfDownS P x :=
  le_KinfDownS fun _ hQ hx => KinfDown_le hQ hx.le

theorem KinfDownS_le_KinfDown_of_lt (P : Measure ℝ) (h : y < x) : KinfDownS P x ≤ KinfDown P y :=
  le_KinfDown fun _ hQ hy => KinfDownS_le hQ (lt_of_le_of_lt hy h)

/-- **One-sided Bernoulli bound**: `KL_inf⁺(P, x) ≥ kl(mean P, x)` for `x ≥ mean P`.  (For
`x < mean P` the left side is `0`, `KinfUp_eq_zero`: the bound is one-sided.) -/
theorem bklE_le_KinfUp (hP : IsLaw01 P) (h : mean P ≤ x) : bklE (mean P) x ≤ KinfUp P x :=
  le_KinfUp fun _ hQ hx =>
    (bklE_mono_right hP.mean_mem.1 h hx hQ.mean_mem.2).trans (bklE_mean_le_klDiv hP hQ)

theorem bklE_le_KinfUpS (hP : IsLaw01 P) (h : mean P ≤ x) : bklE (mean P) x ≤ KinfUpS P x :=
  (bklE_le_KinfUp hP h).trans (KinfUp_le_KinfUpS P x)

/-- **One-sided Bernoulli bound, lower side**: `KL_inf⁻(P, x) ≥ kl(mean P, x)` for
`x ≤ mean P`. -/
theorem bklE_le_KinfDown (hP : IsLaw01 P) (h : x ≤ mean P) : bklE (mean P) x ≤ KinfDown P x :=
  le_KinfDown fun _ hQ hx =>
    (bklE_anti_left hQ.mean_mem.1 hx h hP.mean_mem.2).trans (bklE_mean_le_klDiv hP hQ)

theorem bklE_le_KinfDownS (hP : IsLaw01 P) (h : x ≤ mean P) :
    bklE (mean P) x ≤ KinfDownS P x :=
  (bklE_le_KinfDown hP h).trans (KinfDown_le_KinfDownS P x)

/-! ### Bernoulli laws on `[0,1]` -/

/-- The Bernoulli law with parameter `p`, as a law on `{0, 1} ⊆ ℝ`. -/
def bern01 (p : ℝ) : Measure ℝ := (bernB p).map fun b => if b then (1 : ℝ) else 0

lemma measurable_boolToReal : Measurable fun b : Bool => if b then (1 : ℝ) else 0 :=
  measurable_of_countable _

lemma isLaw01_bern01 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsLaw01 (bern01 p) := by
  have := bernB_prob h0 h1
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_boolToReal.aemeasurable).2
    inferInstance, ?_⟩
  unfold bern01
  rw [Measure.map_apply measurable_boolToReal measurableSet_Icc.compl]
  have : (fun b : Bool => if b then (1 : ℝ) else 0) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext b; cases b <;> simp
  rw [this]; simp

lemma mean_bern01 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : mean (bern01 p) = p := by
  have := bernB_prob h0 h1
  unfold mean bern01
  rw [integral_map measurable_boolToReal.aemeasurable (f := fun x : ℝ => x)
    measurable_id.aestronglyMeasurable]
  unfold bernB
  have f1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
  have f2 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
  rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal h0]

/-- KL divergence between Bernoulli laws on `[0,1]`. -/
theorem klDiv_bern01 {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    klDiv (bern01 p) (bern01 q) = bklE p q := by
  have := bernB_prob hp0 hp1
  have := bernB_prob hq0 hq1
  refine le_antisymm ((klDiv_map_le _ _ measurable_boolToReal).trans_eq
    (klDiv_bernB hp0 hp1 hq0 hq1)) ?_
  have h := bklE_mean_le_klDiv (isLaw01_bern01 hp0 hp1) (isLaw01_bern01 hq0 hq1)
  rwa [mean_bern01 hp0 hp1, mean_bern01 hq0 hq1] at h

/-- **`KL_inf⁺` of a Bernoulli law is the binary relative entropy**:
`KL_inf⁺(Bernoulli(p), x) = kl(p, x)` for `p ≤ x ≤ 1`. -/
theorem KinfUp_bern01 {p : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x) (hx1 : x ≤ 1) :
    KinfUp (bern01 p) x = bklE p x := by
  have hp1 : p ≤ 1 := hpx.trans hx1
  have hx0 : 0 ≤ x := hp0.trans hpx
  refine le_antisymm ?_ ?_
  · refine (KinfUp_le (isLaw01_bern01 hx0 hx1) (by rw [mean_bern01 hx0 hx1])).trans_eq
      (klDiv_bern01 hp0 hp1 hx0 hx1)
  · have h := bklE_le_KinfUp (isLaw01_bern01 hp0 hp1) (x := x) (by rw [mean_bern01 hp0 hp1]; exact hpx)
    rwa [mean_bern01 hp0 hp1] at h

/-- `KL_inf⁻(Bernoulli(p), x) = kl(p, x)` for `0 ≤ x ≤ p`. -/
theorem KinfDown_bern01 {p : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (hp1 : p ≤ 1) :
    KinfDown (bern01 p) x = bklE p x := by
  have hp0 : 0 ≤ p := hx0.trans hxp
  have hx1 : x ≤ 1 := hxp.trans hp1
  refine le_antisymm ?_ ?_
  · refine (KinfDown_le (isLaw01_bern01 hx0 hx1) (by rw [mean_bern01 hx0 hx1])).trans_eq
      (klDiv_bern01 hp0 hp1 hx0 hx1)
  · have h := bklE_le_KinfDown (isLaw01_bern01 hp0 hp1) (x := x)
      (by rw [mean_bern01 hp0 hp1]; exact hxp)
    rwa [mean_bern01 hp0 hp1] at h

/-! ### Strict versus non-strict alternatives: the limit `η ↓ 0` -/

lemma isLaw01_dirac {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : IsLaw01 (Measure.dirac c) :=
  ⟨inferInstance, by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hc]⟩

lemma isLaw01_mix (hQ : IsLaw01 Q) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    IsLaw01 (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Measure.dirac c) := by
  have := hQ.prob
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hε1) hε0]
    simp
  · simp only [add_apply, smul_apply, hQ.supp, (isLaw01_dirac hc).supp, smul_eq_mul, mul_zero,
      add_zero]

lemma mean_mix (hQ : IsLaw01 Q) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    mean (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Measure.dirac c)
      = (1 - ε) * mean Q + ε * c := by
  unfold mean
  rw [integral_add_measure (hQ.integrable_id.smul_measure ENNReal.ofReal_ne_top)
    ((isLaw01_dirac hc).integrable_id.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac]
  simp [ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (sub_nonneg.2 hε1)]

/-- For every `δ > 0`, mixing `Q` with a point mass costs at most `δ` in divergence, for a
suitable positive mixing weight. -/
lemma exists_mix_le (hP : IsProbabilityMeasure P) (hQ : IsLaw01 Q) (c : ℝ) {δ : ℝ≥0}
    (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      klDiv P (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Measure.dirac c) ≤
        klDiv P Q + δ := by
  have := hQ.prob
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have he0 : 0 < Real.exp (-(δ : ℝ)) := Real.exp_pos _
  have he1 : Real.exp (-(δ : ℝ)) < 1 := by
    simpa using Real.exp_lt_exp.2 (show -(δ : ℝ) < 0 by linarith)
  refine ⟨1 - Real.exp (-(δ : ℝ)), by linarith, by linarith, ?_⟩
  refine (klDiv_mix_le P Q (Measure.dirac c) (by linarith) (by linarith)).trans_eq ?_
  congr 1
  rw [sub_sub_cancel, one_div, ← Real.exp_neg, neg_neg, Real.log_exp, ENNReal.ofReal_coe_nnreal]

/-- **Strict and non-strict alternatives give the same `KL_inf⁺`** below the top of the range:
for `x < 1`, `inf { KL(P‖Q) : mean Q > x } = inf { KL(P‖Q) : mean Q ≥ x }`. -/
theorem KinfUpS_eq_KinfUp (hP : IsProbabilityMeasure P) (hx : x < 1) :
    KinfUpS P x = KinfUp P x := by
  refine le_antisymm (le_KinfUp fun Q hQ hxQ => ?_) (KinfUp_le_KinfUpS P x)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨ε, hε0, hε1, hle⟩ := exists_mix_le hP hQ 1 hδ
  refine (KinfUpS_le (isLaw01_mix hQ ⟨zero_le_one, le_rfl⟩ hε0.le hε1.le) ?_).trans hle
  rw [mean_mix hQ ⟨zero_le_one, le_rfl⟩ hε0.le hε1.le]
  nlinarith [mul_nonneg (sub_nonneg.2 hε1.le) (sub_nonneg.2 hxQ), mul_pos hε0 (sub_pos.2 hx)]

/-- For `x > 0`, `inf { KL(P‖Q) : mean Q < x } = inf { KL(P‖Q) : mean Q ≤ x }`. -/
theorem KinfDownS_eq_KinfDown (hP : IsProbabilityMeasure P) (hx : 0 < x) :
    KinfDownS P x = KinfDown P x := by
  refine le_antisymm (le_KinfDown fun Q hQ hxQ => ?_) (KinfDown_le_KinfDownS P x)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨ε, hε0, hε1, hle⟩ := exists_mix_le hP hQ 0 hδ
  refine (KinfDownS_le (isLaw01_mix hQ ⟨le_rfl, zero_le_one⟩ hε0.le hε1.le) ?_).trans hle
  rw [mean_mix hQ ⟨le_rfl, zero_le_one⟩ hε0.le hε1.le]
  nlinarith [mul_nonneg (sub_nonneg.2 hε1.le) (sub_nonneg.2 hxQ), mul_pos hε0 hx]

/-- **Right-continuity of `KL_inf⁺(P, ·)`** (the limit `η ↓ 0` of the alternatives
"mean `≥ x + η`"): for `x < 1`, `KL_inf⁺(P, x) = inf_{η > 0} KL_inf⁺(P, x + η)`. -/
theorem KinfUp_eq_iInf_add (hP : IsProbabilityMeasure P) (hx : x < 1) :
    KinfUp P x = ⨅ (η : ℝ) (_ : 0 < η), KinfUp P (x + η) := by
  refine le_antisymm (le_iInf fun η => le_iInf fun hη => KinfUp_mono P (by linarith)) ?_
  rw [← KinfUpS_eq_KinfUp hP hx]
  exact le_KinfUpS fun Q hQ hxQ =>
    iInf_le_of_le (mean Q - x) (iInf_le_of_le (sub_pos.2 hxQ) (KinfUp_le hQ (by linarith)))

/-- **Left-continuity of `KL_inf⁻(P, ·)`**: for `x > 0`,
`KL_inf⁻(P, x) = inf_{η > 0} KL_inf⁻(P, x - η)`. -/
theorem KinfDown_eq_iInf_sub (hP : IsProbabilityMeasure P) (hx : 0 < x) :
    KinfDown P x = ⨅ (η : ℝ) (_ : 0 < η), KinfDown P (x - η) := by
  refine le_antisymm (le_iInf fun η => le_iInf fun hη => KinfDown_anti P (by linarith)) ?_
  rw [← KinfDownS_eq_KinfDown hP hx]
  exact le_KinfDownS fun Q hQ hxQ =>
    iInf_le_of_le (x - mean Q) (iInf_le_of_le (sub_pos.2 hxQ) (KinfDown_le hQ (by linarith)))

end Unit01

/-! ## G. The repository's Gaussian and Bernoulli samplers as procedures -/

section Embeddings

variable {Sd : Type*} [MeasurableSpace Sd]

section Gauss

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]

/-- The Gaussian arm laws `N(μ_x, v_x)` of `GaussStopped` / `RandG`. -/
def gaussArm (μ v : X → ℝ) (x : X) : Measure ℝ := gaussianReal (μ x) (v x).toNNReal

instance (μ v : X → ℝ) (x : X) : IsProbabilityMeasure (gaussArm μ v x) := by
  unfold gaussArm; infer_instance

/-- A randomised Gaussian sampler of the repository (`RandG.RGSampler`) as a procedure: same
`next` and `stop`, no censoring, standard Gaussian padding after halting. -/
def ofRGSampler (R : RandG.RGSampler X Sd) : Proc X ℝ Sd where
  next := fun s h => (R.run s).next h
  stop := fun s h => (R.run s).stop h
  cens := fun _ _ => false
  free := fun _ => Kernel.const _ (gaussianReal 0 1)
  free_markov := fun _ => inferInstance
  meas_next := fun k i => R.meas_next k (measurableSet_singleton i)
  meas_stop := fun k => R.meas_stop k (measurableSet_singleton true)
  meas_cens := fun _ => by simp

/-- A deterministic Gaussian sampler (`GaussStopped.GSampler`) as a procedure with trivial
seed. -/
def ofGSampler (S : GaussStopped.GSampler X) : Proc X ℝ Unit :=
  ofRGSampler (RandG.RGSampler.const S)

lemma halted_ofRGSampler (R : RandG.RGSampler X Sd) (s : Sd) :
    ∀ h : List ℝ, halted (ofRGSampler R) s h = GaussStopped.halted (R.run s) h
  | [] => rfl
  | y :: h => by
    rw [halted, GaussStopped.halted, halted_ofRGSampler R s h]
    rfl

lemma cntPull_ofRGSampler (R : RandG.RGSampler X Sd) (x : X) (s : Sd) :
    ∀ h : List ℝ, cntPull (ofRGSampler R) x s h = GaussStopped.cnt (R.run s) x h
  | [] => rfl
  | y :: h => by
    classical
    rw [cntPull, GaussStopped.cnt, cntPull_ofRGSampler R x s h, halted_ofRGSampler R s h]
    congr 1

lemma kern_ofRGSampler (R : RandG.RGSampler X Sd) (μ v : X → ℝ) (n : ℕ) (s : Sd)
    (y : Fin n → ℝ) :
    kern (ofRGSampler R) (gaussArm μ v) n (s, y) =
      GaussStopped.stepM (R.run s) μ v (List.ofFn y) := by
  unfold kern GaussStopped.stepM
  by_cases h : GaussStopped.halted (R.run s) (List.ofFn y) = true
  · have hh : halted (ofRGSampler R) s (List.ofFn y) = true := by
      rw [halted_ofRGSampler]; exact h
    have ha : act (ofRGSampler R) n (s, y) = none := by
      show (if halted (ofRGSampler R) s (List.ofFn y) = true ∨
        (ofRGSampler R).cens s (List.ofFn y) = true then none
        else some ((ofRGSampler R).next s (List.ofFn y))) = _
      rw [hh]; simp
    rw [stepKernel_none _ _ _ ha, ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · have hh : halted (ofRGSampler R) s (List.ofFn y) = false := by
      rw [halted_ofRGSampler]; simpa using h
    have ha : act (ofRGSampler R) n (s, y) = some ((R.run s).next (List.ofFn y)) := by
      show (if halted (ofRGSampler R) s (List.ofFn y) = true ∨
        (ofRGSampler R).cens s (List.ofFn y) = true then none
        else some ((ofRGSampler R).next s (List.ofFn y))) = _
      rw [hh]; simp [ofRGSampler]
    rw [stepKernel_some _ _ _ ha, ite_eq_right_of_eq_false _ _ (eq_false h)]
    rfl

variable (ν : Measure Sd) [IsProbabilityMeasure ν]

/-- **Correspondence with the repository's Gaussian model.**  The transcript law of the embedded
sampler disintegrates over the seed into the laws `GaussStopped.law` of the deterministic
samplers `R.run s`. -/
theorem lintegral_law_ofRGSampler (R : RandG.RGSampler X Sd) (μ v : X → ℝ) :
    ∀ (n : ℕ) (F : Sd × (Fin n → ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ p, F p ∂(law (ofRGSampler R) ν (gaussArm μ v) n) =
        ∫⁻ s, ∫⁻ y, F (s, y) ∂(GaussStopped.law (R.run s) μ v n) ∂ν
  | 0, F, hF => by
    rw [law_zero, lintegral_map hF
      (show Measurable fun s : Sd => (s, (Fin.elim0 : Fin 0 → ℝ)) from
        measurable_id.prodMk measurable_const)]
    refine lintegral_congr fun s => ?_
    have : GaussStopped.law (R.run s) μ v 0 = Measure.dirac (fun _ => 0) := rfl
    rw [this, lintegral_dirac' _ (f := fun y => F (s, y)) (hF.comp measurable_prodMk_left)]
    congr 2
    exact Subsingleton.elim _ _
  | n + 1, F, hF => by
    rw [lintegral_law_succ _ _ _ n hF]
    have hG : Measurable fun x : Sd × (Fin n → ℝ) =>
        ∫⁻ t, F (jcons n (x, t)) ∂(kern (ofRGSampler R) (gaussArm μ v) n x) :=
      Measurable.lintegral_kernel_prod_right' (f := fun q => F (jcons n q))
        (hF.comp (measurable_jcons n))
    rw [lintegral_law_ofRGSampler R μ v n _ hG]
    refine lintegral_congr fun s => ?_
    rw [GaussStopped.lintegral_law_succ (R.run s) μ v n (F := fun y => F (s, y))
      (hF.comp measurable_prodMk_left)]
    refine lintegral_congr fun y => ?_
    rw [kern_ofRGSampler]
    rfl

/-- The law of the embedded sampler on a measurable event is the seed-average of
`GaussStopped.law`. -/
theorem law_ofRGSampler_apply (R : RandG.RGSampler X Sd) (μ v : X → ℝ) (n : ℕ)
    {A : Set (Sd × (Fin n → ℝ))} (hA : MeasurableSet A) :
    law (ofRGSampler R) ν (gaussArm μ v) n A =
      ∫⁻ s, GaussStopped.law (R.run s) μ v n {y | (s, y) ∈ A} ∂ν := by
  rw [← lintegral_indicator_one hA,
    lintegral_law_ofRGSampler ν R μ v n _ (measurable_one.indicator hA)]
  refine lintegral_congr fun s => ?_
  have : ∀ y, A.indicator (1 : Sd × (Fin n → ℝ) → ℝ≥0∞) (s, y) =
      ({y | (s, y) ∈ A} : Set (Fin n → ℝ)).indicator 1 y := by
    intro y
    by_cases hy : (s, y) ∈ A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y | (s, y) ∈ A} from hy)]
      rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y | (s, y) ∈ A} from hy)]
  simp_rw [this]
  exact lintegral_indicator_one (measurable_prodMk_left hA)

/-- **`RandG.rlaw` is the law of the embedded procedure**: the probabilities of the repository's
randomised Gaussian model are those of `GenKL.law`. -/
theorem rlaw_eq_law (R : RandG.RGSampler X Sd) (μ v : X → ℝ) (n : ℕ)
    {A : Set (Sd × (Fin n → ℝ))} (hA : MeasurableSet A) :
    RandG.rlaw ν R μ v n A = (law (ofRGSampler R) ν (gaussArm μ v) n).real A := by
  unfold RandG.rlaw
  rw [Measure.real, law_ofRGSampler_apply ν R μ v n hA]
  refine integral_toReal ?_ (ae_of_all _ fun s => measure_lt_top _ _)
  have : (fun s => GaussStopped.law (R.run s) μ v n {y | (s, y) ∈ A}) =
      fun s => ENNReal.ofReal ((GaussStopped.law (R.run s) μ v n).real {y | (s, y) ∈ A}) := by
    funext s
    rw [ofReal_measureReal]
  rw [this]
  exact (RandG.measurable_law_real R μ v n hA).ennreal_ofReal.aemeasurable

/-- The expected counts of the embedded procedure are the seed-averages of the expected counts
`∫ cnt d(GaussStopped.law)` of the repository's model. -/
theorem expPull_ofRGSampler (R : RandG.RGSampler X Sd) (μ v : X → ℝ) (n : ℕ) (x : X) :
    expPull (ofRGSampler R) ν (gaussArm μ v) n x =
      ∫⁻ s, ∫⁻ y, (GaussStopped.cnt (R.run s) x (List.ofFn y) : ℝ≥0∞)
        ∂(GaussStopped.law (R.run s) μ v n) ∂ν := by
  rw [← lintegral_cntPull]
  have hm : Measurable fun p : Sd × (Fin n → ℝ) =>
      (cntPull (ofRGSampler R) x p.1 (List.ofFn p.2) : ℝ≥0∞) :=
    (lintegral_count (ofRGSampler R) ν (gaussArm μ v)
      (fun n => pullSet (ofRGSampler R) n x)
      (fun n => measurableSet_pullSet (ofRGSampler R) n x)
      (fun n p => (cntPull (ofRGSampler R) x p.1 (List.ofFn p.2) : ℝ≥0∞))
      (fun p => by simp [cntPull]) (fun n p => cntPull_step (ofRGSampler R) x n p) n).1
  rw [lintegral_law_ofRGSampler ν R μ v n _ hm]
  simp_rw [cntPull_ofRGSampler]

end Gauss

section Bernoulli

variable {Z : Type*} [Fintype Z]

/-- The Bernoulli arm laws on `Bool` with means `μ`. -/
def bernArm (μ : Z → ℝ) (z : Z) : Measure Bool := bernB (μ z)

lemma measurableSet_fin_bool {k : ℕ} {T : List Bool → Sd → Prop}
    (hT : ∀ l, MeasurableSet {s | T l s}) :
    MeasurableSet {p : Sd × (Fin k → Bool) | T (List.ofFn p.2) p.1} := by
  have : {p : Sd × (Fin k → Bool) | T (List.ofFn p.2) p.1} =
      ⋃ y : Fin k → Bool, {s | T (List.ofFn y) s} ×ˢ {y} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨p.2, h, rfl⟩
    · rintro ⟨y, h, rfl⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun y => (hT _).prod (measurableSet_singleton y)

/-- A randomised Bernoulli sampler of the repository (`Rand.RSampler`) as a procedure on `Bool`
observations: same `next` and `stop`, no censoring, the transcript padded with `true` after
halting.  With the arm laws `bernArm μ`, the transition probabilities of the procedure are the
weights `Stopped.bern (μ (next h)) b` of `Stopped.lik`. -/
def ofRSampler (R : Rand.RSampler Z Sd) : Proc Z Bool Sd where
  next := fun s h => (R.run s).next h
  stop := fun s h => (R.run s).stop h
  cens := fun _ _ => false
  free := fun _ => Kernel.const _ (Measure.dirac true)
  free_markov := fun _ => inferInstance
  meas_next := fun _ i =>
    measurableSet_fin_bool (T := fun l s => (R.run s).next l = i) fun l => R.meas_next l i
  meas_stop := fun _ =>
    measurableSet_fin_bool (T := fun l s => (R.run s).stop l = true) fun l => R.meas_stop l
  meas_cens := fun _ => by simp

/-- One-step transition probability of the embedded Bernoulli sampler before halting: the
likelihood factor of `Stopped.lik`. -/
lemma kern_ofRSampler (R : Rand.RSampler Z Sd) (μ : Z → ℝ) (n : ℕ)
    (s : Sd) (y : Fin n → Bool) (hh : halted (ofRSampler R) s (List.ofFn y) = false) (b : Bool) :
    kern (ofRSampler R) (bernArm μ) n (s, y) {b} =
      ENNReal.ofReal (Stopped.bern (μ ((R.run s).next (List.ofFn y))) b) := by
  have ha : act (ofRSampler R) n (s, y) = some ((R.run s).next (List.ofFn y)) := by
    show (if halted (ofRSampler R) s (List.ofFn y) = true ∨
      (ofRSampler R).cens s (List.ofFn y) = true then none
      else some ((ofRSampler R).next s (List.ofFn y))) = _
    rw [hh]; simp [ofRSampler]
  unfold kern
  rw [stepKernel_some _ _ _ ha]
  cases b
  · simp [bernArm, bernB_false]
  · simp [bernArm, bernB_true]

end Bernoulli

end Embeddings

/-! ## H. Convenience forms for `δ`-correct procedures -/

section Delta

/-- `kl(·, q)` is nondecreasing to the right of `q`. -/
lemma bklE_mono_left {q p r : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hpr : p ≤ r) (hr1 : r ≤ 1) :
    bklE p q ≤ bklE r q := by
  rcases hq0.eq_or_lt with hq | hq
  · rcases (hq ▸ hqp : (0 : ℝ) ≤ p).eq_or_lt with hp | hp
    · have : bklE p q = 0 := by
        rw [← hq, ← hp, bklE_of_cond (fun h => h) (fun h => h), bkl_self]
        simp
      rw [this]; exact bot_le
    · have : bklE r q = ⊤ := by
        unfold bklE
        rw [ite_eq_right_of_eq_false _ _
          (eq_false fun h => by linarith [h.1 (lt_of_lt_of_le hp hpr)])]
      rw [this]; exact le_top
  · rcases (hpr.trans hr1).eq_or_lt with hp | hp
    · have hr : r = 1 := le_antisymm hr1 (hp ▸ hpr)
      rw [hp, hr]
    · have hq1 : q < 1 := lt_of_le_of_lt hqp hp
      rw [bklE_eq_ofReal hq hq1, bklE_eq_ofReal hq hq1]
      exact ENNReal.ofReal_le_ofReal (bkl_mono_left hq hqp hp hpr hr1)

/-- The usual two-sided reduction: if `p ≥ 1 - δ` and `q ≤ δ` with `δ < 1/2`, then
`kl(1 - δ, δ) ≤ kl(p, q)`. -/
theorem ofReal_bkl_delta_le {δ p q : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hp : 1 - δ ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ δ) : ENNReal.ofReal (bkl (1 - δ) δ) ≤ bklE p q :=
  calc ENNReal.ofReal (bkl (1 - δ) δ) = bklE (1 - δ) δ :=
        (bklE_eq_ofReal hδ0 (by linarith)).symm
    _ ≤ bklE (1 - δ) q := bklE_anti_left hq0 hq (by linarith) (by linarith)
    _ ≤ bklE p q := bklE_mono_left hq0 (by linarith) hp hp1

variable {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E] {Sd : Type*} [MeasurableSpace Sd]
  (Pr : Proc ι E Sd) (ν : Measure Sd) [IsProbabilityMeasure ν]
  (P Q : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

/-- **`δ`-correct form of the stopped transport inequality.**  If an event of the stopped run
has probability at least `1 - δ` under `P` and at most `δ` under `Q` (`δ < 1/2`), then
`kl(1 - δ, δ) ≤ ∑ᵢ E_P[N_i^obs(τ)] · KL(Pᵢ ‖ Qᵢ)`. -/
theorem transport_stopped_delta {D : Sd → List E → Prop} (hD : MeasPred D) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hP : 1 - δ ≤ (probStop Pr ν P D).toReal)
    (hQ : (probStop Pr ν Q D).toReal ≤ δ) :
    ENNReal.ofReal (bkl (1 - δ) δ) ≤ ∑ i, expObsInf Pr ν P i * klDiv (P i) (Q i) := by
  have h1 : (probStop Pr ν P D).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (probStop_le_one Pr ν P D)
    simpa using this
  exact (ofReal_bkl_delta_le hδ0 hδ hP h1 ENNReal.toReal_nonneg hQ).trans
    (transport_stopped Pr ν P Q hD)

/-- If the alternative `Q` differs from `P` on the single arm `i`, the information sum reduces
to the term of that arm. -/
lemma sum_klDiv_eq_single (N : ι → ℝ≥0∞) (i : ι) (h : ∀ j, j ≠ i → Q j = P j) :
    ∑ j, N j * klDiv (P j) (Q j) = N i * klDiv (P i) (Q i) := by
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (fun hi => absurd (mem_univ i) hi)
  rw [h j hj, klDiv_self]
  simp

end Delta

end

end JointRootCert.GenKL
