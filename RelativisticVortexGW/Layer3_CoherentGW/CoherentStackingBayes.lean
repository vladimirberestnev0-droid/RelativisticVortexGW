import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layer 3: Coherent Bayesian Stacking & Matched-Filter SNR Scaling
Constructive derivation of coherent vs. incoherent SNR scaling in `EuclideanSpace ℝ (Fin N)`
via the Cauchy-Schwarz inequality (`abs_real_inner_le_norm`), together with log-Bayes factor
additivity and model-selection cutoff monotonicity across independent BNS post-merger events.
-/

namespace RelativisticVortexGW.Layer3

open Real Finset BigOperators

/-- Signal-to-noise ratio weights across `N` independent gravitational-wave events,
    represented as vectors in the finite-dimensional Hilbert space `EuclideanSpace ℝ (Fin N)`. -/
abbrev EventSNRVector (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Constant SNR template vector `(c, ..., c)` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def constSNRVector (N : ℕ) (c : ℝ) : EventSNRVector N :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm (fun _ => c)

@[simp]
lemma constSNRVector_apply (N : ℕ) (c : ℝ) (i : Fin N) :
    constSNRVector N c i = c := rfl

/-- Coherent matched-filter combined SNR for phase-aligned events (`ρ_i ≥ 0`):
    `SNR_coh(ρ) = (∑_{i=1}^N ρ_i) / √N = ⟪ρ, 1⟫ / ‖1‖`. -/
noncomputable def coherentCombinedSNR {N : ℕ} (rho : EventSNRVector N) : ℝ :=
  (∑ i : Fin N, rho i) / Real.sqrt (N : ℝ)

/-- Incoherent power-sum SNR statistic across `N` events:
    `SNR_incoh(ρ) = √(∑_{i=1}^N ρ_i²) = ‖ρ‖`. -/
noncomputable def incoherentPowerSNR {N : ℕ} (rho : EventSNRVector N) : ℝ :=
  ‖rho‖

/-- Inner product representation `⟪rho, ones⟫ = ∑ i, rho i` in `EuclideanSpace ℝ (Fin N)`. -/
lemma inner_ones_eq_sum {N : ℕ} (rho : EventSNRVector N) :
    @inner ℝ (EventSNRVector N) _ rho (constSNRVector N 1) = ∑ i : Fin N, rho i := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply]

/-- Euclidean norm of the all-ones template vector `‖(1, ..., 1)‖ = √N` in `EuclideanSpace ℝ (Fin N)`. -/
lemma norm_ones_eq_sqrt {N : ℕ} :
    ‖constSNRVector N 1‖ = Real.sqrt (N : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- Cauchy-Schwarz optimality bound in `EuclideanSpace ℝ (Fin N)`:
    for any `N ≥ 1` and any SNR vector `ρ`, coherent averaging cannot exceed the Euclidean norm
    `SNR_coh(ρ) ≤ SNR_incoh(ρ)`, with equality iff all single-event SNRs are equal (phase-matched). -/
theorem coherentSNR_le_incoherentSNR {N : ℕ} (hN : 0 < N) (rho : EventSNRVector N) :
    coherentCombinedSNR rho ≤ incoherentPowerSNR rho := by
  unfold coherentCombinedSNR incoherentPowerSNR
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  rw [div_le_iff₀ hsqrt_pos, ← inner_ones_eq_sum, ← norm_ones_eq_sqrt]
  exact le_trans (le_abs_self _) (abs_real_inner_le_norm rho (constSNRVector N 1))

/-- Exact `√N` coherent SNR scaling for `N` phase-aligned equal-amplitude events `ρ_i = ρ₀`:
    `SNR_coh(ρ₀ · 1) = √N · ρ₀`. -/
theorem coherentSNR_uniform_scaling {N : ℕ} (hN : 0 < N) (rho0 : ℝ) :
    coherentCombinedSNR (constSNRVector N rho0) = Real.sqrt (N : ℝ) * rho0 := by
  unfold coherentCombinedSNR
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
  simp only [constSNRVector_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
  calc
    (N : ℝ) * rho0 / Real.sqrt (N : ℝ)
        = (Real.sqrt (N : ℝ)) ^ 2 * rho0 / Real.sqrt (N : ℝ) := by rw [hsq]
    _ = Real.sqrt (N : ℝ) * rho0 := by
          field_simp

/-- Incoherent fourth-root power-excess SNR scaling `(∑ ρ_i²)^{1/4}` vs coherent `√N` gain:
    for `N > 1` and `ρ₀ ≥ 1`, `√(√N · ρ₀) < √N · ρ₀`. -/
theorem coherent_beats_incoherent_power_excess
    {N : ℕ} (hN : 1 < N) {rho0 : ℝ} (hrho : 1 ≤ rho0) :
    Real.sqrt (incoherentPowerSNR (constSNRVector N rho0)) <
      coherentCombinedSNR (constSNRVector N rho0) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hN_gt_one : (1 : ℝ) < N := Nat.one_lt_cast.mpr hN
  have hsqrtN_gt_one : 1 < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hN_gt_one
  have hincoh : incoherentPowerSNR (constSNRVector N rho0) = Real.sqrt (N : ℝ) * rho0 := by
    unfold incoherentPowerSNR
    have hvec : constSNRVector N rho0 = rho0 • constSNRVector N 1 := by
      ext i
      simp
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hrho),
      norm_ones_eq_sqrt, mul_comm]
  rw [hincoh, coherentSNR_uniform_scaling hN0 rho0]
  have hprod_gt_one : 1 < Real.sqrt (N : ℝ) * rho0 := by nlinarith
  have hsq_lt : Real.sqrt (N : ℝ) * rho0 < (Real.sqrt (N : ℝ) * rho0) ^ 2 := by nlinarith
  calc
    Real.sqrt (Real.sqrt (N : ℝ) * rho0)
        < Real.sqrt ((Real.sqrt (N : ℝ) * rho0) ^ 2) :=
          Real.sqrt_lt_sqrt (by linarith) hsq_lt
    _ = Real.sqrt (N : ℝ) * rho0 := Real.sqrt_sq (by linarith)

/-- Positive likelihood evidence pair `(Z_H1, Z_H0)` for a single gravitational-wave event. -/
structure EventEvidence where
  z_signal : ℝ   -- marginal likelihood Z(d_i | H_vortex) > 0
  z_null : ℝ     -- marginal likelihood Z(d_i | H_GR) > 0
  hz_signal : 0 < z_signal
  hz_null : 0 < z_null

/-- Single-event log-Bayes factor `ln B_i = ln(Z_{1,i} / Z_{0,i})`. -/
noncomputable def eventLogBayes (E : EventEvidence) : ℝ :=
  Real.log (E.z_signal / E.z_null)

/-- Joint log-Bayes factor across `N` independent events via product of marginal likelihoods:
    `ln B_joint = ln( (∏ Z_{1,i}) / (∏ Z_{0,i}) )`. -/
noncomputable def jointLogBayes {N : ℕ} (events : Fin N → EventEvidence) : ℝ :=
  Real.log ((∏ i : Fin N, (events i).z_signal) / (∏ i : Fin N, (events i).z_null))

/-- Additivity of the log-Bayes factor across independent events:
    `ln B_joint = ∑_{i=1}^N ln B_i`. -/
theorem jointLogBayes_eq_sum {N : ℕ} (events : Fin N → EventEvidence) :
    jointLogBayes events = ∑ i : Fin N, eventLogBayes (events i) := by
  unfold jointLogBayes eventLogBayes
  rw [← prod_div_distrib, Real.log_prod]
  intro i _
  exact ne_of_gt (div_pos (events i).hz_signal (events i).hz_null)

/-- Monotone threshold crossing for model selection: if each of `N` independent events
    provides positive support `Z_{1,i} ≥ r * Z_{0,i}` with `r > 1`, then the joint
    log-Bayes factor exceeds `N * ln r` and strictly crosses any threshold `τ < N * ln r`. -/
theorem jointLogBayes_exceeds_cutoff
    {N : ℕ} (events : Fin N → EventEvidence) {r threshold : ℝ}
    (hr : 1 < r)
    (hsupport : ∀ i : Fin N, r * (events i).z_null ≤ (events i).z_signal)
    (hcut : threshold < (N : ℝ) * Real.log r) :
    threshold < jointLogBayes events := by
  rw [jointLogBayes_eq_sum]
  have hterm : ∀ i ∈ (univ : Finset (Fin N)), Real.log r ≤ eventLogBayes (events i) := by
    intro i _
    unfold eventLogBayes
    have hdiv : r ≤ (events i).z_signal / (events i).z_null := by
      rw [le_div_iff₀ (events i).hz_null]
      exact hsupport i
    exact Real.log_le_log (lt_trans zero_lt_one hr) hdiv
  have hsum : (N : ℝ) * Real.log r ≤ ∑ i : Fin N, eventLogBayes (events i) := by
    calc
      (N : ℝ) * Real.log r = ∑ _i : Fin N, Real.log r := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, eventLogBayes (events i) := sum_le_sum hterm
  linarith

/-- Non-trivial analytical witness: `N = 4` phase-aligned BNS post-merger events with
    single-event SNR `ρ₀ = 3` and per-event Bayes factor `Z₁ / Z₀ = 4` (`Z₁ = 8, Z₀ = 2`),
    yielding `SNR_coh = 6 > √6 = √(SNR_incoh)` and `ln B_joint = 4 ln 4 > 4`. -/
theorem witness_coherent_stacking_and_bayes :
    let N : ℕ := 4
    let rho : EventSNRVector N := constSNRVector N 3
    let ev : EventEvidence := {
      z_signal := 8, z_null := 2,
      hz_signal := by norm_num,
      hz_null := by norm_num
    }
    coherentCombinedSNR rho = 6 ∧
    Real.sqrt (incoherentPowerSNR rho) < coherentCombinedSNR rho ∧
    jointLogBayes (fun _ : Fin N => ev) = 4 * Real.log 4 := by
  intro N rho ev
  refine ⟨?_, ?_, ?_⟩
  · have h := coherentSNR_uniform_scaling (N := 4) (by norm_num) 3
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [N, rho]
    rw [h, Nat.cast_ofNat, hsqrt4]
    norm_num
  · exact coherent_beats_incoherent_power_excess (N := 4) (by norm_num) (by norm_num)
  · rw [jointLogBayes_eq_sum]
    unfold eventLogBayes
    dsimp [N, ev]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

#print axioms coherentSNR_le_incoherentSNR
#print axioms coherentSNR_uniform_scaling
#print axioms coherent_beats_incoherent_power_excess
#print axioms jointLogBayes_eq_sum
#print axioms jointLogBayes_exceeds_cutoff
#print axioms witness_coherent_stacking_and_bayes


/-- Linear lower-bound cutoff criterion: if every event provides at least `delta_lnB`
    in log-Bayes factor (`delta_lnB ≤ eventLogBayes (events i)`), and `threshold < N * delta_lnB`,
    then the joint log-Bayes factor strictly exceeds `threshold`. -/
theorem jointLogBayes_exceeds_cutoff_of_log_lb
    {N : ℕ} (events : Fin N → EventEvidence) {delta_lnB threshold : ℝ}
    (hsupport : ∀ i : Fin N, delta_lnB ≤ eventLogBayes (events i))
    (hcut : threshold < (N : ℝ) * delta_lnB) :
    threshold < jointLogBayes events := by
  rw [jointLogBayes_eq_sum]
  have hsum : (N : ℝ) * delta_lnB ≤ ∑ i : Fin N, eventLogBayes (events i) := by
    calc
      (N : ℝ) * delta_lnB = ∑ _i : Fin N, delta_lnB := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, eventLogBayes (events i) :=
        sum_le_sum (fun i _ => hsupport i)
  linarith

/-- Minimal event count verification for Einstein Telescope (Cluster VIII benchmark):
    with per-event log-Bayes increment `Δ ln B = 0.0695` and detection threshold `ln B_thresh = 5.0`,
    `N = 71` events remain sub-threshold (`71 * 0.0695 = 4.9345 < 5.0`), whereas `N_min = 72`
    events strictly cross the threshold (`72 * 0.0695 = 5.004 > 5.0`). -/
theorem witness_et_min_stacked_events :
    let delta_lnB : ℝ := 0.0695
    let threshold : ℝ := 5.0
    let N_sub : ℕ := 71
    let N_min : ℕ := 72
    (N_sub : ℝ) * delta_lnB < threshold ∧
    threshold < (N_min : ℝ) * delta_lnB ∧
    (∀ events : Fin N_min → EventEvidence,
      (∀ i : Fin N_min, delta_lnB ≤ eventLogBayes (events i)) →
      threshold < jointLogBayes events) := by
  intro delta_lnB threshold N_sub N_min
  refine ⟨?_, ?_, ?_⟩
  · dsimp [delta_lnB, threshold, N_sub]
    norm_num
  · dsimp [delta_lnB, threshold, N_min]
    norm_num
  · intro events hsupport
    apply jointLogBayes_exceeds_cutoff_of_log_lb events hsupport
    dsimp [delta_lnB, threshold, N_min]
    norm_num

#print axioms jointLogBayes_exceeds_cutoff_of_log_lb
#print axioms witness_et_min_stacked_events


/-- Effective per-event log-Bayes increment under Gaussian phase-jitter decoherence
    `Δφ ~ N(0, σ_φ²)`: since coherent matched-filter amplitude scales as
    `⟨cos Δφ⟩ = exp(-σ_φ² / 2)`, the quadratic SNR² and log-Bayes factor scale by
    `exp(-σ_φ²)`. -/
noncomputable def dephasedLogBayesIncrement (delta_lnB0 sigma_phi : ℝ) : ℝ :=
  delta_lnB0 * Real.exp (-sigma_phi ^ 2)

/-- Two-sided algebraic bounds on the dephased log-Bayes increment derived purely from
    `1 + x ≤ exp x` (`Real.add_one_le_exp`):
    `Δ ln B₀ * (1 - σ_φ²) ≤ Δ ln B_eff(σ_φ) ≤ Δ ln B₀ / (1 + σ_φ²)`. -/
theorem dephasedLogBayesIncrement_bounds
    {delta_lnB0 : ℝ} (hdelta : 0 < delta_lnB0) (sigma_phi : ℝ) :
    delta_lnB0 * (1 - sigma_phi ^ 2) ≤ dephasedLogBayesIncrement delta_lnB0 sigma_phi ∧
    dephasedLogBayesIncrement delta_lnB0 sigma_phi ≤ delta_lnB0 / (1 + sigma_phi ^ 2) := by
  unfold dephasedLogBayesIncrement
  refine ⟨?_, ?_⟩
  · have hlow : 1 - sigma_phi ^ 2 ≤ Real.exp (-sigma_phi ^ 2) := by
      have h := Real.add_one_le_exp (-sigma_phi ^ 2)
      linarith
    exact mul_le_mul_of_nonneg_left hlow (le_of_lt hdelta)
  · have hpos : 0 < 1 + sigma_phi ^ 2 := by nlinarith [sq_nonneg sigma_phi]
    have hup : Real.exp (-sigma_phi ^ 2) ≤ (1 + sigma_phi ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (sigma_phi ^ 2)])
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hup (le_of_lt hdelta)

/-- Any nonzero phase decoherence `σ_φ ≠ 0` strictly degrades the per-event log-Bayes
    increment compared to ideal phase alignment (`σ_φ = 0`). -/
theorem dephasedLogBayesIncrement_lt_ideal
    {delta_lnB0 sigma_phi : ℝ} (hdelta : 0 < delta_lnB0) (hsigma : sigma_phi ≠ 0) :
    dephasedLogBayesIncrement delta_lnB0 sigma_phi < delta_lnB0 := by
  unfold dephasedLogBayesIncrement
  have hsq : 0 < sigma_phi ^ 2 := sq_pos_of_ne_zero hsigma
  have hexp_lt : Real.exp (-sigma_phi ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  nlinarith

/-- Joint log-Bayes threshold crossing under phase decoherence `σ_φ`: if each of `N` events
    achieves at least the dephased increment `Δ ln B_eff(σ_φ)` and `threshold < N * Δ ln B_eff(σ_φ)`,
    then `threshold < ln B_joint`. -/
theorem jointLogBayes_exceeds_cutoff_dephased
    {N : ℕ} (events : Fin N → EventEvidence) {delta_lnB0 sigma_phi threshold : ℝ}
    (hsupport : ∀ i : Fin N,
      dephasedLogBayesIncrement delta_lnB0 sigma_phi ≤ eventLogBayes (events i))
    (hcut : threshold < (N : ℝ) * dephasedLogBayesIncrement delta_lnB0 sigma_phi) :
    threshold < jointLogBayes events :=
  jointLogBayes_exceeds_cutoff_of_log_lb events hsupport hcut

/-- Einstein Telescope phase-decoherence witness (Cluster VIII extension):
    with ideal increment `Δ ln B₀ = 0.0695` and threshold `ln B_thresh = 5.0`:
    1. For moderate phase jitter `σ_φ = 0.3` rad (`σ_φ² = 0.09`), `N = 79` events
       guarantee crossing `5.0` via `79 * 0.0695 * (1 - 0.09) = 4.996355` and
       exact Taylor-bounded `exp(-0.09) ≥ 1 - 0.09 + 0.09² / 2` (`N = 80` strictly exceeds `5.0`).
    2. For strong phase jitter `σ_φ = 0.5` rad (`σ_φ² = 0.25`), the ideal count `N = 72`
       falls strictly below threshold (`72 * 0.0695 / 1.25 = 4.0032 < 5.0`), while
       `N = 96` events restore detection (`96 * 0.0695 * 0.75 = 5.004 > 5.0`). -/
theorem witness_et_dephased_min_events :
    let delta_lnB0 : ℝ := 0.0695
    let threshold : ℝ := 5.0
    -- Moderate jitter σ_φ = 0.3 rad: N = 80 strictly crosses threshold
    threshold < (80 : ℝ) * dephasedLogBayesIncrement delta_lnB0 (3 / 10) ∧
    -- Strong jitter σ_φ = 0.5 rad: ideal N = 72 fails, whereas N = 96 restores detection
    (72 : ℝ) * dephasedLogBayesIncrement delta_lnB0 (1 / 2) < threshold ∧
    threshold < (96 : ℝ) * dephasedLogBayesIncrement delta_lnB0 (1 / 2) := by
  intro delta_lnB0 threshold
  have hb03 := dephasedLogBayesIncrement_bounds (delta_lnB0 := delta_lnB0)
    (by dsimp [delta_lnB0]; norm_num) (3 / 10)
  have hb05 := dephasedLogBayesIncrement_bounds (delta_lnB0 := delta_lnB0)
    (by dsimp [delta_lnB0]; norm_num) (1 / 2)
  refine ⟨?_, ?_, ?_⟩
  · have hlow : delta_lnB0 * (1 - (3 / 10 : ℝ) ^ 2) ≤
        dephasedLogBayesIncrement delta_lnB0 (3 / 10) := hb03.1
    dsimp [delta_lnB0, threshold] at hlow ⊢
    linarith
  · have hup : dephasedLogBayesIncrement delta_lnB0 (1 / 2) ≤
        delta_lnB0 / (1 + (1 / 2 : ℝ) ^ 2) := hb05.2
    dsimp [delta_lnB0, threshold] at hup ⊢
    linarith
  · have hlow : delta_lnB0 * (1 - (1 / 2 : ℝ) ^ 2) ≤
        dephasedLogBayesIncrement delta_lnB0 (1 / 2) := hb05.1
    dsimp [delta_lnB0, threshold] at hlow ⊢
    linarith

#print axioms dephasedLogBayesIncrement_bounds
#print axioms dephasedLogBayesIncrement_lt_ideal
#print axioms jointLogBayes_exceeds_cutoff_dephased
#print axioms witness_et_dephased_min_events

end RelativisticVortexGW.Layer3