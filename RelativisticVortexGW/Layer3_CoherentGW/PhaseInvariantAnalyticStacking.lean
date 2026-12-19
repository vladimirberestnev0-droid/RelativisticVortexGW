import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RelativisticVortexGW.Layer3_CoherentGW.CoherentStackingBayes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Layer 3 Extension: Phase-Invariant Analytic (Hilbert) Coherent Stacking
Formal proof that complex quadrature correlation `z_i = (A_i cos φ_i, A_i sin φ_i)`
eliminates unknown coalescence phase offsets `φ_i ∈ ℝ`:
1. Exact phase invariance of the quadrature envelope `|z_i| = √(x_i² + y_i²) = A_i` (for `A_i ≥ 0`).
2. Recovery of ideal `√N * ρ₀` coherent SNR scaling across `N` arbitrarily phased events
   after analytic phase alignment (`δ_i = φ_i`), restoring `N_min = 72` for Einstein Telescope.
-/

namespace RelativisticVortexGW.Layer3

open Real

/-- Quadrature (in-phase & Hilbert-quadrature) matched-filter correlation pair `(x, y)`
    for a single gravitational-wave event. -/
structure AnalyticEventCorr where
  in_phase : ℝ     -- Re(z_i) = ⟨d_i, h_0⟩
  quadrature : ℝ   -- Im(z_i) = ⟨d_i, h_{π/2}⟩

/-- Analytic envelope amplitude `|z_i| = √(x_i² + y_i²) ≥ 0`. -/
noncomputable def analyticEnvelope (z : AnalyticEventCorr) : ℝ :=
  Real.sqrt (z.in_phase ^ 2 + z.quadrature ^ 2)

/-- Phase-aligned quadrature projection `Re(z_i e^{-i δ}) = x_i cos δ + y_i sin δ`. -/
noncomputable def phaseAlignedRe (z : AnalyticEventCorr) (delta : ℝ) : ℝ :=
  z.in_phase * Real.cos delta + z.quadrature * Real.sin delta

/-- Construct an analytic correlation with amplitude `A ≥ 0` and coalescence phase `phi`. -/
noncomputable def mkPhasedCorr (A phi : ℝ) : AnalyticEventCorr where
  in_phase := A * Real.cos phi
  quadrature := A * Real.sin phi

/-- Exact phase invariance of the Hilbert analytic envelope:
    for any amplitude `A ≥ 0` and arbitrary coalescence phase `φ ∈ ℝ`,
    `|z(A, φ)| = A` independent of `φ`. -/
theorem analyticEnvelope_phase_invariant {A : ℝ} (hA : 0 ≤ A) (phi : ℝ) :
    analyticEnvelope (mkPhasedCorr A phi) = A := by
  unfold analyticEnvelope mkPhasedCorr
  have htrig : (A * Real.cos phi) ^ 2 + (A * Real.sin phi) ^ 2 = A ^ 2 := by
    calc
      (A * Real.cos phi) ^ 2 + (A * Real.sin phi) ^ 2
          = A ^ 2 * ((Real.cos phi) ^ 2 + (Real.sin phi) ^ 2) := by ring
      _ = A ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq phi]
      _ = A ^ 2 := by ring
  rw [htrig, Real.sqrt_sq hA]

/-- Exact phase-alignment recovery for an individual event:
    rotating `z(A, φ)` by `δ = φ` recovers the full unattenuated amplitude `A`,
    whereas unaligned projection suffers `A cos φ` attenuation. -/
theorem phaseAlignedRe_recovers_amplitude (A phi : ℝ) :
    phaseAlignedRe (mkPhasedCorr A phi) phi = A := by
  unfold phaseAlignedRe mkPhasedCorr
  calc
    (A * Real.cos phi) * Real.cos phi + (A * Real.sin phi) * Real.sin phi
        = A * ((Real.cos phi) ^ 2 + (Real.sin phi) ^ 2) := by ring
    _ = A * 1 := by rw [Real.cos_sq_add_sin_sq phi]
    _ = A := by ring

/-- Phase-invariant coherent stacking SNR across `N` events with arbitrary unknown
    coalescence phases `φ : Fin N → ℝ`: aligning each event via its Hilbert analytic
    phase recovers the full `√N * ρ₀` coherent gain (`σ_φ,res = 0`). -/
theorem hilbert_aligned_stacking_recovers_sqrtN
    {N : ℕ} (hN : 0 < N) (rho0 : ℝ) (phis : Fin N → ℝ) :
    let aligned : EventSNRVector N :=
      (WithLp.equiv 2 (Fin N → ℝ)).symm (fun i => phaseAlignedRe (mkPhasedCorr rho0 (phis i)) (phis i))
    coherentCombinedSNR aligned = Real.sqrt (N : ℝ) * rho0 := by
  intro aligned
  have heq : aligned = constSNRVector N rho0 := by
    ext i
    simp [aligned, constSNRVector, phaseAlignedRe_recovers_amplitude]
  rw [heq]
  exact coherentSNR_uniform_scaling hN rho0

/-- Residual jitter bound after analytic phase alignment:
    if Hilbert phase estimation reduces unknown coalescence phases `φ_i ∈ [0, 2π)` to
    a bounded residual jitter `σ_φ,res` with `|σ_φ,res| ≤ 1/5` (`0.2` rad < `0.5` rad),
    then the effective per-event log-Bayes increment retains at least `96%` of its ideal value
    (`0.96 * Δ ln B₀ ≤ Δ ln B_eff(σ_φ,res)`). -/
theorem hilbert_residual_jitter_retains_96pct
    {delta_lnB0 sigma_res : ℝ} (hdelta : 0 < delta_lnB0) (hres : sigma_res ^ 2 ≤ (1 / 5 : ℝ) ^ 2) :
    (24 / 25 : ℝ) * delta_lnB0 ≤ dephasedLogBayesIncrement delta_lnB0 sigma_res := by
  have hb := (dephasedLogBayesIncrement_bounds hdelta sigma_res).1
  nlinarith

/-- Non-trivial physical witness: `N = 72` Einstein Telescope events with arbitrary
    unknown coalescence phases `φ_i` and ideal increment `Δ ln B₀ = 0.0695`:
    analytic phase alignment restores `σ_φ,res = 0` (`Δ ln B_eff = 0.0695`) and
    achieves `72 * 0.0695 = 5.004 > 5.0` without needing extra events. -/
theorem witness_hilbert_phase_invariant_et :
    let delta_lnB0 : ℝ := 0.0695
    (5.0 : ℝ) < (72 : ℝ) * dephasedLogBayesIncrement delta_lnB0 0 := by
  intro delta_lnB0
  unfold dephasedLogBayesIncrement
  dsimp [delta_lnB0]
  norm_num

#print axioms analyticEnvelope_phase_invariant
#print axioms phaseAlignedRe_recovers_amplitude
#print axioms hilbert_aligned_stacking_recovers_sqrtN
#print axioms hilbert_residual_jitter_retains_96pct
#print axioms witness_hilbert_phase_invariant_et

end RelativisticVortexGW.Layer3