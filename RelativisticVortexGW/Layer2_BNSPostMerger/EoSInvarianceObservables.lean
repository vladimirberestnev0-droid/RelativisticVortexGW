import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import RelativisticVortexGW.Layer2_BNSPostMerger.HMNSFrequencyShift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layer 2 Extension: Observable Frequency-Width Invariant vs. Nuclear EoS Softening
Constructive proof of the exact algebraic relation linking the HMNS quadrupole peak frequency
`ω_HMNS = √(ω₀² - γ_eff²)`, the downward frequency shift `δ_ω = ω_std - ω_HMNS`, and the
observable Lorentzian full-width at half-maximum `Δω_FWHM = 2 γ_eff`:
  `ω_HMNS² + (Δω_FWHM / 2)² = ω₀²`
and `δ_ω * (ω_std + ω_HMNS) = (Δω_FWHM / 2)² - γ₀²`,
enabling clean separation of conformal viscous broadening from nuclear EoS softening.
-/

namespace RelativisticVortexGW.Layer2

open Real

/-- Observable Lorentzian full-width at half-maximum `Δω_FWHM = 2 γ_eff`. -/
def lorentzianFWHM (M : HMNSModeParams) : ℝ :=
  2 * gammaEff M

/-- Bare classical Lorentzian full-width at half-maximum `Δω_FWHM,0 = 2 γ₀`. -/
def stdLorentzianFWHM (M : HMNSModeParams) : ℝ :=
  2 * M.gamma0

/-- Observable downward peak frequency shift `δ_ω = ω_std - ω_HMNS`. -/
noncomputable def peakFrequencyShift (M : HMNSModeParams) : ℝ :=
  stdPeakFreq M - hmnsPeakFreq M

lemma stdPeakFreq_sq (M : HMNSModeParams) :
    (stdPeakFreq M) ^ 2 = M.omega0 ^ 2 - M.gamma0 ^ 2 := by
  unfold stdPeakFreq
  have h1 : 0 < M.gamma0 := M.hgamma0
  have h2 : M.gamma0 ≤ gammaEff M := gammaEff_ge_gamma0 M
  have h3 : gammaEff M < M.omega0 := M.hunderdamped
  exact Real.sq_sqrt (by nlinarith)

lemma stdPeakFreq_pos (M : HMNSModeParams) : 0 < stdPeakFreq M := by
  unfold stdPeakFreq
  rw [Real.sqrt_pos]
  have h1 : 0 < M.gamma0 := M.hgamma0
  have h2 : M.gamma0 ≤ gammaEff M := gammaEff_ge_gamma0 M
  have h3 : gammaEff M < M.omega0 := M.hunderdamped
  nlinarith

/-- Fundamental EoS-invariant observable identity:
    `ω_HMNS² + (Δω_FWHM / 2)² = ω₀²`,
    reconstructing the bare inviscid EoS frequency `ω₀` purely from the observed
    post-merger peak `ω_HMNS` and Lorentzian line width `Δω_FWHM`. -/
theorem observable_frequency_width_invariant (M : HMNSModeParams) :
    (hmnsPeakFreq M) ^ 2 + (lorentzianFWHM M / 2) ^ 2 = M.omega0 ^ 2 := by
  unfold lorentzianFWHM
  have h1 : (2 * gammaEff M) / 2 = gammaEff M := by ring
  rw [h1, hmnsPeakFreq_sq M]
  ring

/-- Rigid shift-broadening coupling law:
    `δ_ω * (ω_std + ω_HMNS) = (Δω_FWHM / 2)² - (Δω_FWHM,0 / 2)² = γ₀² (φ⁴ - 1)`,
    proving that a conformal viscosity shift `δ_ω > 0` at fixed nuclear EoS (`ω₀ = const`)
    uniquely dictates an accompanying Lorentzian line broadening `Δω_FWHM > Δω_FWHM,0`. -/
theorem shift_broadening_coupling_law (M : HMNSModeParams) :
    peakFrequencyShift M * (stdPeakFreq M + hmnsPeakFreq M) =
      (lorentzianFWHM M / 2) ^ 2 - (stdLorentzianFWHM M / 2) ^ 2 := by
  unfold peakFrequencyShift lorentzianFWHM stdLorentzianFWHM
  have h1 : (2 * gammaEff M) / 2 = gammaEff M := by ring
  have h2 : (2 * M.gamma0) / 2 = M.gamma0 := by ring
  rw [h1, h2]
  calc
    (stdPeakFreq M - hmnsPeakFreq M) * (stdPeakFreq M + hmnsPeakFreq M)
        = (stdPeakFreq M) ^ 2 - (hmnsPeakFreq M) ^ 2 := by ring
    _ = (M.omega0 ^ 2 - M.gamma0 ^ 2) - (M.omega0 ^ 2 - (gammaEff M) ^ 2) := by
          rw [stdPeakFreq_sq M, hmnsPeakFreq_sq M]
    _ = (gammaEff M) ^ 2 - M.gamma0 ^ 2 := by ring

/-- Explicit conformal enhancement factorization:
    `δ_ω * (ω_std + ω_HMNS) = γ₀² * (φ⁴ - 1)`. -/
theorem shift_broadening_eq_gamma0_sq_phi_quartic (M : HMNSModeParams) :
    peakFrequencyShift M * (stdPeakFreq M + hmnsPeakFreq M) =
      M.gamma0 ^ 2 * (M.phiSq ^ 2 - 1) := by
  rw [shift_broadening_coupling_law M]
  unfold lorentzianFWHM stdLorentzianFWHM gammaEff
  ring

/-- Non-trivial physical witness:
    for `ω₀ = 5`, `γ₀ = 3`, `φ² = 4/3` (`ω_std = 4`, `ω_HMNS = 3`, `Δω_FWHM = 8`, `Δω_FWHM,0 = 6`):
    - reconstructed bare EoS frequency satisfies `3² + (8/2)² = 25 = 5²`
    - shift-broadening product satisfies `δ_ω * (ω_std + ω_HMNS) = 1 * 7 = 7 = 4² - 3²`. -/
theorem witness_eos_invariant_separation :
    let M : HMNSModeParams := {
      omega0 := 5, gamma0 := 3, phiSq := 4 / 3,
      homega0 := by norm_num,
      hgamma0 := by norm_num,
      hphiSq := by norm_num,
      hunderdamped := by norm_num
    }
    lorentzianFWHM M = 8 ∧
    peakFrequencyShift M = 1 ∧
    (hmnsPeakFreq M) ^ 2 + (lorentzianFWHM M / 2) ^ 2 = M.omega0 ^ 2 ∧
    peakFrequencyShift M * (stdPeakFreq M + hmnsPeakFreq M) = 7 := by
  intro M
  refine ⟨?_, ?_, observable_frequency_width_invariant M, ?_⟩
  · unfold lorentzianFWHM gammaEff; dsimp [M]; norm_num
  · unfold peakFrequencyShift stdPeakFreq hmnsPeakFreq gammaEff
    dsimp [M]
    have h16 : (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 := by norm_num
    have h9 : (5 : ℝ) ^ 2 - (3 * (4 / 3)) ^ 2 = 3 ^ 2 := by norm_num
    rw [h16, h9, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [shift_broadening_coupling_law M]
    unfold lorentzianFWHM stdLorentzianFWHM gammaEff
    dsimp [M]
    norm_num

#print axioms observable_frequency_width_invariant
#print axioms shift_broadening_coupling_law
#print axioms shift_broadening_eq_gamma0_sq_phi_quartic
#print axioms witness_eos_invariant_separation

end RelativisticVortexGW.Layer2