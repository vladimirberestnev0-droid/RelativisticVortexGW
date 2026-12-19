import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Cross-Layer Interface Bridge: Layer 1 (Causal BDNK) → Layer 2 (HMNS Spectrum) → Layer 3 (Coherent Stacking)
Honest interface coupling linking:
1. Conformal viscosity enhancement `φ²(ω) = 1 + κ ω² ≥ 1` (Layer 1) to HMNS quadrupole damping
   `γ_eff = γ₀ φ²` and resonant Lorentzian peak suppression `L_peak(γ_eff) = L_peak(γ₀) / φ²` (Layer 2).
2. Combined conformal peak suppression `1 / φ²` and Gaussian phase jitter `exp(-σ_φ² / 2)`
   into the unified coherent stacking recovery condition `φ⁴ < N (1 - σ_φ² / 2)²` for `σ_φ² < 2` (Layer 3).
-/

namespace RelativisticVortexGW.Bridge

open Real

/-- Interface parameters coupling conformal fluid scaling (Layer 1),
    underdamped HMNS quadrupolar oscillation (Layer 2), and phase-jittered stacking (Layer 3). -/
structure CoupledVortexHMNSParams where
  kappa : ℝ      -- conformal renormalization coupling κ ≥ 0
  omega_ref : ℝ  -- reference characteristic mode frequency
  gamma0 : ℝ     -- bare classical damping rate γ₀ > 0
  omega0 : ℝ     -- bare inviscid quadrupole frequency ω₀ > 0
  hkappa : 0 ≤ kappa
  hgamma0 : 0 < gamma0
  homega0 : 0 < omega0
  hunderdamped : gamma0 * (1 + kappa * omega_ref ^ 2) < omega0

/-- Conformal enhancement factor `φ² = 1 + κ ω_ref² ≥ 1`. -/
def bridgePhiSq (B : CoupledVortexHMNSParams) : ℝ :=
  1 + B.kappa * B.omega_ref ^ 2

lemma bridgePhiSq_ge_one (B : CoupledVortexHMNSParams) : 1 ≤ bridgePhiSq B := by
  unfold bridgePhiSq
  nlinarith [B.hkappa, sq_nonneg B.omega_ref]

lemma bridgePhiSq_pos (B : CoupledVortexHMNSParams) : 0 < bridgePhiSq B := by
  linarith [bridgePhiSq_ge_one B]

/-- Effective HMNS damping rate `γ_eff = γ₀ φ²`. -/
def bridgeGammaEff (B : CoupledVortexHMNSParams) : ℝ :=
  B.gamma0 * bridgePhiSq B

/-- Resonant Lorentzian spectral peak `L_peak(γ) = 1 / γ`. -/
noncomputable def resonantLorentzianPeak (gamma : ℝ) : ℝ :=
  1 / gamma

/-- Exact resonant peak scaling law between Layer 1 and Layer 2:
    conformal damping suppresses the on-resonance Lorentzian spectral peak by `1 / φ²`. -/
theorem resonant_peak_scaling_by_phiSq (B : CoupledVortexHMNSParams) :
    resonantLorentzianPeak (bridgeGammaEff B) =
      resonantLorentzianPeak B.gamma0 / bridgePhiSq B := by
  unfold resonantLorentzianPeak bridgeGammaEff
  have hg : B.gamma0 ≠ 0 := ne_of_gt B.hgamma0
  have hp : bridgePhiSq B ≠ 0 := ne_of_gt (bridgePhiSq_pos B)
  field_simp

/-- Unified cross-layer recovery theorem (Layer 1 → Layer 2 → Layer 3):
    for any phase jitter variance `σ_φ² < 2`, if conformal damping reduces single-event
    amplitude by `1 / φ²` and Gaussian phase jitter attenuates coherent amplitude by
    `exp(-σ_φ² / 2)`, then stacking `N` events recovers and surpasses the ideal baseline
    `ρ_base > 0` whenever `φ⁴ < N * (1 - σ_φ² / 2)²`. -/
theorem coherent_stacking_overcomes_damping_and_jitter
    (B : CoupledVortexHMNSParams) {N : ℕ} {rho_base sigma_phi : ℝ}
    (hrho : 0 < rho_base)
    (hjitter_small : 0 < 1 - sigma_phi ^ 2 / 2)
    (hN_thresh : (bridgePhiSq B) ^ 2 < (N : ℝ) * (1 - sigma_phi ^ 2 / 2) ^ 2) :
    rho_base < Real.sqrt (N : ℝ) *
      ((rho_base / bridgePhiSq B) * Real.exp (-sigma_phi ^ 2 / 2)) := by
  have hphi_pos : 0 < bridgePhiSq B := bridgePhiSq_pos B
  have hexp_ge : 1 - sigma_phi ^ 2 / 2 ≤ Real.exp (-sigma_phi ^ 2 / 2) := by
    have h := Real.add_one_le_exp (-sigma_phi ^ 2 / 2)
    linarith
  have hfactor_pos : 0 < bridgePhiSq B / (1 - sigma_phi ^ 2 / 2) :=
    div_pos hphi_pos hjitter_small
  have hsq_lt : (bridgePhiSq B / (1 - sigma_phi ^ 2 / 2)) ^ 2 < (N : ℝ) := by
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hjitter_small)]
    exact hN_thresh
  have hfactor_lt_sqrtN : bridgePhiSq B / (1 - sigma_phi ^ 2 / 2) < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (le_of_lt hfactor_pos)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hbase_le :
      rho_base ≤ (bridgePhiSq B / (1 - sigma_phi ^ 2 / 2)) *
        ((rho_base / bridgePhiSq B) * Real.exp (-sigma_phi ^ 2 / 2)) := by
    have hp : bridgePhiSq B ≠ 0 := ne_of_gt hphi_pos
    have hj2 : 2 - sigma_phi ^ 2 ≠ 0 := by linarith
    have h1 :
        rho_base = (bridgePhiSq B / (1 - sigma_phi ^ 2 / 2)) *
          ((rho_base / bridgePhiSq B) * (1 - sigma_phi ^ 2 / 2)) := by
      field_simp
    conv_lhs => rw [h1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_ge (le_of_lt (div_pos hrho hphi_pos)))
      (le_of_lt hfactor_pos)
  have htail_pos : 0 < (rho_base / bridgePhiSq B) * Real.exp (-sigma_phi ^ 2 / 2) :=
    mul_pos (div_pos hrho hphi_pos) (Real.exp_pos _)
  exact lt_of_le_of_lt hbase_le (mul_lt_mul_of_pos_right hfactor_lt_sqrtN htail_pos)

/-- Non-trivial cross-layer witness:
    `κ = 1/3`, `ω_ref = 1` (`φ² = 4/3`, `φ⁴ = 16/9`) with phase jitter `σ_φ = 1/2`
    (`1 - σ_φ² / 2 = 7/8`, `(7/8)² = 49/64`):
    since `φ⁴ = 16/9 < 3 * (49/64) = 147/64`, `N = 3` coherently stacked events
    strictly overcome both conformal damping and phase jitter (`ρ_base = 4`). -/
theorem witness_cross_layer_recovery :
    let B : CoupledVortexHMNSParams := {
      kappa := 1 / 3, omega_ref := 1, gamma0 := 3, omega0 := 5,
      hkappa := by norm_num,
      hgamma0 := by norm_num,
      homega0 := by norm_num,
      hunderdamped := by norm_num
    }
    bridgePhiSq B = 4 / 3 ∧
    bridgeGammaEff B = 4 ∧
    resonantLorentzianPeak (bridgeGammaEff B) = resonantLorentzianPeak B.gamma0 / bridgePhiSq B ∧
    (4 : ℝ) < Real.sqrt (3 : ℕ) *
      (((4 : ℝ) / bridgePhiSq B) * Real.exp (-(1 / 2 : ℝ) ^ 2 / 2)) := by
  intro B
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bridgePhiSq; dsimp [B]; norm_num
  · unfold bridgeGammaEff bridgePhiSq; dsimp [B]; norm_num
  · exact resonant_peak_scaling_by_phiSq B
  · exact coherent_stacking_overcomes_damping_and_jitter B (N := 3) (rho_base := 4)
      (sigma_phi := 1 / 2) (by norm_num) (by norm_num) (by unfold bridgePhiSq; dsimp [B]; norm_num)

#print axioms resonant_peak_scaling_by_phiSq
#print axioms coherent_stacking_overcomes_damping_and_jitter
#print axioms witness_cross_layer_recovery

end RelativisticVortexGW.Bridge