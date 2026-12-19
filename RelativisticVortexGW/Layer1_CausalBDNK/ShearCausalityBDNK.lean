import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layer 1: Causal Relativistic Hydrodynamics (BDNK / Israel-Stewart Shear Sector)
Constructive derivation of the shear-wave characteristic polynomial `det(ω I - k A) = 0`
on `Fin 3`, conformal scaling invariance under `φ²(ω) ≥ 1`, and subluminal front speed
`v_shear² ≤ c²` without postulating causal bounds inside input structures.
-/

namespace RelativisticVortexGW.Layer1

open Matrix

/-- Physical parameters of a relativistic viscous fluid (unconstrained by causal conclusion). -/
structure RelativisticFluidParams where
  c : ℝ       -- speed of light
  eps : ℝ     -- energy density ε
  p : ℝ       -- thermodynamic pressure p
  eta : ℝ     -- bare shear viscosity η
  tau_pi : ℝ  -- bare shear relaxation time τ_π
  hc : 0 < c
  henthalpy : 0 < eps + p
  heta : 0 ≤ eta
  htau : 0 < tau_pi

/-- Conformal renormalization factor φ²(ω) ≥ 1 (phenomenological input profile). -/
def conformalFactorSq (kappa omega : ℝ) : ℝ :=
  1 + kappa * omega ^ 2

theorem conformalFactorSq_ge_one {kappa : ℝ} (omega : ℝ) (hkap : 0 ≤ kappa) :
    1 ≤ conformalFactorSq kappa omega := by
  unfold conformalFactorSq
  nlinarith [sq_nonneg omega]

theorem conformalFactorSq_pos {kappa : ℝ} (omega : ℝ) (hkap : 0 ≤ kappa) :
    0 < conformalFactorSq kappa omega := by
  linarith [conformalFactorSq_ge_one omega hkap]

/-- Effective shear viscosity η_eff(ω) = η * φ²(ω). -/
def etaEff (P : RelativisticFluidParams) (phiSq : ℝ) : ℝ :=
  P.eta * phiSq

/-- Effective relaxation time τ_eff(ω) = τ_π * φ²(ω). -/
def tauEff (P : RelativisticFluidParams) (phiSq : ℝ) : ℝ :=
  P.tau_pi * phiSq

/-- Linearized 3×3 principal-part evolution matrix `A` for the transverse shear sector
    `(δv_⊥, δπ_⊥, δq_⊥)` in BDNK / Israel-Stewart hydrodynamics:
    `∂_t U + A ∂_x U = -Source`. -/
noncomputable def shearPrincipalMatrix (P : RelativisticFluidParams) (phiSq : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -1 / (P.eps + P.p), 0],
    ![-etaEff P phiSq / tauEff P phiSq, 0, 0],
    ![0, 0, 0]]

/-- Characteristic matrix `M(ω, k) = ω I - k A` on `Fin 3`. -/
noncomputable def shearCharacteristicMatrix (P : RelativisticFluidParams) (phiSq omega k : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  omega • (1 : Matrix (Fin 3) (Fin 3) ℝ) - k • shearPrincipalMatrix P phiSq

/-- Direct 3×3 determinant derivation of the BDNK shear characteristic polynomial:
    `det(ω I - k A) = ω * (ω² - (η_eff / ((ε + p) * τ_eff)) * k²)`. -/
theorem det_shearCharacteristicMatrix
    (P : RelativisticFluidParams) (phiSq omega k : ℝ) :
    (shearCharacteristicMatrix P phiSq omega k).det =
      omega * (omega ^ 2 - (etaEff P phiSq / ((P.eps + P.p) * tauEff P phiSq)) * k ^ 2) := by
  unfold shearCharacteristicMatrix shearPrincipalMatrix
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Fin.isValue, zero_ne_one,
    one_ne_zero, Fin.reduceEq, ite_true, ite_false, div_eq_mul_inv, mul_inv]
  ring

/-- Conformal invariance of the effective shear speed squared under synchronous scaling
    `η_eff = η φ²` and `τ_eff = τ_π φ²` with `φ² > 0`. -/
theorem conformal_shear_speed_sq_invariant
    (P : RelativisticFluidParams) {phiSq : ℝ} (hphi : 0 < phiSq) :
    etaEff P phiSq / ((P.eps + P.p) * tauEff P phiSq) =
      P.eta / ((P.eps + P.p) * P.tau_pi) := by
  unfold etaEff tauEff
  have h_enthalpy_ne : P.eps + P.p ≠ 0 := ne_of_gt P.henthalpy
  have h_tau_ne : P.tau_pi ≠ 0 := ne_of_gt P.htau
  have h_phi_ne : phiSq ≠ 0 := ne_of_gt hphi
  field_simp

/-- Dispersion relation for propagating shear modes (`ω ≠ 0`, `det(ω I - k A) = 0`)
    with conformal factor `φ²(ω) ≥ 1`. -/
theorem shear_dispersion_from_det
    (P : RelativisticFluidParams) {kappa omega k : ℝ}
    (hkap : 0 ≤ kappa) (homega : omega ≠ 0)
    (hdet : (shearCharacteristicMatrix P (conformalFactorSq kappa omega) omega k).det = 0) :
    omega ^ 2 = (P.eta / ((P.eps + P.p) * P.tau_pi)) * k ^ 2 := by
  rw [det_shearCharacteristicMatrix] at hdet
  have h_branch :
      omega ^ 2 - (etaEff P (conformalFactorSq kappa omega) /
        ((P.eps + P.p) * tauEff P (conformalFactorSq kappa omega))) * k ^ 2 = 0 :=
    (mul_eq_zero.mp hdet).resolve_left homega
  have h_inv := conformal_shear_speed_sq_invariant P (conformalFactorSq_pos omega hkap)
  rw [h_inv] at h_branch
  linarith

/-- Causality theorem: if the transport coefficients satisfy the hyperbolic relaxation
    condition `η ≤ (ε + p) τ_π c²`, then any propagating shear wave mode (`k ≠ 0`)
    has subluminal phase/front speed `(ω / k)² ≤ c²`. -/
theorem shear_causality_from_characteristic_roots
    (P : RelativisticFluidParams) {kappa omega k : ℝ}
    (hkap : 0 ≤ kappa) (homega : omega ≠ 0) (hk : k ≠ 0)
    (h_relax : P.eta ≤ (P.eps + P.p) * P.tau_pi * P.c ^ 2)
    (hdet : (shearCharacteristicMatrix P (conformalFactorSq kappa omega) omega k).det = 0) :
    (omega / k) ^ 2 ≤ P.c ^ 2 := by
  have h_disp := shear_dispersion_from_det P hkap homega hdet
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have h_denom_pos : 0 < (P.eps + P.p) * P.tau_pi := mul_pos P.henthalpy P.htau
  have h_speed_le : P.eta / ((P.eps + P.p) * P.tau_pi) ≤ P.c ^ 2 := by
    rw [div_le_iff₀ h_denom_pos, mul_comm]
    exact h_relax
  calc
    (omega / k) ^ 2 = omega ^ 2 / k ^ 2 := by rw [div_pow]
    _ = ((P.eta / ((P.eps + P.p) * P.tau_pi)) * k ^ 2) / k ^ 2 := by rw [h_disp]
    _ = P.eta / ((P.eps + P.p) * P.tau_pi) := by
          have hk2_ne : k ^ 2 ≠ 0 := ne_of_gt hk2_pos
          field_simp
    _ ≤ P.c ^ 2 := h_speed_le

/-- Non-trivial physical witness: relativistic fluid with `c = 1`, `ε + p = 4`, `η = 1`, `τ_π = 1`,
    conformal coupling `κ = 4`, wave number `k = 2`, and frequency `ω = 1` (`φ²(1) = 5 > 1`).
    Verifies vanishing determinant and strict subluminality `(ω / k)² = 1/4 ≤ 1`. -/
theorem witness_bdnk_shear_mode :
    let P : RelativisticFluidParams := {
      c := 1, eps := 3, p := 1, eta := 1, tau_pi := 1,
      hc := by norm_num,
      henthalpy := by norm_num,
      heta := by norm_num,
      htau := by norm_num
    }
    let kappa : ℝ := 4
    let omega : ℝ := 1
    let k : ℝ := 2
    conformalFactorSq kappa omega = 5 ∧
    (shearCharacteristicMatrix P (conformalFactorSq kappa omega) omega k).det = 0 ∧
    (omega / k) ^ 2 ≤ P.c ^ 2 := by
  intro P kappa omega k
  refine ⟨?_, ?_, ?_⟩
  · unfold conformalFactorSq
    dsimp [kappa, omega]
    norm_num
  · rw [det_shearCharacteristicMatrix]
    unfold etaEff tauEff conformalFactorSq
    dsimp [P, kappa, omega, k]
    norm_num
  · dsimp [P, omega, k]
    norm_num

#print axioms det_shearCharacteristicMatrix
#print axioms conformal_shear_speed_sq_invariant
#print axioms shear_dispersion_from_det
#print axioms shear_causality_from_characteristic_roots
#print axioms witness_bdnk_shear_mode

end RelativisticVortexGW.Layer1
