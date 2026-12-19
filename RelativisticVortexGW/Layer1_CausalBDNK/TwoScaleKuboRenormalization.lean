import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layer 1 Extension (2/3): Microscopic Derivation of `κ` from Two-Scale Kubo Memory Kernel
Formal proof that a causal two-scale relaxation memory kernel with response function
  `G(ω) = η₀ (1 + i ω τ₂) / (1 + i ω τ₁)`  (`0 < τ₁ < τ₂`)
has real dynamic shear viscosity
  `η_eff(ω) = Re G(ω) = η₀ (1 + ω² τ₁ τ₂) / (1 + ω² τ₁²)`,
which satisfies exact two-sided quadratic bounds:
  `η₀ (1 + κ_eff ω² - τ₁² κ_eff ω⁴) ≤ η_eff(ω) ≤ η₀ (1 + κ_eff ω²)`
with microscopically derived coupling `κ_eff = τ₁ (τ₂ - τ₁) > 0`.
-/

namespace RelativisticVortexGW.Layer1

/-- Parameters for a causal two-scale viscoelastic / Kubo relaxation kernel (`0 < τ₁ < τ₂`). -/
structure TwoScaleKuboParams where
  eta0 : ℝ     -- zero-frequency static shear viscosity η₀ > 0
  tau1 : ℝ     -- fast microscopic collision / relaxation time τ₁ > 0
  tau2 : ℝ     -- slow collective / vortex-memory timescale τ₂ > τ₁
  heta0 : 0 < eta0
  htau1 : 0 < tau1
  htau12 : tau1 < tau2

/-- Derived microscopic quadratic coupling `κ_eff = τ₁ (τ₂ - τ₁) > 0`. -/
def kuboDerivedKappa (K : TwoScaleKuboParams) : ℝ :=
  K.tau1 * (K.tau2 - K.tau1)

theorem kuboDerivedKappa_pos (K : TwoScaleKuboParams) : 0 < kuboDerivedKappa K := by
  unfold kuboDerivedKappa
  exact mul_pos K.htau1 (sub_pos.mpr K.htau12)

/-- Real part of the two-scale Kubo dynamic viscosity `η_eff(ω) = η₀ (1 + ω² τ₁ τ₂) / (1 + ω² τ₁²)`. -/
noncomputable def twoScaleDynamicViscosity (K : TwoScaleKuboParams) (omega : ℝ) : ℝ :=
  K.eta0 * (1 + omega ^ 2 * K.tau1 * K.tau2) / (1 + omega ^ 2 * K.tau1 ^ 2)

/-- Exact algebraic decomposition isolating `1 + κ_eff ω²`:
    `η_eff(ω) = η₀ (1 + κ_eff ω² - τ₁² κ_eff ω⁴ / (1 + ω² τ₁²))`. -/
theorem twoScaleDynamicViscosity_exact_expansion (K : TwoScaleKuboParams) (omega : ℝ) :
    twoScaleDynamicViscosity K omega =
      K.eta0 * (1 + kuboDerivedKappa K * omega ^ 2) -
        K.eta0 * K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4 / (1 + omega ^ 2 * K.tau1 ^ 2) := by
  unfold twoScaleDynamicViscosity kuboDerivedKappa
  have hden : 1 + omega ^ 2 * K.tau1 ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Two-sided quadratic envelope theorem for the microscopic Kubo response:
    for all frequencies `ω ∈ ℝ`,
    `η₀ (1 + κ_eff ω² - τ₁² κ_eff ω⁴) ≤ η_eff(ω) ≤ η₀ (1 + κ_eff ω²)`. -/
theorem twoScaleDynamicViscosity_quadratic_bounds (K : TwoScaleKuboParams) (omega : ℝ) :
    K.eta0 * (1 + kuboDerivedKappa K * omega ^ 2 - K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4) ≤
      twoScaleDynamicViscosity K omega ∧
    twoScaleDynamicViscosity K omega ≤
      K.eta0 * (1 + kuboDerivedKappa K * omega ^ 2) := by
  have hexp := twoScaleDynamicViscosity_exact_expansion K omega
  have hkappa : 0 < kuboDerivedKappa K := kuboDerivedKappa_pos K
  have hden_ge_one : 1 ≤ 1 + omega ^ 2 * K.tau1 ^ 2 := by nlinarith [sq_nonneg omega, sq_nonneg K.tau1]
  have hden_pos : 0 < 1 + omega ^ 2 * K.tau1 ^ 2 := by linarith
  have hrem_nonneg :
      0 ≤ K.eta0 * K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4 / (1 + omega ^ 2 * K.tau1 ^ 2) := by
    have hnum : 0 ≤ K.eta0 * K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt K.heta0) (sq_nonneg K.tau1)) (le_of_lt hkappa)) (by positivity)
    exact div_nonneg hnum (le_of_lt hden_pos)
  have hrem_le :
      K.eta0 * K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4 / (1 + omega ^ 2 * K.tau1 ^ 2) ≤
        K.eta0 * K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4 := by
    rw [div_le_iff₀ hden_pos]
    have hnum : 0 ≤ K.eta0 * K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt K.heta0) (sq_nonneg K.tau1)) (le_of_lt hkappa)) (by positivity)
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hexp]
    linarith [show K.eta0 * (1 + kuboDerivedKappa K * omega ^ 2 -
      K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4) =
      K.eta0 * (1 + kuboDerivedKappa K * omega ^ 2) -
      K.eta0 * K.tau1 ^ 2 * kuboDerivedKappa K * omega ^ 4 by ring]
  · rw [hexp]
    linarith

/-- Non-trivial physical witness: `η₀ = 1`, `τ₁ = 1/10` (`0.1 ms`), `τ₂ = 7/2` (`3.5 ms`),
    giving `κ_eff = (1/10) * (34/10) = 17/50` (`0.34 ms²`) and tight bounds at `ω = 1`. -/
theorem witness_two_scale_kubo_kappa :
    let K : TwoScaleKuboParams := {
      eta0 := 1, tau1 := 1 / 10, tau2 := 7 / 2,
      heta0 := by norm_num, htau1 := by norm_num, htau12 := by norm_num
    }
    kuboDerivedKappa K = 17 / 50 ∧
    1 + 17 / 50 - 17 / 5000 ≤ twoScaleDynamicViscosity K 1 ∧
    twoScaleDynamicViscosity K 1 ≤ 1 + 17 / 50 := by
  intro K
  have hb := twoScaleDynamicViscosity_quadratic_bounds K 1
  refine ⟨?_, ?_, ?_⟩
  · unfold kuboDerivedKappa; dsimp [K]; norm_num
  · dsimp [K, kuboDerivedKappa] at hb ⊢; linarith [hb.1]
  · dsimp [K, kuboDerivedKappa] at hb ⊢; linarith [hb.2]

#print axioms kuboDerivedKappa_pos
#print axioms twoScaleDynamicViscosity_exact_expansion
#print axioms twoScaleDynamicViscosity_quadratic_bounds
#print axioms witness_two_scale_kubo_kappa

end RelativisticVortexGW.Layer1