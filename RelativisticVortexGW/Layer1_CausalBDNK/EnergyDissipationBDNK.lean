import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layer 1: Relativistic Shear Energy & Entropy-Production Dissipation
Constructive derivation of perturbation energy decay `E'(t) = -π(t)² / η_eff ≤ 0`
from the linearized Israel-Stewart / BDNK evolution ODEs via `HasDerivAt` and the
Fundamental Theorem of Calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).
-/

namespace RelativisticVortexGW.Layer1

open Real Set MeasureTheory intervalIntegral

/-- Positive transport parameters for a dissipative shear mode (`η_eff > 0`). -/
structure DissipativeShearParams where
  enthalpy : ℝ  -- ε + p > 0
  eta_eff : ℝ   -- η_eff = η φ² > 0
  tau_eff : ℝ   -- τ_eff = τ_π φ² > 0
  k : ℝ         -- spatial wavenumber
  henthalpy : 0 < enthalpy
  heta : 0 < eta_eff
  htau : 0 < tau_eff

/-- Quadratic relativistic perturbation energy (second-order entropy-production functional):
    `E(t) = (1/2) (ε + p) v(t)² + (τ_eff / (2 η_eff)) π(t)²`. -/
noncomputable def perturbationEnergy
    (P : DissipativeShearParams) (v pi : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * P.enthalpy * (v t) ^ 2 +
    (P.tau_eff / (2 * P.eta_eff)) * (pi t) ^ 2

/-- Instantaneous viscous dissipation rate `D(t) = π(t)² / η_eff ≥ 0`. -/
noncomputable def viscousDissipationRate
    (P : DissipativeShearParams) (pi : ℝ → ℝ) (t : ℝ) : ℝ :=
  (pi t) ^ 2 / P.eta_eff

theorem viscousDissipationRate_nonneg
    (P : DissipativeShearParams) (pi : ℝ → ℝ) (t : ℝ) :
    0 ≤ viscousDissipationRate P pi t := by
  unfold viscousDissipationRate
  exact div_nonneg (sq_nonneg (pi t)) (le_of_lt P.heta)

/-- Direct `HasDerivAt` derivation of the energy balance law `E'(t) = -π(t)² / η_eff`
    from the linearized Israel-Stewart / BDNK evolution equations:
    `v'(t) = -(k / (ε + p)) π(t)` and `π'(t) = (η_eff / τ_eff) k v(t) - (1 / τ_eff) π(t)`. -/
theorem energy_deriv_from_is_system
    (P : DissipativeShearParams) (v pi : ℝ → ℝ) (t : ℝ)
    (hv : HasDerivAt v (-(P.k / P.enthalpy) * pi t) t)
    (hpi : HasDerivAt pi ((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t) t) :
    HasDerivAt (perturbationEnergy P v pi) (-viscousDissipationRate P pi t) t := by
  have hv_sq : HasDerivAt (fun s => (v s) ^ 2)
      ((-(P.k / P.enthalpy) * pi t) * v t + v t * (-(P.k / P.enthalpy) * pi t)) t := by
    simp only [pow_two]
    exact hv.mul hv
  have hpi_sq : HasDerivAt (fun s => (pi s) ^ 2)
      (((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t) * pi t +
        pi t * ((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t)) t := by
    simp only [pow_two]
    exact hpi.mul hpi
  have hE : HasDerivAt (perturbationEnergy P v pi)
      ((1 / 2 : ℝ) * P.enthalpy *
          ((-(P.k / P.enthalpy) * pi t) * v t + v t * (-(P.k / P.enthalpy) * pi t)) +
        (P.tau_eff / (2 * P.eta_eff)) *
          (((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t) * pi t +
            pi t * ((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t))) t :=
    (hv_sq.const_mul ((1 / 2 : ℝ) * P.enthalpy)).add
      (hpi_sq.const_mul (P.tau_eff / (2 * P.eta_eff)))
  have h_alg :
      (1 / 2 : ℝ) * P.enthalpy *
          ((-(P.k / P.enthalpy) * pi t) * v t + v t * (-(P.k / P.enthalpy) * pi t)) +
        (P.tau_eff / (2 * P.eta_eff)) *
          (((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t) * pi t +
            pi t * ((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t)) =
      -viscousDissipationRate P pi t := by
    unfold viscousDissipationRate
    have h1 : P.enthalpy ≠ 0 := ne_of_gt P.henthalpy
    have h2 : P.eta_eff ≠ 0 := ne_of_gt P.heta
    have h3 : P.tau_eff ≠ 0 := ne_of_gt P.htau
    field_simp
    ring
  rwa [h_alg] at hE

/-- Integral dissipation identity via the Fundamental Theorem of Calculus:
    `E(t₁) - E(t₀) = - ∫_{t₀}^{t₁} (π(t)² / η_eff) dt`. -/
theorem energy_dissipation_newton_leibniz
    (P : DissipativeShearParams) (v pi : ℝ → ℝ) {t₀ t₁ : ℝ}
    (hv : ∀ t ∈ uIcc t₀ t₁, HasDerivAt v (-(P.k / P.enthalpy) * pi t) t)
    (hpi : ∀ t ∈ uIcc t₀ t₁,
      HasDerivAt pi ((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t) t)
    (hint : IntervalIntegrable (viscousDissipationRate P pi) volume t₀ t₁) :
    perturbationEnergy P v pi t₁ - perturbationEnergy P v pi t₀ =
      -∫ t in t₀..t₁, viscousDissipationRate P pi t := by
  have h_deriv : ∀ t ∈ uIcc t₀ t₁,
      HasDerivAt (perturbationEnergy P v pi) (-viscousDissipationRate P pi t) t :=
    fun t ht => energy_deriv_from_is_system P v pi t (hv t ht) (hpi t ht)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hint.neg,
    intervalIntegral.integral_neg]

/-- Monotone energy decay `E(t₁) ≤ E(t₀)` for `t₀ ≤ t₁` directly from non-negativity
    of the Lebesgue integral of viscous dissipation. -/
theorem energy_monotone_decay
    (P : DissipativeShearParams) (v pi : ℝ → ℝ) {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁)
    (hv : ∀ t ∈ uIcc t₀ t₁, HasDerivAt v (-(P.k / P.enthalpy) * pi t) t)
    (hpi : ∀ t ∈ uIcc t₀ t₁,
      HasDerivAt pi ((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t) t)
    (hint : IntervalIntegrable (viscousDissipationRate P pi) volume t₀ t₁) :
    perturbationEnergy P v pi t₁ ≤ perturbationEnergy P v pi t₀ := by
  have h_eq := energy_dissipation_newton_leibniz P v pi hv hpi hint
  have h_int_nonneg : 0 ≤ ∫ t in t₀..t₁, viscousDissipationRate P pi t :=
    intervalIntegral.integral_nonneg hle (fun t _ => viscousDissipationRate_nonneg P pi t)
  linarith

/-- Non-trivial analytical witness: damped oscillatory shear mode
    `v(t) = exp(-t) * (cos t + sin t)`, `π(t) = 2 * exp(-t) * sin t` solving the exact
    Israel-Stewart ODEs with `ε + p = 1`, `η_eff = 1`, `τ_eff = 1/2`, `k = 1`,
    decaying strictly from `E(0) = 1/2` to `E(π) = (1/2) * exp(-2π) < 1/2`. -/
theorem witness_damped_is_energy_decay :
    let P : DissipativeShearParams := {
      enthalpy := 1, eta_eff := 1, tau_eff := 1 / 2, k := 1,
      henthalpy := by norm_num,
      heta := by norm_num,
      htau := by norm_num
    }
    let v : ℝ → ℝ := fun t => Real.exp (-t) * (Real.cos t + Real.sin t)
    let pi : ℝ → ℝ := fun t => 2 * Real.exp (-t) * Real.sin t
    (∀ t : ℝ, HasDerivAt v (-(P.k / P.enthalpy) * pi t) t) ∧
    (∀ t : ℝ, HasDerivAt pi ((P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t) t) ∧
    perturbationEnergy P v pi 0 = 1 / 2 ∧
    perturbationEnergy P v pi Real.pi = (1 / 2 : ℝ) * Real.exp (-2 * Real.pi) ∧
    perturbationEnergy P v pi Real.pi < perturbationEnergy P v pi 0 := by
  intro P v pi
  have hexp : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    intro t
    have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hcs : HasDerivAt (fun s => Real.cos s + Real.sin s) (-Real.sin t + Real.cos t) t :=
      (Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)
    have h1 : HasDerivAt v
        (-Real.exp (-t) * (Real.cos t + Real.sin t) + Real.exp (-t) * (-Real.sin t + Real.cos t)) t :=
      (hexp t).mul hcs
    have h2 : -Real.exp (-t) * (Real.cos t + Real.sin t) + Real.exp (-t) * (-Real.sin t + Real.cos t) =
        -(P.k / P.enthalpy) * pi t := by
      dsimp [P, v, pi]
      ring
    rwa [h2] at h1
  · intro t
    have h1 : HasDerivAt pi
        (2 * (-Real.exp (-t)) * Real.sin t + 2 * Real.exp (-t) * Real.cos t) t :=
      ((hexp t).const_mul 2).mul (Real.hasDerivAt_sin t)
    have h2 : 2 * (-Real.exp (-t)) * Real.sin t + 2 * Real.exp (-t) * Real.cos t =
        (P.eta_eff / P.tau_eff) * P.k * v t - (1 / P.tau_eff) * pi t := by
      dsimp [P, v, pi]
      ring
    rwa [h2] at h1
  · unfold perturbationEnergy
    dsimp [P, v, pi]
    simp [Real.cos_zero, Real.sin_zero]
  · unfold perturbationEnergy
    dsimp [P, v, pi]
    simp only [Real.cos_pi, Real.sin_pi, add_zero, mul_neg, mul_one, mul_zero,
      zero_pow (by norm_num : 2 ≠ 0)]
    have hexp_sq : (-Real.exp (-Real.pi)) ^ 2 = Real.exp (-2 * Real.pi) := by
      rw [neg_sq, ← Real.exp_nat_mul]
      ring_nf
    linarith
  · unfold perturbationEnergy
    dsimp [P, v, pi]
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, add_zero,
      neg_zero, Real.exp_zero, mul_one, mul_zero, mul_neg, zero_pow (by norm_num : 2 ≠ 0)]
    have hexp_sq : (-Real.exp (-Real.pi)) ^ 2 = Real.exp (-2 * Real.pi) := by
      rw [neg_sq, ← Real.exp_nat_mul]
      ring_nf
    have hlt : Real.exp (-2 * Real.pi) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    linarith

#print axioms energy_deriv_from_is_system
#print axioms energy_dissipation_newton_leibniz
#print axioms energy_monotone_decay
#print axioms witness_damped_is_energy_decay

end RelativisticVortexGW.Layer1