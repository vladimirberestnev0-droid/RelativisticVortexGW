import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Layer 2: BNS Post-Merger Hypermassive Neutron Star (HMNS) Quadrupole Frequency Shift
Constructive derivation of the damped quadrupole mode frequency
`ω_HMNS = √(ω₀² - γ_eff²)` directly from the second-order ODE
`h''(t) + 2 γ_eff h'(t) + ω₀² h(t) = 0` via `HasDerivAt`, together with a strict
downward frequency shift `ω_HMNS < ω_std` for conformal enhancement `φ² > 1`.
-/

namespace RelativisticVortexGW.Layer2

open Real

/-- Parameters of an underdamped HMNS quadrupolar oscillation mode (`0 < γ₀ ≤ γ_eff < ω₀`). -/
structure HMNSModeParams where
  omega0 : ℝ     -- bare inviscid quadrupole frequency ω₀
  gamma0 : ℝ     -- bare classical viscous damping rate γ₀
  phiSq : ℝ      -- conformal viscosity enhancement factor φ² ≥ 1 (phenomenological input)
  homega0 : 0 < omega0
  hgamma0 : 0 < gamma0
  hphiSq : 1 ≤ phiSq
  hunderdamped : gamma0 * phiSq < omega0

/-- Effective damping rate `γ_eff = γ₀ * φ²`. -/
def gammaEff (M : HMNSModeParams) : ℝ :=
  M.gamma0 * M.phiSq

theorem gammaEff_pos (M : HMNSModeParams) : 0 < gammaEff M :=
  mul_pos M.hgamma0 (lt_of_lt_of_le zero_lt_one M.hphiSq)

theorem gammaEff_ge_gamma0 (M : HMNSModeParams) : M.gamma0 ≤ gammaEff M := by
  unfold gammaEff
  nlinarith [M.hgamma0, M.hphiSq]

theorem gammaEff_gt_gamma0_of_phiSq_gt_one (M : HMNSModeParams) (hgt : 1 < M.phiSq) :
    M.gamma0 < gammaEff M := by
  unfold gammaEff
  nlinarith [M.hgamma0]

/-- Classical underdamped peak frequency `ω_std = √(ω₀² - γ₀²)`. -/
noncomputable def stdPeakFreq (M : HMNSModeParams) : ℝ :=
  Real.sqrt (M.omega0 ^ 2 - M.gamma0 ^ 2)

/-- Effective conformal HMNS peak frequency `ω_HMNS = √(ω₀² - γ_eff²)`. -/
noncomputable def hmnsPeakFreq (M : HMNSModeParams) : ℝ :=
  Real.sqrt (M.omega0 ^ 2 - (gammaEff M) ^ 2)

theorem hmnsPeakFreq_sq (M : HMNSModeParams) :
    (hmnsPeakFreq M) ^ 2 = M.omega0 ^ 2 - (gammaEff M) ^ 2 := by
  unfold hmnsPeakFreq
  have hnonneg : 0 ≤ M.omega0 ^ 2 - (gammaEff M) ^ 2 := by
    have h1 : 0 < gammaEff M := gammaEff_pos M
    have h2 : gammaEff M < M.omega0 := M.hunderdamped
    nlinarith
  exact Real.sq_sqrt hnonneg

theorem hmnsPeakFreq_pos (M : HMNSModeParams) : 0 < hmnsPeakFreq M := by
  unfold hmnsPeakFreq
  rw [Real.sqrt_pos]
  have h1 : 0 < gammaEff M := gammaEff_pos M
  have h2 : gammaEff M < M.omega0 := M.hunderdamped
  nlinarith

/-- Strict downward frequency shift `ω_HMNS < ω_std` whenever `φ² > 1`. -/
theorem conformal_hmns_frequency_shift_down
    (M : HMNSModeParams) (hgt : 1 < M.phiSq) :
    hmnsPeakFreq M < stdPeakFreq M := by
  unfold hmnsPeakFreq stdPeakFreq
  rw [Real.sqrt_lt_sqrt_iff]
  · have h1 : 0 < M.gamma0 := M.hgamma0
    have h2 : M.gamma0 < gammaEff M := gammaEff_gt_gamma0_of_phiSq_gt_one M hgt
    have h3 : gammaEff M < M.omega0 := M.hunderdamped
    nlinarith
  · have h1 : 0 < gammaEff M := gammaEff_pos M
    have h2 : gammaEff M < M.omega0 := M.hunderdamped
    nlinarith

/-- Explicit quadrupolar post-merger waveform `h(t) = A * exp(-γ_eff * t) * cos(ω_HMNS * t)`. -/
noncomputable def hmnsWaveform (M : HMNSModeParams) (A t : ℝ) : ℝ :=
  A * Real.exp (-gammaEff M * t) * Real.cos (hmnsPeakFreq M * t)

/-- First time derivative of `hmnsWaveform`. -/
noncomputable def hmnsWaveformDeriv (M : HMNSModeParams) (A t : ℝ) : ℝ :=
  -A * Real.exp (-gammaEff M * t) *
    (gammaEff M * Real.cos (hmnsPeakFreq M * t) +
      hmnsPeakFreq M * Real.sin (hmnsPeakFreq M * t))

/-- Direct `HasDerivAt` proof that `hmnsWaveformDeriv` is the exact derivative of `hmnsWaveform`. -/
theorem hasDerivAt_hmnsWaveform (M : HMNSModeParams) (A t : ℝ) :
    HasDerivAt (hmnsWaveform M A) (hmnsWaveformDeriv M A t) t := by
  have hexp : HasDerivAt (fun s => Real.exp (-gammaEff M * s))
      (Real.exp (-gammaEff M * t) * (-gammaEff M)) t := by
    have hlin : HasDerivAt (fun s => -gammaEff M * s) (-gammaEff M) t := by
      simpa using (hasDerivAt_id t).const_mul (-gammaEff M)
    exact (Real.hasDerivAt_exp (-gammaEff M * t)).comp t hlin
  have hcos : HasDerivAt (fun s => Real.cos (hmnsPeakFreq M * s))
      (-Real.sin (hmnsPeakFreq M * t) * hmnsPeakFreq M) t := by
    have hlin : HasDerivAt (fun s => hmnsPeakFreq M * s) (hmnsPeakFreq M) t := by
      simpa using (hasDerivAt_id t).const_mul (hmnsPeakFreq M)
    exact (Real.hasDerivAt_cos (hmnsPeakFreq M * t)).comp t hlin
  have hprod : HasDerivAt (hmnsWaveform M A)
      ((A * (Real.exp (-gammaEff M * t) * (-gammaEff M))) * Real.cos (hmnsPeakFreq M * t) +
        (A * Real.exp (-gammaEff M * t)) * (-Real.sin (hmnsPeakFreq M * t) * hmnsPeakFreq M)) t :=
    (hexp.const_mul A).mul hcos
  have halg :
      (A * (Real.exp (-gammaEff M * t) * (-gammaEff M))) * Real.cos (hmnsPeakFreq M * t) +
        (A * Real.exp (-gammaEff M * t)) * (-Real.sin (hmnsPeakFreq M * t) * hmnsPeakFreq M) =
      hmnsWaveformDeriv M A t := by
    unfold hmnsWaveformDeriv
    ring
  rwa [halg] at hprod

/-- Second-order ODE verification: `hmnsWaveform` satisfies
    `h''(t) + 2 γ_eff h'(t) + ω₀² h(t) = 0` for all `t ∈ ℝ`. -/
theorem damped_harmonic_ode_satisfied (M : HMNSModeParams) (A t : ℝ) :
    ∃ h'' : ℝ,
      HasDerivAt (hmnsWaveformDeriv M A) h'' t ∧
      h'' + 2 * gammaEff M * hmnsWaveformDeriv M A t + M.omega0 ^ 2 * hmnsWaveform M A t = 0 := by
  have hexp : HasDerivAt (fun s => Real.exp (-gammaEff M * s))
      (Real.exp (-gammaEff M * t) * (-gammaEff M)) t := by
    have hlin : HasDerivAt (fun s => -gammaEff M * s) (-gammaEff M) t := by
      simpa using (hasDerivAt_id t).const_mul (-gammaEff M)
    exact (Real.hasDerivAt_exp (-gammaEff M * t)).comp t hlin
  have hcos : HasDerivAt (fun s => Real.cos (hmnsPeakFreq M * s))
      (-Real.sin (hmnsPeakFreq M * t) * hmnsPeakFreq M) t := by
    have hlin : HasDerivAt (fun s => hmnsPeakFreq M * s) (hmnsPeakFreq M) t := by
      simpa using (hasDerivAt_id t).const_mul (hmnsPeakFreq M)
    exact (Real.hasDerivAt_cos (hmnsPeakFreq M * t)).comp t hlin
  have hsin : HasDerivAt (fun s => Real.sin (hmnsPeakFreq M * s))
      (Real.cos (hmnsPeakFreq M * t) * hmnsPeakFreq M) t := by
    have hlin : HasDerivAt (fun s => hmnsPeakFreq M * s) (hmnsPeakFreq M) t := by
      simpa using (hasDerivAt_id t).const_mul (hmnsPeakFreq M)
    exact (Real.hasDerivAt_sin (hmnsPeakFreq M * t)).comp t hlin
  have hcomb : HasDerivAt
      (fun s => gammaEff M * Real.cos (hmnsPeakFreq M * s) +
        hmnsPeakFreq M * Real.sin (hmnsPeakFreq M * s))
      (gammaEff M * (-Real.sin (hmnsPeakFreq M * t) * hmnsPeakFreq M) +
        hmnsPeakFreq M * (Real.cos (hmnsPeakFreq M * t) * hmnsPeakFreq M)) t :=
    (hcos.const_mul (gammaEff M)).add (hsin.const_mul (hmnsPeakFreq M))
  have hd2 : HasDerivAt (hmnsWaveformDeriv M A)
      ((-A * (Real.exp (-gammaEff M * t) * (-gammaEff M))) *
          (gammaEff M * Real.cos (hmnsPeakFreq M * t) +
            hmnsPeakFreq M * Real.sin (hmnsPeakFreq M * t)) +
        (-A * Real.exp (-gammaEff M * t)) *
          (gammaEff M * (-Real.sin (hmnsPeakFreq M * t) * hmnsPeakFreq M) +
            hmnsPeakFreq M * (Real.cos (hmnsPeakFreq M * t) * hmnsPeakFreq M))) t :=
    (hexp.const_mul (-A)).mul hcomb
  refine ⟨_, hd2, ?_⟩
  unfold hmnsWaveformDeriv hmnsWaveform
  have hfreq_sq : (hmnsPeakFreq M) ^ 2 = M.omega0 ^ 2 - (gammaEff M) ^ 2 := hmnsPeakFreq_sq M
  calc
    (-A * (Real.exp (-gammaEff M * t) * (-gammaEff M))) *
          (gammaEff M * Real.cos (hmnsPeakFreq M * t) +
            hmnsPeakFreq M * Real.sin (hmnsPeakFreq M * t)) +
        (-A * Real.exp (-gammaEff M * t)) *
          (gammaEff M * (-Real.sin (hmnsPeakFreq M * t) * hmnsPeakFreq M) +
            hmnsPeakFreq M * (Real.cos (hmnsPeakFreq M * t) * hmnsPeakFreq M)) +
      2 * gammaEff M * (-A * Real.exp (-gammaEff M * t) *
        (gammaEff M * Real.cos (hmnsPeakFreq M * t) +
          hmnsPeakFreq M * Real.sin (hmnsPeakFreq M * t))) +
      M.omega0 ^ 2 * (A * Real.exp (-gammaEff M * t) * Real.cos (hmnsPeakFreq M * t))
      = A * Real.exp (-gammaEff M * t) * Real.cos (hmnsPeakFreq M * t) *
          (M.omega0 ^ 2 - (gammaEff M) ^ 2 - (hmnsPeakFreq M) ^ 2) := by ring
    _ = 0 := by rw [hfreq_sq]; ring

/-- Non-trivial physical witness: HMNS mode with `ω₀ = 5`, `γ₀ = 3`, `φ² = 4/3` (`γ_eff = 4`),
    shifting the peak frequency strictly downward from `ω_std = 4` to `ω_HMNS = 3 < 4`
    and satisfying the second-order quadrupole ODE identically. -/
theorem witness_hmns_quadrupole_shift :
    let M : HMNSModeParams := {
      omega0 := 5, gamma0 := 3, phiSq := 4 / 3,
      homega0 := by norm_num,
      hgamma0 := by norm_num,
      hphiSq := by norm_num,
      hunderdamped := by norm_num
    }
    stdPeakFreq M = 4 ∧
    hmnsPeakFreq M = 3 ∧
    hmnsPeakFreq M < stdPeakFreq M ∧
    (∀ t : ℝ, ∃ h'' : ℝ,
      HasDerivAt (hmnsWaveformDeriv M 2) h'' t ∧
      h'' + 2 * gammaEff M * hmnsWaveformDeriv M 2 t + M.omega0 ^ 2 * hmnsWaveform M 2 t = 0) := by
  intro M
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold stdPeakFreq
    dsimp [M]
    have h16 : (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  · unfold hmnsPeakFreq gammaEff
    dsimp [M]
    have h9 : (5 : ℝ) ^ 2 - (3 * (4 / 3)) ^ 2 = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  · exact conformal_hmns_frequency_shift_down M (by norm_num)
  · intro t
    exact damped_harmonic_ode_satisfied M 2 t

#print axioms conformal_hmns_frequency_shift_down
#print axioms hasDerivAt_hmnsWaveform
#print axioms damped_harmonic_ode_satisfied
#print axioms witness_hmns_quadrupole_shift

end RelativisticVortexGW.Layer2