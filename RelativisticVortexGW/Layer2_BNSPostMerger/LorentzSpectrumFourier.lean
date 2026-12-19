import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layer 2: Lorentzian Post-Merger Spectrum from Damped Fourier-Laplace Integral
Constructive evaluation of the improper Fourier cosine integral on `[0, +∞)`
`lim_{T → ∞} ∫₀ᵀ exp(-γ_eff t) cos(Δω t) dt = γ_eff / (γ_eff² + Δω²)`
via exact primitive `HasDerivAt`, Newton-Leibniz (`intervalIntegral`), and squeeze limit,
proving resonance broadening and peak suppression under conformal damping `φ² > 1`.
-/

namespace RelativisticVortexGW.Layer2

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- Damped cosine kernel `g(t) = exp(-γ t) * cos(Δω t)`. -/
noncomputable def dampedCosKernel (gamma domega t : ℝ) : ℝ :=
  Real.exp (-gamma * t) * Real.cos (domega * t)

/-- Exact antiderivative of `dampedCosKernel gamma domega` for `γ > 0`:
    `F(t) = exp(-γ t) / (γ² + Δω²) * (Δω sin(Δω t) - γ cos(Δω t))`. -/
noncomputable def dampedCosPrimitive (gamma domega t : ℝ) : ℝ :=
  (Real.exp (-gamma * t) / (gamma ^ 2 + domega ^ 2)) *
    (domega * Real.sin (domega * t) - gamma * Real.cos (domega * t))

theorem denom_pos_of_gamma_pos {gamma : ℝ} (domega : ℝ) (hgamma : 0 < gamma) :
    0 < gamma ^ 2 + domega ^ 2 := by
  nlinarith [sq_nonneg domega]

/-- Direct `HasDerivAt` verification that `F'(t) = exp(-γ t) cos(Δω t)`. -/
theorem hasDerivAt_dampedCosPrimitive
    {gamma : ℝ} (domega t : ℝ) (hgamma : 0 < gamma) :
    HasDerivAt (dampedCosPrimitive gamma domega) (dampedCosKernel gamma domega t) t := by
  have hexp : HasDerivAt (fun s => Real.exp (-gamma * s))
      (Real.exp (-gamma * t) * (-gamma)) t := by
    have hlin : HasDerivAt (fun s => -gamma * s) (-gamma) t := by
      simpa using (hasDerivAt_id t).const_mul (-gamma)
    exact (Real.hasDerivAt_exp (-gamma * t)).comp t hlin
  have hsin : HasDerivAt (fun s => Real.sin (domega * s))
      (Real.cos (domega * t) * domega) t := by
    have hlin : HasDerivAt (fun s => domega * s) domega t := by
      simpa using (hasDerivAt_id t).const_mul domega
    exact (Real.hasDerivAt_sin (domega * t)).comp t hlin
  have hcos : HasDerivAt (fun s => Real.cos (domega * s))
      (-Real.sin (domega * t) * domega) t := by
    have hlin : HasDerivAt (fun s => domega * s) domega t := by
      simpa using (hasDerivAt_id t).const_mul domega
    exact (Real.hasDerivAt_cos (domega * t)).comp t hlin
  have hosc : HasDerivAt
      (fun s => domega * Real.sin (domega * s) - gamma * Real.cos (domega * s))
      (domega * (Real.cos (domega * t) * domega) -
        gamma * (-Real.sin (domega * t) * domega)) t :=
    (hsin.const_mul domega).sub (hcos.const_mul gamma)
  have hprod : HasDerivAt (dampedCosPrimitive gamma domega)
      (((Real.exp (-gamma * t) * (-gamma)) / (gamma ^ 2 + domega ^ 2)) *
          (domega * Real.sin (domega * t) - gamma * Real.cos (domega * t)) +
        (Real.exp (-gamma * t) / (gamma ^ 2 + domega ^ 2)) *
          (domega * (Real.cos (domega * t) * domega) -
            gamma * (-Real.sin (domega * t) * domega))) t :=
    (hexp.div_const (gamma ^ 2 + domega ^ 2)).mul hosc
  have hdenom_ne : gamma ^ 2 + domega ^ 2 ≠ 0 :=
    ne_of_gt (denom_pos_of_gamma_pos domega hgamma)
  have halg :
      ((Real.exp (-gamma * t) * (-gamma)) / (gamma ^ 2 + domega ^ 2)) *
          (domega * Real.sin (domega * t) - gamma * Real.cos (domega * t)) +
        (Real.exp (-gamma * t) / (gamma ^ 2 + domega ^ 2)) *
          (domega * (Real.cos (domega * t) * domega) -
            gamma * (-Real.sin (domega * t) * domega)) =
      dampedCosKernel gamma domega t := by
    unfold dampedCosKernel
    field_simp
    ring
  rwa [halg] at hprod

theorem continuous_dampedCosKernel (gamma domega : ℝ) :
    Continuous (dampedCosKernel gamma domega) := by
  unfold dampedCosKernel
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Exact finite-horizon Fourier-Laplace integral on `[0, T]` via Fundamental Theorem of Calculus:
    `∫₀ᵀ exp(-γ t) cos(Δω t) dt = F(T) + γ / (γ² + Δω²)`. -/
theorem intervalIntegral_dampedCos
    {gamma : ℝ} (domega T : ℝ) (hgamma : 0 < gamma) :
    (∫ t in (0 : ℝ)..T, dampedCosKernel gamma domega t) =
      dampedCosPrimitive gamma domega T + gamma / (gamma ^ 2 + domega ^ 2) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (dampedCosPrimitive gamma domega) (dampedCosKernel gamma domega t) t :=
    fun t _ => hasDerivAt_dampedCosPrimitive domega t hgamma
  have hint : IntervalIntegrable (dampedCosKernel gamma domega) volume 0 T :=
    (continuous_dampedCosKernel gamma domega).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold dampedCosPrimitive
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub]
  ring

/-- Lorentzian spectral profile `L(γ, Δω) = γ / (γ² + Δω²)`. -/
noncomputable def lorentzianProfile (gamma domega : ℝ) : ℝ :=
  gamma / (gamma ^ 2 + domega ^ 2)

/-- Improper Fourier-Laplace integral convergence as `T → +∞`:
    `lim_{T → +∞} ∫₀ᵀ exp(-γ t) cos(Δω t) dt = γ / (γ² + Δω²)`. -/
theorem improper_fourier_dampedCos_tendsto
    {gamma : ℝ} (domega : ℝ) (hgamma : 0 < gamma) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, dampedCosKernel gamma domega t)
      atTop (nhds (lorentzianProfile gamma domega)) := by
  simp_rw [intervalIntegral_dampedCos domega _ hgamma]
  have h_zero : Tendsto (fun T : ℝ => dampedCosPrimitive gamma domega T) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := (|domega| + gamma) / (gamma ^ 2 + domega ^ 2)
    have hdenom_pos : 0 < gamma ^ 2 + domega ^ 2 := denom_pos_of_gamma_pos domega hgamma
    have hbound : ∀ T : ℝ, ‖dampedCosPrimitive gamma domega T‖ ≤ C * Real.exp (-gamma * T) := by
      intro T
      unfold dampedCosPrimitive
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.exp_pos (-gamma * T)), abs_of_pos hdenom_pos]
      have hosc_le : |domega * Real.sin (domega * T) - gamma * Real.cos (domega * T)| ≤
          |domega| + gamma := by
        calc
          |domega * Real.sin (domega * T) - gamma * Real.cos (domega * T)|
              ≤ |domega * Real.sin (domega * T)| + |gamma * Real.cos (domega * T)| :=
            abs_sub _ _
          _ = |domega| * |Real.sin (domega * T)| + |gamma| * |Real.cos (domega * T)| := by
            rw [abs_mul, abs_mul]
          _ ≤ |domega| * 1 + gamma * 1 := by
            rw [abs_of_pos hgamma]
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
          _ = |domega| + gamma := by ring
      have hmul : Real.exp (-gamma * T) / (gamma ^ 2 + domega ^ 2) *
          |domega * Real.sin (domega * T) - gamma * Real.cos (domega * T)| ≤
          Real.exp (-gamma * T) / (gamma ^ 2 + domega ^ 2) * (|domega| + gamma) :=
        mul_le_mul_of_nonneg_left hosc_le
          (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hdenom_pos))
      calc
        Real.exp (-gamma * T) / (gamma ^ 2 + domega ^ 2) *
            |domega * Real.sin (domega * T) - gamma * Real.cos (domega * T)|
            ≤ Real.exp (-gamma * T) / (gamma ^ 2 + domega ^ 2) * (|domega| + gamma) := hmul
        _ = C * Real.exp (-gamma * T) := by dsimp [C]; ring
    have hexp_lim : Tendsto (fun T : ℝ => C * Real.exp (-gamma * T)) atTop (nhds 0) := by
      have hneg_inf : Tendsto (fun T : ℝ => -gamma * T) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hgamma) tendsto_id
      have hexp0 : Tendsto (fun T : ℝ => Real.exp (-gamma * T)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg_inf
      simpa using hexp0.const_mul C
    exact squeeze_zero (fun T => norm_nonneg _) hbound hexp_lim
  unfold lorentzianProfile
  simpa using h_zero.add_const (gamma / (gamma ^ 2 + domega ^ 2))

/-- Resonant peak height `L(γ, 0) = 1 / γ` and conformal suppression `L(γ_eff, 0) < L(γ₀, 0)`
    for `γ_eff = γ₀ φ² > γ₀ > 0`. -/
theorem lorentzian_peak_suppression_of_phiSq_gt_one
    {gamma0 phiSq : ℝ} (hgamma0 : 0 < gamma0) (hphi : 1 < phiSq) :
    lorentzianProfile (gamma0 * phiSq) 0 < lorentzianProfile gamma0 0 := by
  unfold lorentzianProfile
  have hgeff : 0 < gamma0 * phiSq := mul_pos hgamma0 (lt_trans zero_lt_one hphi)
  have hgt : gamma0 < gamma0 * phiSq := by nlinarith
  have h1 : gamma0 * phiSq / ((gamma0 * phiSq) ^ 2 + 0 ^ 2) = 1 / (gamma0 * phiSq) := by
    have hne : gamma0 * phiSq ≠ 0 := ne_of_gt hgeff
    field_simp
    ring
  have h2 : gamma0 / (gamma0 ^ 2 + 0 ^ 2) = 1 / gamma0 := by
    have hne : gamma0 ≠ 0 := ne_of_gt hgamma0
    field_simp
    ring
  rw [h1, h2]
  exact one_div_lt_one_div_of_lt hgamma0 hgt

/-- Non-trivial analytical witness: HMNS mode with `γ₀ = 3`, `φ² = 4/3` (`γ_eff = 4`)
    evaluated at detuning `Δω = 3`, giving exact Fourier-Laplace spectral density
    `4 / (4² + 3²) = 4 / 25` and peak suppression `1 / 4 < 1 / 3`. -/
theorem witness_hmns_lorentzian_spectrum :
    let gamma0 : ℝ := 3
    let phiSq : ℝ := 4 / 3
    let gamma_eff : ℝ := gamma0 * phiSq
    let domega : ℝ := 3
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, dampedCosKernel gamma_eff domega t)
      atTop (nhds (4 / 25)) ∧
    lorentzianProfile gamma_eff 0 < lorentzianProfile gamma0 0 := by
  intro gamma0 phiSq gamma_eff domega
  refine ⟨?_, ?_⟩
  · have hlim := improper_fourier_dampedCos_tendsto (gamma := gamma_eff) domega (by norm_num [gamma_eff, gamma0, phiSq])
    have hval : lorentzianProfile gamma_eff domega = 4 / 25 := by
      unfold lorentzianProfile
      dsimp [gamma_eff, gamma0, phiSq, domega]
      norm_num
    rwa [hval] at hlim
  · exact lorentzian_peak_suppression_of_phiSq_gt_one (by norm_num) (by norm_num)

#print axioms hasDerivAt_dampedCosPrimitive
#print axioms intervalIntegral_dampedCos
#print axioms improper_fourier_dampedCos_tendsto
#print axioms lorentzian_peak_suppression_of_phiSq_gt_one
#print axioms witness_hmns_lorentzian_spectrum

end RelativisticVortexGW.Layer2