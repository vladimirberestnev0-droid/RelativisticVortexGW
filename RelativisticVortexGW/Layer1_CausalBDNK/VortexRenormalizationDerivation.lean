import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layer 1 Microscopic Derivation: Conformal Factor `φ²(ω) = 1 + κ ω²`
Constructive derivation of the quadratic frequency enhancement factor `φ²(ω) = 1 + κ ω²` from:
1. Period-averaged kinematic vorticity invariant `⟨Ω²⟩ = (A² / (2 v_s²)) ω²` in a strong-field
   stress-energy tensor expansion `T_eff = T_BDNK + α_Ω ⟨Ω²⟩ π`, evaluated via `HasDerivAt`
   and the Fundamental Theorem of Calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).
2. Onsager oddness of the retarded stress-energy spectral density `ρ(-ω) = -ρ(ω)` in the
   Kubo formula `η_eff(ω) = ρ(ω) / ω`, proving evenness `η_eff(-ω) = η_eff(ω)` and exact
   vanishing of the linear frequency derivative `η_eff'(0) = 0`.
-/

namespace RelativisticVortexGW.Layer1

open Real Set MeasureTheory intervalIntegral

/-- Microscopic vortex-tube and stress-energy coupling parameters. -/
structure MicroscopicVortexParams where
  A : ℝ         -- transverse velocity perturbation amplitude
  v_s : ℝ       -- characteristic shear propagation speed v_s > 0
  alpha_O : ℝ   -- strong-field stress-energy vorticity coupling α_Ω ≥ 0
  hv_s : 0 < v_s
  halpha : 0 ≤ alpha_O

/-- Derived microscopic coupling constant `κ = (α_Ω * A²) / (2 v_s²) ≥ 0`. -/
noncomputable def derivedKappa (V : MicroscopicVortexParams) : ℝ :=
  (V.alpha_O * V.A ^ 2) / (2 * V.v_s ^ 2)

theorem derivedKappa_nonneg (V : MicroscopicVortexParams) : 0 ≤ derivedKappa V := by
  unfold derivedKappa
  exact div_nonneg (mul_nonneg V.halpha (sq_nonneg V.A)) (by positivity)

/-- Exact antiderivative of `t ↦ (cos (ω * t))²` for `ω ≠ 0`:
    `F(t) = t / 2 + sin(2 ω t) / (4 ω)`. -/
noncomputable def cosSqPrimitive (omega t : ℝ) : ℝ :=
  t / 2 + Real.sin (2 * omega * t) / (4 * omega)

/-- Direct `HasDerivAt` verification that `F'(t) = (cos (ω * t))²` for `ω ≠ 0`. -/
theorem hasDerivAt_cosSqPrimitive {omega : ℝ} (t : ℝ) (homega : omega ≠ 0) :
    HasDerivAt (cosSqPrimitive omega) ((Real.cos (omega * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have hlin : HasDerivAt (fun s : ℝ => 2 * omega * s) (2 * omega) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * omega)
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (2 * omega * s))
      (Real.cos (2 * omega * t) * (2 * omega)) t :=
    (Real.hasDerivAt_sin (2 * omega * t)).comp t hlin
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (2 * omega * s) / (4 * omega))
      ((Real.cos (2 * omega * t) * (2 * omega)) / (4 * omega)) t :=
    hsin.div_const (4 * omega)
  have hsum : HasDerivAt (cosSqPrimitive omega)
      (1 / 2 + (Real.cos (2 * omega * t) * (2 * omega)) / (4 * omega)) t :=
    h1.add h2
  have hcos2 : Real.cos (2 * omega * t) = 2 * (Real.cos (omega * t)) ^ 2 - 1 := by
    have hmul : 2 * omega * t = 2 * (omega * t) := by ring
    rw [hmul, Real.cos_two_mul]
  have halg : 1 / 2 + (Real.cos (2 * omega * t) * (2 * omega)) / (4 * omega) =
      (Real.cos (omega * t)) ^ 2 := by
    rw [hcos2]
    field_simp
    ring
  rwa [halg] at hsum

/-- Exact period average of `(cos (ω * t))²` over one full oscillation period `T = 2π / ω` (`ω ≠ 0`):
    `(1 / T) * ∫₀ᵀ cos²(ω t) dt = 1 / 2`. -/
theorem period_average_cos_sq {omega : ℝ} (homega : omega ≠ 0) :
    let T : ℝ := 2 * Real.pi / omega
    (1 / T) * (∫ t in (0 : ℝ)..T, (Real.cos (omega * t)) ^ 2) = 1 / 2 := by
  intro T
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (cosSqPrimitive omega) ((Real.cos (omega * t)) ^ 2) t :=
    fun t _ => hasDerivAt_cosSqPrimitive t homega
  have hint : IntervalIntegrable (fun t => (Real.cos (omega * t)) ^ 2) volume 0 T :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold cosSqPrimitive
  have hargT : 2 * omega * T = 4 * Real.pi := by
    dsimp [T]
    field_simp
    ring
  have hsin4pi : Real.sin (4 * Real.pi) = 0 := by
    have h4 : (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
    rw [h4, Real.sin_add_two_pi, Real.sin_two_pi]
  simp only [zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero, hargT, hsin4pi]
  have hT_ne : T ≠ 0 := by
    dsimp [T]
    exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) homega
  field_simp

/-- Microscopic derivation of the conformal renormalization factor `φ²(ω) = 1 + κ ω²`:
    for a harmonic shear-vortex mode of amplitude `A`, dispersion wavenumber `k = ω / v_s`,
    and period-averaged vorticity square `⟨Ω²⟩ = A² k² * ((1/T) ∫₀ᵀ cos²(ω t) dt)`,
    the strong-field enhancement `1 + α_Ω ⟨Ω²⟩` equals `1 + κ ω²` with `κ = α_Ω A² / (2 v_s²)`. -/
theorem vorticity_renormalization_factor_derived
    (V : MicroscopicVortexParams) {omega : ℝ} (homega : omega ≠ 0) :
    let T : ℝ := 2 * Real.pi / omega
    let k : ℝ := omega / V.v_s
    let avg_omega_sq : ℝ :=
      V.A ^ 2 * k ^ 2 * ((1 / T) * (∫ t in (0 : ℝ)..T, (Real.cos (omega * t)) ^ 2))
    1 + V.alpha_O * avg_omega_sq = 1 + derivedKappa V * omega ^ 2 := by
  intro T k avg_omega_sq
  have havg : (1 / T) * (∫ t in (0 : ℝ)..T, (Real.cos (omega * t)) ^ 2) = 1 / 2 :=
    period_average_cos_sq homega
  dsimp [avg_omega_sq, k]
  rw [havg]
  unfold derivedKappa
  have hvs : V.v_s ≠ 0 := ne_of_gt V.hv_s
  field_simp

/-- Onsager symmetry of the Kubo viscosity `η_eff(ω) = ρ(ω) / ω`:
    if the retarded spectral density is odd (`ρ(-ω) = -ρ(ω)`), then `η_eff(-ω) = η_eff(ω)`
    for all `ω ≠ 0`. -/
theorem kubo_viscosity_even
    (rho : ℝ → ℝ) (hodd : ∀ omega : ℝ, rho (-omega) = -rho omega)
    (omega : ℝ) :
    rho (-omega) / (-omega) = rho omega / omega := by
  rw [hodd omega, neg_div_neg_eq]

/-- Vanishing of the linear frequency term in the Kubo expansion:
    if an even effective viscosity function `η_eff(-ω) = η_eff(ω)` is differentiable at `ω = 0`
    with derivative `d0`, then `d0 = 0`, ruling out `O(ω)` corrections and isolating `1 + κ ω²`. -/
theorem kubo_linear_term_vanishes
    (eta_eff : ℝ → ℝ) (heven : ∀ omega : ℝ, eta_eff (-omega) = eta_eff omega)
    {d0 : ℝ} (hderiv : HasDerivAt eta_eff d0 0) :
    d0 = 0 := by
  have hcomp : HasDerivAt (fun omega => eta_eff (-omega)) (d0 * (-1)) 0 := by
    have hneg : HasDerivAt (fun omega : ℝ => -omega) (-1) 0 := by
      simpa using hasDerivAt_neg (0 : ℝ)
    have h0 : HasDerivAt eta_eff d0 (-0) := by simpa using hderiv
    exact h0.comp 0 hneg
  have heq_fn : (fun omega => eta_eff (-omega)) = eta_eff := funext heven
  rw [heq_fn] at hcomp
  have huniq : d0 * (-1) = d0 := hcomp.unique hderiv
  linarith

/-- Non-trivial physical witness: relativistic vortex mode with amplitude `A = 1/2`,
    shear front speed `v_s = 1/2`, and strong-field coupling `α_Ω = 2`, yielding
    derived microscopic constant `κ = 1` and exact factor `1 + α_Ω ⟨Ω²⟩ = 1 + ω²` at `ω = 2`. -/
theorem witness_microscopic_vortex_renormalization :
    let V : MicroscopicVortexParams := {
      A := 1 / 2, v_s := 1 / 2, alpha_O := 2,
      hv_s := by norm_num,
      halpha := by norm_num
    }
    let omega : ℝ := 2
    let T : ℝ := 2 * Real.pi / omega
    let k : ℝ := omega / V.v_s
    let avg_omega_sq : ℝ :=
      V.A ^ 2 * k ^ 2 * ((1 / T) * (∫ t in (0 : ℝ)..T, (Real.cos (omega * t)) ^ 2))
    derivedKappa V = 1 ∧
    1 + V.alpha_O * avg_omega_sq = 5 := by
  intro V omega T k avg_omega_sq
  refine ⟨?_, ?_⟩
  · unfold derivedKappa; dsimp [V]; norm_num
  · have h := vorticity_renormalization_factor_derived V (omega := 2) (by norm_num)
    dsimp [avg_omega_sq, k, T, omega] at h ⊢
    rw [h]
    unfold derivedKappa
    dsimp [V]
    norm_num

#print axioms hasDerivAt_cosSqPrimitive
#print axioms period_average_cos_sq
#print axioms vorticity_renormalization_factor_derived
#print axioms kubo_viscosity_even
#print axioms kubo_linear_term_vanishes
#print axioms witness_microscopic_vortex_renormalization


/-- 1. Spatial curl-square derivation for a transverse harmonic shear-vortex mode
    `v_x(x) = 0`, `v_y(x) = A * sin(ω * t - k * x)`:
    proves `(∂_x v_y - ∂_x v_x)² = A² * k² * cos²(ω * t - k * x)` directly via `HasDerivAt`. -/
theorem vorticity_curl_sq_from_harmonic_velocity
    (A omega k t x : ℝ) :
    let vx : ℝ → ℝ := fun _ => 0
    let vy : ℝ → ℝ := fun s => A * Real.sin (omega * t - k * s)
    ∃ dvx dvy : ℝ,
      HasDerivAt vx dvx x ∧
      HasDerivAt vy dvy x ∧
      (dvy - dvx) ^ 2 = A ^ 2 * k ^ 2 * (Real.cos (omega * t - k * x)) ^ 2 := by
  intro vx vy
  have hvx : HasDerivAt vx 0 x := hasDerivAt_const x 0
  have harg : HasDerivAt (fun s => omega * t - k * s) (0 - k) x := by
    have h1 : HasDerivAt (fun _ : ℝ => omega * t) 0 x := hasDerivAt_const x (omega * t)
    have h2 : HasDerivAt (fun s : ℝ => k * s) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    exact h1.sub h2
  have hsin : HasDerivAt (fun s => Real.sin (omega * t - k * s))
      (Real.cos (omega * t - k * x) * (0 - k)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (omega * t - k * x)).comp x harg
  have hvy : HasDerivAt vy (A * (Real.cos (omega * t - k * x) * (0 - k))) x :=
    hsin.const_mul A
  refine ⟨0, A * (Real.cos (omega * t - k * x) * (0 - k)), hvx, hvy, ?_⟩
  ring

/-- 2. Strong-field Weyl-anomaly coupling law:
    when the stress-energy vorticity coupling `α_Ω = c_W * C² / ω₀²` is induced by a
    non-negative Weyl curvature invariant `C² ≥ 0` with anomaly coefficient `c_W ≥ 0`
    and characteristic curvature scale `ω₀ > 0`, the derived enhancement parameter
    `κ = (c_W * C² * A²) / (2 * ω₀² * v_s²)` is strictly non-negative (`κ ≥ 0`). -/
theorem weyl_curvature_vorticity_coupling
    {c_W weyl_sq omega0 A v_s : ℝ}
    (hcW : 0 ≤ c_W) (hweyl : 0 ≤ weyl_sq) (homega0 : 0 < omega0) (hv_s : 0 < v_s) :
    let V : MicroscopicVortexParams := {
      A := A,
      v_s := v_s,
      alpha_O := (c_W * weyl_sq) / omega0 ^ 2,
      hv_s := hv_s,
      halpha := div_nonneg (mul_nonneg hcW hweyl) (sq_nonneg omega0)
    }
    derivedKappa V = (c_W * weyl_sq * A ^ 2) / (2 * omega0 ^ 2 * v_s ^ 2) ∧
    0 ≤ derivedKappa V := by
  intro V
  refine ⟨?_, derivedKappa_nonneg V⟩
  unfold derivedKappa
  dsimp [V]
  have ho : omega0 ≠ 0 := ne_of_gt homega0
  have hv : v_s ≠ 0 := ne_of_gt hv_s
  field_simp

/-- 3. Second-order quadratic bound for an even Kubo viscosity function via double
    Fundamental Theorem of Calculus (`intervalIntegral`):
    if `η_eff'(0) = 0` and `|η_eff''(u)| ≤ M` on `[0, ω]` (`0 ≤ ω`), then
    `|η_eff(ω) - η_eff(0)| ≤ (M / 2) * ω²`, proving quadratic scaling `1 + κ ω²`. -/
theorem kubo_second_order_quadratic_bound
    (eta_eff eta_eff' eta_eff'' : ℝ → ℝ) {omega M : ℝ}
    (homega : 0 ≤ omega)
    (hd1 : ∀ s ∈ uIcc (0 : ℝ) omega, HasDerivAt eta_eff (eta_eff' s) s)
    (hd2 : ∀ u ∈ uIcc (0 : ℝ) omega, HasDerivAt eta_eff' (eta_eff'' u) u)
    (hcont1 : ContinuousOn eta_eff' (Icc 0 omega))
    (hcont2 : ContinuousOn eta_eff'' (Icc 0 omega))
    (h0 : eta_eff' 0 = 0)
    (hbound : ∀ u ∈ Icc (0 : ℝ) omega, |eta_eff'' u| ≤ M) :
    |eta_eff omega - eta_eff 0| ≤ (M / 2) * omega ^ 2 := by
  have hint1 : IntervalIntegrable eta_eff' volume 0 omega :=
    hcont1.intervalIntegrable_of_Icc homega
  have hslope : ∀ s ∈ Icc (0 : ℝ) omega, |eta_eff' s| ≤ M * s := by
    intro s hs
    have hs_nonneg : 0 ≤ s := hs.1
    have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) omega := Icc_subset_Icc_right hs.2
    have hd2_s : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt eta_eff' (eta_eff'' u) u := by
      intro u hu
      rw [uIcc_of_le hs_nonneg] at hu
      exact hd2 u (by rw [uIcc_of_le homega]; exact hsub hu)
    have hint2 : IntervalIntegrable eta_eff'' volume 0 s :=
      (hcont2.mono hsub).intervalIntegrable_of_Icc hs_nonneg
    have heq_s : eta_eff' s = ∫ u in (0 : ℝ)..s, eta_eff'' u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2_s hint2
      linarith
    rw [heq_s]
    calc
      |∫ u in (0 : ℝ)..s, eta_eff'' u|
          ≤ ∫ u in (0 : ℝ)..s, |eta_eff'' u| :=
            intervalIntegral.abs_integral_le_integral_abs hs_nonneg
      _ ≤ ∫ _u in (0 : ℝ)..s, M := by
            refine intervalIntegral.integral_mono_on hs_nonneg
              hint2.abs intervalIntegrable_const ?_
            intro u hu
            exact hbound u (hsub hu)
      _ = M * s := by simp [mul_comm]
  have heq_w : eta_eff omega - eta_eff 0 = ∫ s in (0 : ℝ)..omega, eta_eff' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hint1).symm
  rw [heq_w]
  have hlin_int : (∫ s in (0 : ℝ)..omega, M * s) = (M / 2) * omega ^ 2 := by
    have hprim : ∀ s ∈ uIcc (0 : ℝ) omega, HasDerivAt (fun x => (M / 2) * x ^ 2) (M * s) s := by
      intro s _
      have hp1 : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * s ^ (2 - 1) * 1) s :=
        (hasDerivAt_id s).pow 2
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa only [Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat] using hp1
      have hpm : HasDerivAt (fun x : ℝ => (M / 2) * x ^ 2) ((M / 2) * (2 * s)) s :=
        hp.const_mul (M / 2)
      have halg : (M / 2) * (2 * s) = M * s := by ring
      rwa [halg] at hpm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((continuous_const.mul continuous_id).intervalIntegrable 0 omega)]
    ring
  calc
    |∫ s in (0 : ℝ)..omega, eta_eff' s|
        ≤ ∫ s in (0 : ℝ)..omega, |eta_eff' s| :=
          intervalIntegral.abs_integral_le_integral_abs homega
    _ ≤ ∫ s in (0 : ℝ)..omega, M * s := by
          refine intervalIntegral.integral_mono_on homega
            hint1.abs ((continuous_const.mul continuous_id).intervalIntegrable 0 omega) ?_
          intro s hs
          exact hslope s hs
    _ = (M / 2) * omega ^ 2 := hlin_int

#print axioms vorticity_curl_sq_from_harmonic_velocity
#print axioms weyl_curvature_vorticity_coupling
#print axioms kubo_second_order_quadratic_bound

end RelativisticVortexGW.Layer1