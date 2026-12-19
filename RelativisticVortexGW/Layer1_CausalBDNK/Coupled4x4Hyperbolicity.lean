import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Layer 1 Extension (1/3): Non-Diagonal 4x4 Coupled Shear-Vortex Hyperbolicity
Formal proof of strict hyperbolicity and subluminal causality for the non-block-diagonal
4x4 BDNK + vortex-relaxation system with non-zero cross-coupling `γ_c = g_Ω * β_Ω > 0`:
  `P₃(w) = (w² - v_s²)(w - v_Ω) - γ_c w`.
Using the Intermediate Value Theorem (`intermediate_value_Icc`), we prove that for any
subluminal shear speed `0 < v_s < c`, vortex speed `|v_Ω| < c`, and weak coupling
`0 < γ_c` satisfying `γ_c * c < (c² - v_s²)(c - |v_Ω|)`, `P₃(w)` possesses three
distinct real roots `w₁ < w₂ < w₃` strictly inside `(-c, c)`.
-/

namespace RelativisticVortexGW.Layer1

open Set

/-- Parameters for the non-block-diagonal 4x4 coupled shear-vortex system. -/
structure Coupled4x4Params where
  c : ℝ           -- speed of light
  v_s : ℝ         -- bare shear front speed
  v_omega : ℝ     -- vortex relaxation front speed
  gamma_c : ℝ     -- cross-coupling product g_Ω * β_Ω > 0
  hc : 0 < c
  hvs_pos : 0 < v_s
  hvs_lt : v_s < c
  hv_omega_lt : |v_omega| < c
  hgamma_pos : 0 < gamma_c
  hweak_coupling : gamma_c * c < (c ^ 2 - v_s ^ 2) * (c - |v_omega|)

/-- Reduced cubic characteristic polynomial `P₃(w) = (w² - v_s²)(w - v_Ω) - γ_c w`
    for phase velocity `w = ω / k`. -/
def coupledCubicPoly (P : Coupled4x4Params) (w : ℝ) : ℝ :=
  (w ^ 2 - P.v_s ^ 2) * (w - P.v_omega) - P.gamma_c * w

lemma coupledCubicPoly_continuous (P : Coupled4x4Params) :
    Continuous (coupledCubicPoly P) := by
  unfold coupledCubicPoly
  continuity

lemma coupledCubicPoly_neg_c_lt_zero (P : Coupled4x4Params) :
    coupledCubicPoly P (-P.c) < 0 := by
  unfold coupledCubicPoly
  have h1 : |P.v_omega| < P.c := P.hv_omega_lt
  have h2 : -P.v_omega ≤ |P.v_omega| := neg_le_abs P.v_omega
  have h3 : 0 < P.c ^ 2 - P.v_s ^ 2 := by nlinarith [P.hc, P.hvs_pos, P.hvs_lt]
  have h4 : P.c - |P.v_omega| ≤ P.c + P.v_omega := by linarith
  have hprod : (P.c ^ 2 - P.v_s ^ 2) * (P.c - |P.v_omega|) ≤
      (P.c ^ 2 - P.v_s ^ 2) * (P.c + P.v_omega) :=
    mul_le_mul_of_nonneg_left h4 (le_of_lt h3)
  have hweak : P.gamma_c * P.c < (P.c ^ 2 - P.v_s ^ 2) * (P.c + P.v_omega) :=
    lt_of_lt_of_le P.hweak_coupling hprod
  linarith [show ((-P.c) ^ 2 - P.v_s ^ 2) * (-P.c - P.v_omega) - P.gamma_c * (-P.c) =
    P.gamma_c * P.c - (P.c ^ 2 - P.v_s ^ 2) * (P.c + P.v_omega) by ring]

lemma coupledCubicPoly_neg_vs_pos (P : Coupled4x4Params) :
    0 < coupledCubicPoly P (-P.v_s) := by
  unfold coupledCubicPoly
  have h : ((-P.v_s) ^ 2 - P.v_s ^ 2) * (-P.v_s - P.v_omega) - P.gamma_c * (-P.v_s) =
      P.gamma_c * P.v_s := by ring
  rw [h]
  exact mul_pos P.hgamma_pos P.hvs_pos

lemma coupledCubicPoly_pos_vs_neg (P : Coupled4x4Params) :
    coupledCubicPoly P P.v_s < 0 := by
  unfold coupledCubicPoly
  have h : (P.v_s ^ 2 - P.v_s ^ 2) * (P.v_s - P.v_omega) - P.gamma_c * P.v_s =
      -(P.gamma_c * P.v_s) := by ring
  rw [h]
  linarith [mul_pos P.hgamma_pos P.hvs_pos]

lemma coupledCubicPoly_pos_c_gt_zero (P : Coupled4x4Params) :
    0 < coupledCubicPoly P P.c := by
  unfold coupledCubicPoly
  have h2 : P.v_omega ≤ |P.v_omega| := le_abs_self P.v_omega
  have h3 : 0 < P.c ^ 2 - P.v_s ^ 2 := by nlinarith [P.hc, P.hvs_pos, P.hvs_lt]
  have h4 : P.c - |P.v_omega| ≤ P.c - P.v_omega := by linarith
  have hprod : (P.c ^ 2 - P.v_s ^ 2) * (P.c - |P.v_omega|) ≤
      (P.c ^ 2 - P.v_s ^ 2) * (P.c - P.v_omega) :=
    mul_le_mul_of_nonneg_left h4 (le_of_lt h3)
  have hweak : P.gamma_c * P.c < (P.c ^ 2 - P.v_s ^ 2) * (P.c - P.v_omega) :=
    lt_of_lt_of_le P.hweak_coupling hprod
  linarith

/-- Strict hyperbolicity & subluminal causality of the coupled 4x4 system:
    existence of three distinct real characteristic phase velocities `w₁ < w₂ < w₃`
    inside `(-c, c)` (`|w_i| < c` for `i = 1, 2, 3`). -/
theorem coupled_4x4_three_subluminal_real_roots (P : Coupled4x4Params) :
    ∃ w₁ w₂ w₃ : ℝ,
      -P.c < w₁ ∧ w₁ < -P.v_s ∧
      -P.v_s < w₂ ∧ w₂ < P.v_s ∧
      P.v_s < w₃ ∧ w₃ < P.c ∧
      coupledCubicPoly P w₁ = 0 ∧
      coupledCubicPoly P w₂ = 0 ∧
      coupledCubicPoly P w₃ = 0 := by
  have (coupledCubicPoly_continuous P).continuousOn := (coupledCubicPoly_continuous P).continuousOn
  -- Root 1 in (-c, -v_s)
  have h1_le : -P.c ≤ -P.v_s := by linarith [P.hvs_lt]
  have hmem1 : (0 : ℝ) ∈ Icc (coupledCubicPoly P (-P.c)) (coupledCubicPoly P (-P.v_s)) :=
    ⟨le_of_lt (coupledCubicPoly_neg_c_lt_zero P), le_of_lt (coupledCubicPoly_neg_vs_pos P)⟩
  obtain ⟨w₁, hw₁_mem, hw₁_root⟩ := intermediate_value_Icc h1_le (coupledCubicPoly_continuous P).continuousOn hmem1
  have hw₁_ne1 : w₁ ≠ -P.c := by
    intro h; rw [h] at hw₁_root; linarith [coupledCubicPoly_neg_c_lt_zero P]
  have hw₁_ne2 : w₁ ≠ -P.v_s := by
    intro h; rw [h] at hw₁_root; linarith [coupledCubicPoly_neg_vs_pos P]
  -- Root 2 in (-v_s, v_s)
  have h2_le : -P.v_s ≤ P.v_s := by linarith [P.hvs_pos]
  have hmem2 : (0 : ℝ) ∈ Icc (coupledCubicPoly P P.v_s) (coupledCubicPoly P (-P.v_s)) :=
    ⟨le_of_lt (coupledCubicPoly_pos_vs_neg P), le_of_lt (coupledCubicPoly_neg_vs_pos P)⟩
  obtain ⟨w₂, hw₂_mem, hw₂_root⟩ := intermediate_value_Icc' h2_le (coupledCubicPoly_continuous P).continuousOn hmem2
  have hw₂_ne1 : w₂ ≠ -P.v_s := by
    intro h; rw [h] at hw₂_root; linarith [coupledCubicPoly_neg_vs_pos P]
  have hw₂_ne2 : w₂ ≠ P.v_s := by
    intro h; rw [h] at hw₂_root; linarith [coupledCubicPoly_pos_vs_neg P]
  -- Root 3 in (v_s, c)
  have h3_le : P.v_s ≤ P.c := le_of_lt P.hvs_lt
  have hmem3 : (0 : ℝ) ∈ Icc (coupledCubicPoly P P.v_s) (coupledCubicPoly P P.c) :=
    ⟨le_of_lt (coupledCubicPoly_pos_vs_neg P), le_of_lt (coupledCubicPoly_pos_c_gt_zero P)⟩
  obtain ⟨w₃, hw₃_mem, hw₃_root⟩ := intermediate_value_Icc h3_le (coupledCubicPoly_continuous P).continuousOn hmem3
  have hw₃_ne1 : w₃ ≠ P.v_s := by
    intro h; rw [h] at hw₃_root; linarith [coupledCubicPoly_pos_vs_neg P]
  have hw₃_ne2 : w₃ ≠ P.c := by
    intro h; rw [h] at hw₃_root; linarith [coupledCubicPoly_pos_c_gt_zero P]
  refine ⟨w₁, w₂, w₃,
    lt_of_le_of_ne hw₁_mem.1 hw₁_ne1.symm,
    lt_of_le_of_ne hw₁_mem.2 hw₁_ne2,
    lt_of_le_of_ne hw₂_mem.1 hw₂_ne1.symm,
    lt_of_le_of_ne hw₂_mem.2 hw₂_ne2,
    lt_of_le_of_ne hw₃_mem.1 hw₃_ne1.symm,
    lt_of_le_of_ne hw₃_mem.2 hw₃_ne2,
    hw₁_root, hw₂_root, hw₃_root⟩

/-- Physical witness for coupled 4x4 shear-vortex system:
    `c = 1`, `v_s = 1/2`, `v_Ω = 1/4`, `γ_c = 1/8` (`1/8 < (3/4)*(3/4) = 9/16`). -/
theorem witness_coupled_4x4_hyperbolic :
    let P : Coupled4x4Params := {
      c := 1, v_s := 1 / 2, v_omega := 1 / 4, gamma_c := 1 / 8,
      hc := by norm_num, hvs_pos := by norm_num, hvs_lt := by norm_num,
      hv_omega_lt := by norm_num, hgamma_pos := by norm_num,
      hweak_coupling := by norm_num
    }
    ∃ w₁ w₂ w₃ : ℝ,
      -1 < w₁ ∧ w₁ < -1 / 2 ∧ -1 / 2 < w₂ ∧ w₂ < 1 / 2 ∧ 1 / 2 < w₃ ∧ w₃ < 1 ∧
      coupledCubicPoly P w₁ = 0 ∧ coupledCubicPoly P w₂ = 0 ∧ coupledCubicPoly P w₃ = 0 :=
  intro P
  simpa [P] using coupled_4x4_three_subluminal_real_roots P

#print axioms coupled_4x4_three_subluminal_real_roots
#print axioms witness_coupled_4x4_hyperbolic

end RelativisticVortexGW.Layer1