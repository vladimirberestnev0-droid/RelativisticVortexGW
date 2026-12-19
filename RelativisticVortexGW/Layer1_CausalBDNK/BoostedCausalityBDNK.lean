import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Layer 1 Extension: Lorentz-Boosted BDNK Hyperbolicity & Stability (`v ≠ 0`)
Constructive derivation of the boosted shear dispersion polynomial under Lorentz
transformations `(ω', k') = γ_L (ω - v k, k - v ω / c²)`, strict non-negativity
of the quadratic discriminant `Δ ≥ 0` (proving purely real characteristic speeds and
absence of unstable modes), and relativistic velocity-addition causality `|w_±| ≤ c`.
-/

namespace RelativisticVortexGW.Layer1

/-- Relativistic boost and subluminal shear-speed parameters (`|v| < c`, `0 ≤ v_s ≤ c`). -/
structure BoostedBDNKParams where
  c : ℝ       -- speed of light
  v : ℝ       -- background fluid boost velocity
  v_s : ℝ     -- rest-frame conformal shear front speed (invariant under φ²(ω))
  hc : 0 < c
  hv_sub : |v| < c
  hvs_nonneg : 0 ≤ v_s
  hvs_sub : v_s ≤ c

lemma BoostedBDNKParams.v_sq_lt_c_sq (B : BoostedBDNKParams) : B.v ^ 2 < B.c ^ 2 := by
  have habs : |B.v| < |B.c| := by rw [abs_of_pos B.hc]; exact B.hv_sub
  exact sq_lt_sq.mpr habs

lemma BoostedBDNKParams.vs_sq_le_c_sq (B : BoostedBDNKParams) : B.v_s ^ 2 ≤ B.c ^ 2 := by
  nlinarith [B.hc, B.hvs_nonneg, B.hvs_sub]

/-- Lorentz-boosted dispersion polynomial `P_boost(ω, k) = (ω - v k)² - v_s² (k - v ω / c²)²`,
    obtained after dividing out `γ_L² > 0` from `ω'² - v_s² k'² = 0`. -/
noncomputable def boostedDispersionPoly (B : BoostedBDNKParams) (omega k : ℝ) : ℝ :=
  (omega - B.v * k) ^ 2 - B.v_s ^ 2 * (k - B.v * omega / B.c ^ 2) ^ 2

/-- Leading quadratic coefficient `A = 1 - v² v_s² / c⁴ > 0`. -/
noncomputable def boostedQuadA (B : BoostedBDNKParams) : ℝ :=
  1 - (B.v ^ 2 * B.v_s ^ 2) / B.c ^ 4

/-- Linear quadratic coefficient `B_coeff = -2 v (1 - v_s² / c²) k`. -/
noncomputable def boostedQuadB (B : BoostedBDNKParams) (k : ℝ) : ℝ :=
  -2 * B.v * (1 - B.v_s ^ 2 / B.c ^ 2) * k

/-- Constant quadratic coefficient `C = (v² - v_s²) k²`. -/
noncomputable def boostedQuadC (B : BoostedBDNKParams) (k : ℝ) : ℝ :=
  (B.v ^ 2 - B.v_s ^ 2) * k ^ 2

/-- Exact algebraic expansion of the boosted BDNK dispersion polynomial into quadratic form
    `A ω² + B(k) ω + C(k)`. -/
theorem boostedDispersionPoly_eq_quadratic (B : BoostedBDNKParams) (omega k : ℝ) :
    boostedDispersionPoly B omega k =
      boostedQuadA B * omega ^ 2 + boostedQuadB B k * omega + boostedQuadC B k := by
  unfold boostedDispersionPoly boostedQuadA boostedQuadB boostedQuadC
  have hc : B.c ≠ 0 := ne_of_gt B.hc
  field_simp
  ring

theorem boostedQuadA_pos (B : BoostedBDNKParams) : 0 < boostedQuadA B := by
  unfold boostedQuadA
  have hc4 : 0 < B.c ^ 4 := pow_pos B.hc 4
  rw [sub_pos, div_lt_one hc4]
  have hv2 : B.v ^ 2 < B.c ^ 2 := B.v_sq_lt_c_sq
  have hvs2 : B.v_s ^ 2 ≤ B.c ^ 2 := B.vs_sq_le_c_sq
  have h1 : B.v ^ 2 * B.v_s ^ 2 ≤ B.v ^ 2 * B.c ^ 2 :=
    mul_le_mul_of_nonneg_left hvs2 (sq_nonneg B.v)
  have h2 : B.v ^ 2 * B.c ^ 2 < B.c ^ 2 * B.c ^ 2 :=
    mul_lt_mul_of_pos_right hv2 (sq_pos_of_pos B.hc)
  calc
    B.v ^ 2 * B.v_s ^ 2 ≤ B.v ^ 2 * B.c ^ 2 := h1
    _ < B.c ^ 2 * B.c ^ 2 := h2
    _ = B.c ^ 4 := by ring

/-- Exact discriminant identity:
    `Δ = B(k)² - 4 A C(k) = 4 v_s² k² (1 - v² / c²)² ≥ 0`,
    guaranteeing real characteristic frequencies and absence of unstable modes for all `|v| < c`. -/
theorem boosted_discriminant_eq_and_nonneg (B : BoostedBDNKParams) (k : ℝ) :
    (boostedQuadB B k) ^ 2 - 4 * boostedQuadA B * boostedQuadC B k =
      4 * B.v_s ^ 2 * k ^ 2 * (1 - B.v ^ 2 / B.c ^ 2) ^ 2 ∧
    0 ≤ (boostedQuadB B k) ^ 2 - 4 * boostedQuadA B * boostedQuadC B k := by
  have hc : B.c ≠ 0 := ne_of_gt B.hc
  have hid :
      (boostedQuadB B k) ^ 2 - 4 * boostedQuadA B * boostedQuadC B k =
        4 * B.v_s ^ 2 * k ^ 2 * (1 - B.v ^ 2 / B.c ^ 2) ^ 2 := by
    unfold boostedQuadA boostedQuadB boostedQuadC
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  positivity

/-- Relativistic velocity-addition causality for boosted shear characteristics:
    both boosted characteristic speeds `w_± = (v ± v_s) / (1 ± v v_s / c²)` satisfy `|w_±| ≤ c`. -/
theorem boosted_characteristic_speeds_causal (B : BoostedBDNKParams) (sign : ℝ)
    (hsign : sign = 1 ∨ sign = -1) :
    |(B.v + sign * B.v_s) / (1 + sign * B.v * B.v_s / B.c ^ 2)| ≤ B.c := by
  have hc_pos : 0 < B.c := B.hc
  have hc2_pos : 0 < B.c ^ 2 := sq_pos_of_pos hc_pos
  have hdenom_pos : 0 < 1 + sign * B.v * B.v_s / B.c ^ 2 := by
    have hprod_lt : |sign * B.v * B.v_s| < B.c ^ 2 := by
      have habs_s : |sign| = 1 := by rcases hsign with rfl | rfl <;> simp
      calc
        |sign * B.v * B.v_s| = |sign| * |B.v| * |B.v_s| := by simp [abs_mul]
        _ = |B.v| * B.v_s := by rw [habs_s, one_mul, abs_of_nonneg B.hvs_nonneg]
        _ ≤ |B.v| * B.c := mul_le_mul_of_nonneg_left B.hvs_sub (abs_nonneg B.v)
        _ < B.c * B.c := mul_lt_mul_of_pos_right B.hv_sub hc_pos
        _ = B.c ^ 2 := by ring
    have hlow : -(B.c ^ 2) < sign * B.v * B.v_s := (abs_lt.mp hprod_lt).1
    rw [← div_self (ne_of_gt hc2_pos), ← add_div]
    exact div_pos (by linarith) hc2_pos
  rw [abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos, abs_le]
  have hv_lt : -B.c < B.v ∧ B.v < B.c := abs_lt.mp B.hv_sub
  have hvs_le : B.v_s ≤ B.c := B.hvs_sub
  have hvs_ge : 0 ≤ B.v_s := B.hvs_nonneg
  have h_identity_pos :
      B.c * (1 + sign * B.v * B.v_s / B.c ^ 2) - (B.v + sign * B.v_s) =
        (B.c - B.v) * (B.c - sign * B.v_s) / B.c := by
    have hc_ne : B.c ≠ 0 := ne_of_gt hc_pos
    field_simp
    ring
  have h_identity_neg :
      (B.v + sign * B.v_s) + B.c * (1 + sign * B.v * B.v_s / B.c ^ 2) =
        (B.c + B.v) * (B.c + sign * B.v_s) / B.c := by
    have hc_ne : B.c ≠ 0 := ne_of_gt hc_pos
    field_simp
    ring
  have h_fac1 : 0 ≤ B.c - sign * B.v_s := by
    rcases hsign with rfl | rfl <;> linarith
  have h_fac2 : 0 ≤ B.c + sign * B.v_s := by
    rcases hsign with rfl | rfl <;> linarith
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ (B.c + B.v) * (B.c + sign * B.v_s) / B.c :=
      div_nonneg (mul_nonneg (by linarith) h_fac2) (le_of_lt hc_pos)
    linarith
  · have hnonneg : 0 ≤ (B.c - B.v) * (B.c - sign * B.v_s) / B.c :=
      div_nonneg (mul_nonneg (by linarith) h_fac1) (le_of_lt hc_pos)
    linarith

/-- Non-trivial physical witness: relativistic fluid boosted at `v = 3/5 c` (`0.6 c`)
    with conformal shear front speed `v_s = 1/2 c` (`0.5 c`), giving:
    - positive discriminant `Δ = 4 * (1/4) * k² * (16/25)² = (256/625) k² ≥ 0`
    - exact boosted characteristic speeds `w_+ = (1.1)/(1.3) c = 11/13 c < c` and
      `w_- = (0.1)/(0.7) c = 1/7 c < c`. -/
theorem witness_boosted_bdnk_stability :
    let B : BoostedBDNKParams := {
      c := 1, v := 3 / 5, v_s := 1 / 2,
      hc := by norm_num,
      hv_sub := by norm_num,
      hvs_nonneg := by norm_num,
      hvs_sub := by norm_num
    }
    0 < boostedQuadA B ∧
    (boostedQuadB B 2) ^ 2 - 4 * boostedQuadA B * boostedQuadC B 2 = 1024 / 625 ∧
    |(B.v + 1 * B.v_s) / (1 + 1 * B.v * B.v_s / B.c ^ 2)| = 11 / 13 ∧
    |(B.v + (-1) * B.v_s) / (1 + (-1) * B.v * B.v_s / B.c ^ 2)| ≤ B.c := by
  intro B
  refine ⟨boostedQuadA_pos B, ?_, ?_, boosted_characteristic_speeds_causal B (-1) (Or.inr rfl)⟩
  · rw [(boosted_discriminant_eq_and_nonneg B 2).1]
    dsimp [B]
    norm_num
  · dsimp [B]
    norm_num

#print axioms boostedDispersionPoly_eq_quadratic
#print axioms boosted_discriminant_eq_and_nonneg
#print axioms boosted_characteristic_speeds_causal
#print axioms witness_boosted_bdnk_stability

end RelativisticVortexGW.Layer1