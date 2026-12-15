module
public import Proofs.CoreArithmetic.CoreArithmeticNs3222Base

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

theorem artin_galois_exists_lem_446 {R₀ a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (h_le_hyp_10326 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3) (h_lt_hyp_2170 : 0 ≤ rr) (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426) (h_le_hyp_1724 : 0 ≤ o) (h_le_hyp_1830 : o ≤ 1)
    (hC₁ : |C₁| ≤ K) : R₀ / (a * ρ) + C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ Θ ^ 6 := by
  subst ha
  have hT := b.artin_galois_le_lem_1846
  have val_fld_2864 := b.core_arithmetic_le_lem_58
  have val_fld_6406 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_11280 : 100 * T ≤ h := by linarith [b.prop_fld_1688, mul_le_mul_of_nonneg_right hT val_fld_2864.le]
  have h_le_hyp_3782 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_le_hyp_10326 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_step_hyp_37892 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.core_arithmetic_le_lem_686
  have h_le_hyp_9504 : 2 * K ^ 2 ≤ Θ := by linarith [b.prop_fld_1388, b.core_arithmetic_le_lem_1066, b.prop_fld_430, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have matrix_linear_exists_lem_1318 := Real.sqrt_nonneg (rr + 1)
  have polynomial_rings_eq_lem_2624 := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.prop_fld_420]
  have h_step_hyp_13734 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [polynomial_rings_eq_lem_2624] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.prop_fld_430]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_le_hyp_9504 (by linarith)
    nlinarith
  have h_eq_zero_hyp_132 : 0 ≤ T⁻¹ := inv_nonneg.mpr val_fld_2864.le
  have h_step_hyp_61424 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by linarith))
  have h_le_hyp_13038 : T⁻¹ ≤ 1 := by
    nlinarith [mul_inv_cancel₀ (ne_of_gt val_fld_2864), mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) h_eq_zero_hyp_132]
  have h_sqrt_hyp_24 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right h_step_hyp_13734 h_le_hyp_1724
  have h_abs_le_hyp_20 : K * T⁻¹ ≤ K * 1 := mul_le_mul_of_nonneg_left h_le_hyp_13038 hK0
  have h3 : 3 ≤ 7 / 5 * h * ρ := by nlinarith
  have hR : R₀ / (7 / 5 * h * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have h_le_hyp_7670 : K * Θ ^ 4 ≤ Θ * Θ ^ 4 := mul_le_mul_of_nonneg_right b.core_arithmetic_le_lem_522 (by positivity)
  have h_le_hyp_3244 : Θ ≤ Θ ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have h_norm_lt_hyp_22 : 16 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have matrix_linear_eq_lem_8308 : Θ * Θ ^ 4 = Θ ^ 5 := by ring
  have core_arithmetic_eq_lem_18972 : Θ * Θ ^ 5 = Θ ^ 6 := by ring
  nlinarith [b.core_arithmetic_le_lem_522]

theorem sqrt_le_of_abs_lem_4 {a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (h_le_hyp_10326 : 1 ≤ ρ) (h_lt_hyp_2170 : 0 ≤ rr) (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426)
    (h_le_hyp_1724 : 0 ≤ o) (hC₁ : |C₁| ≤ K) :
    C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (a * ρ)) ≤ Θ * o + T ^ (-(9 / 10 : ℝ)) := by
  subst ha
  have hT := b.artin_galois_le_lem_1846
  have val_fld_2864 := b.core_arithmetic_le_lem_58
  have val_fld_6406 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_11280 : 100 * T ≤ h := by linarith [b.prop_fld_1688, mul_le_mul_of_nonneg_right hT val_fld_2864.le]
  have h_le_hyp_3782 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_le_hyp_10326 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_step_hyp_37892 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.core_arithmetic_le_lem_686
  have h_le_hyp_9504 : 2 * K ^ 2 ≤ Θ := by linarith [b.prop_fld_1388, b.core_arithmetic_le_lem_1066, b.prop_fld_430, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have matrix_linear_exists_lem_1318 := Real.sqrt_nonneg (rr + 1)
  have polynomial_rings_eq_lem_2624 := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.prop_fld_420]
  have h_step_hyp_13734 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [polynomial_rings_eq_lem_2624] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.prop_fld_430]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_le_hyp_9504 (by linarith)
    nlinarith
  have h_eq_zero_hyp_132 : 0 ≤ T⁻¹ := inv_nonneg.mpr val_fld_2864.le
  have h_step_hyp_61424 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) ≤
      K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have h_sqrt_hyp_24 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right h_step_hyp_13734 h_le_hyp_1724
  have h_le_hyp_14488 : K * (1 / (7 / 5 * h * ρ)) ≤ K * (T⁻¹ / 2) := mul_le_mul_of_nonneg_left (hinv.trans h_step_hyp_37892.le) hK0
  have hs : Θ ≤ s := by simpa using b.core_arithmetic_le_lem_5556 (k := 1) (by norm_num)
  have det_eq_lem_132 : s ≤ s ^ 10000 := b.core_arithmetic_le_lem_892 (by norm_num)
  have h_le_hyp_13608 : s ^ 10000 = T ^ (1 / 10 : ℝ) := by rw [b.mvpoly_poly_submodule_eventually_lem]; norm_num
  have h_le_hyp_13340 : 2 * K ≤ Θ := by nlinarith [b.prop_fld_1388, b.core_arithmetic_le_lem_1066, b.prop_fld_430, b.prop_fld_420]
  have h_le_hyp_3906 : 2 * K * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) h_eq_zero_hyp_132
  have deriv_coeff_nat_deg_le_lem_6 : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]; norm_num
  have eK : K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) =
      K * Real.sqrt (rr + 1) * o + K * T⁻¹ + K * (1 / (7 / 5 * h * ρ)) := by ring
  have artin_galois_eq_lem_8148 : K * (T⁻¹ / 2) = K * T⁻¹ / 2 := by ring
  have h_le_hyp_13236 : 0 ≤ K * T⁻¹ := mul_nonneg hK0 h_eq_zero_hyp_132
  rw [deriv_coeff_nat_deg_le_lem_6]
  linarith

theorem core_arithmetic_le_lem_6620 {a ρ : ℝ} (ha : a = 7 / 5 * h) (h_le_hyp_10326 : 1 ≤ ρ) : 2 / (a * ρ) ≤ T⁻¹ := by
  subst ha
  have hT := b.artin_galois_le_lem_1846
  have val_fld_2864 := b.core_arithmetic_le_lem_58
  have val_fld_6406 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_11280 : 100 * T ≤ h := by linarith [b.prop_fld_1688, mul_le_mul_of_nonneg_right hT val_fld_2864.le]
  have h_le_hyp_3782 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_le_hyp_10326 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_step_hyp_37892 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  calc 2 / (7 / 5 * h * ρ) = 2 * (1 / (7 / 5 * h * ρ)) := by ring
    _ ≤ 2 * (T⁻¹ / 2) := by linarith
    _ = T⁻¹ := by ring

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base
