module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.CoreArithmeticNs2382

theorem log_le_lem_454 {a G r ρ : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hra : r + ρ ≤ a) :
    a ^ 10 * G + 20 * (r + ρ + 1) * a * (1 + Real.log (a / (2 * a ^ 10 * G)⁻¹)) + r + 1 ≤ 2 * a ^ 10 * G := by
  have polynomial_rings_lt_lem_106 : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : a ≤ a ^ 1000 := le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num)
  have val_fld_2938 : 1 ≤ G := le_trans (le_trans polynomial_rings_lt_lem_106 deriv_coeff_nat_deg_le_lem_6) hG
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_le_hyp_11598 : (0 : ℝ) < a ^ 20 := by positivity
  have diff_on_diff_exists_lem_8 : Real.log (a / (2 * a ^ 10 * G)⁻¹) = Real.log 2 + 11 * Real.log a + Real.log G := by
    rw [div_inv_eq_mul]
    have e : a * (2 * a ^ 10 * G) = 2 * a ^ 11 * G := by ring
    rw [e, Real.log_mul (by positivity) h_ne_zero_hyp_1506.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hla : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have h_ne_zero_hyp_586 : 0 ≤ Real.log a := Real.log_nonneg polynomial_rings_lt_lem_106
  have h_eq_hyp_7112 : Real.log G ≤ G / a ^ 20 + 20 * a := by
    have e : Real.log G = Real.log (G / a ^ 20) + 20 * Real.log a := by
      rw [Real.log_div h_ne_zero_hyp_1506.ne' h_le_hyp_11598.ne', Real.log_pow]
      push_cast
      ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos h_ne_zero_hyp_1506 h_le_hyp_11598)
    rw [e]
    linarith
  have h_log_le_hyp_1068 : 0 ≤ Real.log G := Real.log_nonneg val_fld_2938
  set L := 1 + Real.log (a / (2 * a ^ 10 * G)⁻¹) with hL
  have h_le_hyp_4022 : 0 ≤ L := by
    rw [hL, diff_on_diff_exists_lem_8]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have h_ne_zero_hyp_1758 : L ≤ 2 + 31 * a + G / a ^ 20 := by
    rw [hL, diff_on_diff_exists_lem_8]
    linarith
  have hK : 20 * (r + ρ + 1) * a ≤ 40 * a ^ 2 := by nlinarith
  have s1 : 20 * (r + ρ + 1) * a * L ≤ 40 * a ^ 2 * L := mul_le_mul_of_nonneg_right hK h_le_hyp_4022
  have s2 : 40 * a ^ 2 * L ≤ 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) :=
    mul_le_mul_of_nonneg_left h_ne_zero_hyp_1758 (by positivity)
  have witt_subspace_eq_lem_2272 : 40 * a ^ 2 * (G / a ^ 20) ≤ G := by
    have e : 40 * a ^ 2 * (G / a ^ 20) = (40 / a ^ 18) * G := by
      field_simp
    rw [e]
    have h_step_hyp_41014 : 40 ≤ a ^ 18 := le_trans (by linarith) (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num))
    have hq : 40 / a ^ 18 ≤ 1 := (div_le_one (by positivity)).2 h_step_hyp_41014
    exact mul_le_of_le_one_left h_ne_zero_hyp_1506.le hq
  have witt_subspace_eq_lem_3180 : 40 * a ^ 2 * (2 + 31 * a) + a + 1 ≤ a ^ 4 := by
    have h3 : 0 ≤ a ^ 3 := by positivity
    have matrix_linear_eq_lem_662 : a ^ 4 = a * a ^ 3 := by ring
    have polynomial_rings_eq_lem_5864 : a ≤ a ^ 3 := le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num)
    have matrix_linear_eq_lem_2406 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ polynomial_rings_lt_lem_106 (by norm_num)
    have h_le_hyp_8016 : 1322 * a ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  have witt_subspace_le_lem_560 : a ^ 4 ≤ G := le_trans (pow_le_pow_right₀ polynomial_rings_lt_lem_106 (by norm_num)) hG
  have core_arithmetic_eq_lem_5898 : 2 * G ≤ a ^ 10 * G := by
    have : (2 : ℝ) ≤ a ^ 10 := le_trans (by linarith) (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num))
    exact mul_le_mul_of_nonneg_right this h_ne_zero_hyp_1506.le
  have e2 : 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) = 40 * a ^ 2 * (2 + 31 * a) + 40 * a ^ 2 * (G / a ^ 20) := by
    ring
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.CoreArithmeticNs2382
