module
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem log_le_lem_1042 {P M CoreArithmeticNs2996 T h : ℝ} (matrix_eq_zero_lem_168 : 2 ≤ CoreArithmeticNs2996) (hT : 100 ≤ T) (hP0 : 0 ≤ P) (h_eq_hyp_5400 : P ≤ M)
    (hh : h ≤ P * ((1 / CoreArithmeticNs2996) * Real.log (1 / (1 / CoreArithmeticNs2996)) + 2 * (1 / CoreArithmeticNs2996) +
      ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹))) :
    2 * √h ≤ √M * (4 * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + 4 / T) := by
  have h_lt_hyp_1466 : 0 < CoreArithmeticNs2996 := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_log_le_hyp_1168 : Real.log 2 ≤ Real.log CoreArithmeticNs2996 := Real.log_le_log (by norm_num) matrix_eq_zero_lem_168
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have hx0 : 0 ≤ 10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996 := div_nonneg (by linarith) h_lt_hyp_1466.le
  have ha : (1 / CoreArithmeticNs2996) * Real.log (1 / (1 / CoreArithmeticNs2996)) + 2 * (1 / CoreArithmeticNs2996) ≤ 10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996 := by
    rw [one_div_one_div]
    have e : (1 / CoreArithmeticNs2996) * Real.log CoreArithmeticNs2996 + 2 * (1 / CoreArithmeticNs2996) = (Real.log CoreArithmeticNs2996 + 2) / CoreArithmeticNs2996 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) h_lt_hyp_1466.le
  have hb : (T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹ ≤ (1 / T) ^ 2 := by
    have h_le_hyp_11854 : Real.log (1 / (T ^ 8)⁻¹) = 8 * Real.log T := by
      rw [one_div, inv_inv, Real.log_pow]; norm_num
    have h_norm_hyp_30 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos val_fld_2864).trans (by linarith)
    have h5 : (100 : ℝ) ≤ T ^ 5 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    have core_arithmetic_eq_lem_23628 : 100 * T ≤ T ^ 6 := by
      have core_arithmetic_eq_lem_18972 : T ^ 6 = T * T ^ 5 := by ring
      rw [core_arithmetic_eq_lem_18972]; nlinarith
    have hs0 : 0 ≤ (T ^ 8)⁻¹ := by positivity
    have hy : (1 / T) ^ 2 = (T ^ 8)⁻¹ * T ^ 6 := by
      have hT' : T ≠ 0 := val_fld_2864.ne'
      field_simp
    rw [h_le_hyp_11854, hy]
    have hk : 8 * Real.log T + 2 ≤ T ^ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hs0]
  set x := √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) with h_step_hyp_6264
  have hxx : x ^ 2 = 10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996 := Real.sq_sqrt hx0
  have h_ne_zero_hyp_2016 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ 1 / T := by positivity
  have h_eq_hyp_1056 : 0 ≤ x ^ 2 + (1 / T) ^ 2 := by positivity
  have prop_fld_1538 : 0 ≤ M := hP0.trans h_eq_hyp_5400
  have hab : h ≤ M * (x ^ 2 + (1 / T) ^ 2) := by
    have hsum : (1 / CoreArithmeticNs2996) * Real.log (1 / (1 / CoreArithmeticNs2996)) + 2 * (1 / CoreArithmeticNs2996) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) ≤ x ^ 2 + (1 / T) ^ 2 := by
      rw [hxx]; linarith
    calc h ≤ _ := hh
      _ ≤ P * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_left hsum hP0
      _ ≤ M * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_right h_eq_hyp_5400 h_eq_hyp_1056
  have hsq : √h ≤ √M * (x + 1 / T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ x + 1 / T), ← Real.sqrt_mul prop_fld_1538]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg prop_fld_1538 (mul_nonneg h_ne_zero_hyp_2016 hy0)]
  have h_step_hyp_40234 : 0 ≤ √M := Real.sqrt_nonneg _
  have matrix_linear_eq_lem_662 : 4 / T = 4 * (1 / T) := by ring
  rw [matrix_linear_eq_lem_662]
  nlinarith [mul_nonneg h_step_hyp_40234 h_ne_zero_hyp_2016, mul_nonneg h_step_hyp_40234 hy0]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756
