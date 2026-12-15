import Mathlib
import Proofs.CoreArithmetic.KDerivEqDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs2978

open CoreArithmeticNs820

theorem polynomial_rings_eq_of_ideal_lem (e : ℂ) : (-(coreArithmeticDef_1614 / 3) * e).im = -(2 * Real.pi / 3) * e.re ∧
    (-(coreArithmeticDef_1614 / 3) * e).re = 2 * Real.pi / 3 * e.im ∧ (coreArithmeticDef_1614 / 6 * e).im = Real.pi / 3 * e.re := by
  simp only [coreArithmeticDef_1614]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | ring1 | (ring_nf; simp)

theorem matrix_linear_le_lem_4 (h0 : ConvexMeasureNs1902) {z : ℂ} (h : 12 ≤ z.im) :
    coreArithmeticDef_2286 z ≠ 0 ∧ coreArithmeticDef_482 z ≠ 0 ∧ coreArithmeticDef_14 z ≠ 0 ∧ coreArithmeticDef_14 z * hasDerivDef_8 z = 1 ∧ coreArithmeticDef_2286 z * coreArithmeticDef_2204 z * hasDerivDef_8 z = coreArithmeticDef_1016 z / coreArithmeticDef_482 z ∧
    9 / 10 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ≤ ‖coreArithmeticDef_2286 z‖ ∧ ‖coreArithmeticDef_2286 z‖ ≤ 11 / 10 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ∧
    4 / 5 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 2 ≤ ‖hasDerivDef_8 z‖ ∧ ‖hasDerivDef_8 z‖ ≤ 13 / 10 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 2 ∧
    ‖coreArithmeticDef_660 z - 1‖ ≤ 120 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ∧ ‖coreArithmeticDef_1016 z / coreArithmeticDef_482 z - 1‖ ≤ 3800 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ∧
    ‖coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z)‖ ≤ 4000 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, s1, s2, -⟩ := norm_le_lem_740 h0 h
  have q := norm_le_lem_1204 h
  set E := ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ with hE
  have PolynomialRingsNs1206 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have s0 : coreArithmeticDef_2286 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  have CoreArithmeticNs3418 : 0 ≤ E ^ 6 := by positivity
  have ql := norm_le_lem_622 a2
  have coeff_sum_mem_lem_80 := norm_le_lem_482 a2
  have h_eq_hyp_6750 : 99 / 100 ≤ ‖coreArithmeticDef_482 z‖ := by linarith
  have h_norm_le_hyp_8 : ‖coreArithmeticDef_482 z‖ ≤ 101 / 100 := by linarith
  have artinGaloisDef_94 : 0 < ‖coreArithmeticDef_482 z‖ := by linarith
  have q0 : coreArithmeticDef_482 z ≠ 0 := norm_pos_iff.1 artinGaloisDef_94
  have matrixLinearDef_936 : coreArithmeticDef_14 z ≠ 0 := div_ne_zero q0 (pow_ne_zero 2 s0)
  have hc : coreArithmeticDef_14 z * hasDerivDef_8 z = 1 := mul_inv_cancel₀ matrixLinearDef_936
  have matrixMatrixDef_106 : hasDerivDef_8 z = coreArithmeticDef_2286 z ^ 2 / coreArithmeticDef_482 z := by simp only [hasDerivDef_8, coreArithmeticDef_14, inv_div]
  have hsg : coreArithmeticDef_2286 z * coreArithmeticDef_2204 z * hasDerivDef_8 z = coreArithmeticDef_1016 z / coreArithmeticDef_482 z := by
    rw [matrixMatrixDef_106]
    simp only [coreArithmeticDef_2204]
    field_simp
  have nz : ‖hasDerivDef_8 z‖ = ‖coreArithmeticDef_2286 z‖ ^ 2 / ‖coreArithmeticDef_482 z‖ := by rw [matrixMatrixDef_106, norm_div, norm_pow]
  have d : ‖coreArithmeticDef_1016 z / coreArithmeticDef_482 z - 1‖ ≤ 3800 * E ^ 6 := by
    have e1 : coreArithmeticDef_1016 z / coreArithmeticDef_482 z - 1 = ((coreArithmeticDef_1016 z - 1) - (coreArithmeticDef_482 z - 1)) / coreArithmeticDef_482 z := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ artinGaloisDef_94]
    have := norm_sub_le (coreArithmeticDef_1016 z - 1) (coreArithmeticDef_482 z - 1)
    have := mul_le_mul_of_nonneg_left h_eq_hyp_6750 (by positivity : (0 : ℝ) ≤ 3800 * E ^ 6)
    linarith
  have hP : coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) = coreArithmeticDef_660 z - coreArithmeticDef_1016 z / coreArithmeticDef_482 z := by
    rw [mul_sub, ← mul_assoc, hsg]
    simp only [core_arithmetic_le_lem_14]
    field_simp
  have sl2 := pow_le_pow_left₀ (by positivity) s1 2
  have abs_mem_lem_350 := pow_le_pow_left₀ (by positivity) s2 2
  rw [mul_pow] at sl2 abs_mem_lem_350
  norm_num at sl2 abs_mem_lem_350
  refine ⟨s0, q0, matrixLinearDef_936, hc, hsg, s1, s2, ?_, ?_, a1, d, ?_⟩
  · rw [nz, le_div_iff₀ artinGaloisDef_94]
    have := mul_le_mul_of_nonneg_left h_norm_le_hyp_8 (by positivity : (0 : ℝ) ≤ 4 / 5 * E ^ 2)
    linarith
  · rw [nz, div_le_iff₀ artinGaloisDef_94]
    have := mul_le_mul_of_nonneg_left h_eq_hyp_6750 (by positivity : (0 : ℝ) ≤ 13 / 10 * E ^ 2)
    linarith
  · rw [hP]
    have := norm_sub_le (coreArithmeticDef_660 z - 1) (coreArithmeticDef_1016 z / coreArithmeticDef_482 z - 1)
    rw [show coreArithmeticDef_660 z - 1 - (coreArithmeticDef_1016 z / coreArithmeticDef_482 z - 1) = coreArithmeticDef_660 z - coreArithmeticDef_1016 z / coreArithmeticDef_482 z by ring] at this
    linarith

end CoreArithmeticNs2978

end

end MatrixLinearNs610.K
