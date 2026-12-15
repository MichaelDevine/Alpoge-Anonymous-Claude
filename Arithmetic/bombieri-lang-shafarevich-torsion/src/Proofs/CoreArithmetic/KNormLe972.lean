import Mathlib
import Proofs.CoreArithmetic.KPolynomialRingsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs2978

open CoreArithmeticNs820

theorem norm_le_lem_972 (h0 : ConvexMeasureNs1902) {z : ℂ} (h1 : 12 ≤ z.im) :
    0 < ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ∧ ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ≤ 1 / 10 ^ 5 ∧ z.im * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ≤ 1 / 72 ∧
    16 / 25 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 4 ≤ ‖hasDerivDef_8 z‖ ^ 2 ∧ ‖hasDerivDef_8 z‖ ^ 2 ≤ 169 / 100 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 4 ∧
    ‖hasDerivDef_8 z‖ ^ 2 ≤ 1 ∧ ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 9 * ‖hasDerivDef_8 z‖ ^ 2 ∧
    ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 5 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 5 ∧ ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 2 ≤ 1 / 10 ^ 10 ∧
    ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 4 ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, -, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := matrix_linear_le_lem_4 h0 h1
  have artinGaloisDef_162 := exp_norm_le_lem_60 h1
  have norm_le_lem_508 := norm_le_lem_508 h1
  set E := ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ with hE
  have PolynomialRingsNs1206 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have E2 : E ^ 2 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ PolynomialRingsNs1206.le artinGaloisDef_162 2
    norm_num at this ⊢
    linarith
  have CoreArithmeticNs2568 : E ^ 4 ≤ 1 / 10 ^ 20 := by
    have := pow_le_pow_left₀ PolynomialRingsNs1206.le artinGaloisDef_162 4
    norm_num at this ⊢
    linarith
  have matrixLinearDef_216 : 16 / 25 * E ^ 4 ≤ ‖hasDerivDef_8 z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) matrix_linear_mem_lem_1776 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have combinatorics_graph_mem_lem_360 : ‖hasDerivDef_8 z‖ ^ 2 ≤ 169 / 100 * E ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) matrix_linear_ne_zero_lem_38 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have CoreArithmeticNs842 : E ^ 6 ≤ 1 / 10 ^ 9 * ‖hasDerivDef_8 z‖ ^ 2 := by
    have core_arithmetic_eq_lem_18972 : E ^ 6 = E ^ 2 * E ^ 4 := by ring
    have k := mul_le_mul_of_nonneg_right E2 (by positivity : (0 : ℝ) ≤ E ^ 4)
    have h_le_hyp_9898 : 0 ≤ E ^ 4 := by positivity
    linarith
  have h_le_hyp_12180 : E ^ 6 ≤ 1 / 10 ^ 5 * E ^ 5 := by
    have core_arithmetic_eq_lem_18972 : E ^ 6 = E * E ^ 5 := by ring
    have := mul_le_mul_of_nonneg_right artinGaloisDef_162 (by positivity : (0 : ℝ) ≤ E ^ 5)
    linarith
  exact ⟨PolynomialRingsNs1206, artinGaloisDef_162, norm_le_lem_508, matrixLinearDef_216, combinatorics_graph_mem_lem_360, by linarith, CoreArithmeticNs842, h_le_hyp_12180, E2, CoreArithmeticNs2568⟩

theorem norm_abs_le_lem_50 (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) : ‖z - (a : ℂ)‖ ≤ 1 + z.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_pos (show 0 < z.im by linarith)]
  linarith

theorem norm_le_of_abs_lem_38 (h0 : ConvexMeasureNs1902) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) * (coreArithmeticDef_14 z * coreArithmeticDef_14 z)‖ < 1 ∧ ‖(z - a) * coreArithmeticDef_2286 z * (hasDerivDef_8 z * hasDerivDef_8 z)‖ ≤ 1 / 4 := by
  obtain ⟨s0, q0, matrixLinearDef_936, hc, hsg, s1, s2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, a1, dl, pb⟩ := matrix_linear_le_lem_4 h0 h1
  obtain ⟨PolynomialRingsNs1206, artinGaloisDef_162, norm_le_lem_508, matrixLinearDef_216, combinatorics_graph_mem_lem_360, n1, CoreArithmeticNs842, h_le_hyp_12180, E2, CoreArithmeticNs2568⟩ := norm_le_lem_972 h0 h1
  have surjDef_24 := norm_abs_le_lem_50 a h1 h2
  set E := ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ with hE
  have n0 : 0 ≤ ‖hasDerivDef_8 z‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have p1 : ‖(core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) * (coreArithmeticDef_14 z * coreArithmeticDef_14 z)‖ * (‖coreArithmeticDef_2286 z‖ * ‖hasDerivDef_8 z‖ ^ 2) =
        ‖coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul]
      congr 1
      linear_combination (coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) * (coreArithmeticDef_14 z * hasDerivDef_8 z + 1)) * hc
    have m1 : 576 / 1000 * E ^ 5 ≤ ‖coreArithmeticDef_2286 z‖ * ‖hasDerivDef_8 z‖ ^ 2 := by
      have := mul_le_mul s1 matrixLinearDef_216 (by positivity) (norm_nonneg _)
      have matrix_linear_eq_lem_8308 : 9 / 10 * E * (16 / 25 * E ^ 4) = 576 / 1000 * E ^ 5 := by ring
      linarith
    have ArtinGaloisNs896 : 0 < E ^ 5 := by positivity
    by_contra k
    push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ ‖coreArithmeticDef_2286 z‖ * ‖hasDerivDef_8 z‖ ^ 2)
    linarith
  · have p2 : ‖(z - a) * coreArithmeticDef_2286 z * (hasDerivDef_8 z * hasDerivDef_8 z)‖ = ‖z - (a : ℂ)‖ * ‖coreArithmeticDef_2286 z‖ * ‖hasDerivDef_8 z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, sq]
    rw [p2]
    have linear_recurrence_eq_lem_486 : ‖z - (a : ℂ)‖ * ‖coreArithmeticDef_2286 z‖ ≤ (1 + z.im) * (11 / 10 * E) :=
      mul_le_mul surjDef_24 s2 (norm_nonneg _) (by linarith)
    have linear_recurrence_eq_lem_500 : (1 + z.im) * (11 / 10 * E) ≤ 1 := by nlinarith
    have linear_recurrence_eq_lem_320 := mul_le_mul (linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_500) (combinatorics_graph_mem_lem_360.trans (show 169 / 100 * E ^ 4 ≤ 1 / 4 by linarith)) n0
      (by norm_num)
    linarith

theorem norm_le_of_abs_lem_10 (h0 : ConvexMeasureNs1902) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖coreArithmeticDef_2286 z * hasDerivDef_8 z ^ 2 * (1 + (z - a) * coreArithmeticDef_1614 * (coreArithmeticDef_660 z / 6 + 2 / 3 * (coreArithmeticDef_1016 z / coreArithmeticDef_482 z)))‖ ≤ ‖hasDerivDef_8 z‖ ^ 2 / 10 := by
  obtain ⟨s0, q0, matrixLinearDef_936, hc, hsg, s1, s2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, a1, dl, pb⟩ := matrix_linear_le_lem_4 h0 h1
  obtain ⟨PolynomialRingsNs1206, artinGaloisDef_162, norm_le_lem_508, matrixLinearDef_216, combinatorics_graph_mem_lem_360, n1, CoreArithmeticNs842, h_le_hyp_12180, E2, CoreArithmeticNs2568⟩ := norm_le_lem_972 h0 h1
  have surjDef_24 := norm_abs_le_lem_50 a h1 h2
  set E := ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ with hE
  have n0 : 0 ≤ ‖hasDerivDef_8 z‖ ^ 2 := by positivity
  have matrix_linear_eq_lem_1684 := norm_ne_zero_lem_22
  have MatrixLinearNs1064 : E ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
  have m : ‖coreArithmeticDef_660 z / 6 + 2 / 3 * (coreArithmeticDef_1016 z / coreArithmeticDef_482 z)‖ ≤ 5 / 6 + 1 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖2 / 3 * (coreArithmeticDef_1016 z / coreArithmeticDef_482 z)‖ = 2 / 3 * ‖coreArithmeticDef_1016 z / coreArithmeticDef_482 z‖ := by
      rw [norm_mul]
      simp only [norm_div, Complex.norm_ofNat]
    rw [k, norm_div]
    simp only [Complex.norm_ofNat]
    have p1 := norm_le_lem_482 a1
    have p2 := norm_le_lem_482 dl
    linarith
  have WittSubspaceNs1172 : ‖1 + (z - a) * coreArithmeticDef_1614 * (coreArithmeticDef_660 z / 6 + 2 / 3 * (coreArithmeticDef_1016 z / coreArithmeticDef_482 z))‖ ≤ 1 + (1 + z.im) * (584 / 100) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have k := mul_le_mul (mul_le_mul surjDef_24 matrix_linear_eq_lem_1684 (norm_nonneg _) (by linarith)) m (norm_nonneg _) (by positivity)
    have linear_recurrence_eq_lem_500 : (1 + z.im) * 7 * (5 / 6 + 1 / 10 ^ 6) ≤ (1 + z.im) * (584 / 100) := by nlinarith
    linarith
  rw [norm_mul, norm_mul, norm_pow]
  have linear_recurrence_eq_lem_486 := mul_le_mul s2 WittSubspaceNs1172 (norm_nonneg _) (by positivity)
  have linear_recurrence_eq_lem_500 : 11 / 10 * E * (1 + (1 + z.im) * (584 / 100)) ≤ 1 / 10 := by nlinarith
  have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left (linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_500) n0
  linarith

end CoreArithmeticNs2978

end

end MatrixLinearNs610.K
