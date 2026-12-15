import Mathlib
import Proofs.CoreArithmetic.KNormLe972

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs2978

open CoreArithmeticNs820

theorem norm_le_of_abs_lem_20 (h0 : ConvexMeasureNs1902) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) + (z - a) * coreArithmeticDef_1614 * coreArithmeticDef_2286 z ^ 2 *
      ((core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) ^ 2 / 12 + 720 * hasDerivDef_8 z ^ 2)‖ ≤ ‖hasDerivDef_8 z‖ ^ 2 / 1000 := by
  obtain ⟨s0, q0, matrixLinearDef_936, hc, hsg, s1, s2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, a1, dl, pb⟩ := matrix_linear_le_lem_4 h0 h1
  obtain ⟨PolynomialRingsNs1206, artinGaloisDef_162, norm_le_lem_508, matrixLinearDef_216, combinatorics_graph_mem_lem_360, n1, CoreArithmeticNs842, h_le_hyp_12180, E2, CoreArithmeticNs2568⟩ := norm_le_lem_972 h0 h1
  have surjDef_24 := norm_abs_le_lem_50 a h1 h2
  have e2 : coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) + (z - a) * coreArithmeticDef_1614 * coreArithmeticDef_2286 z ^ 2 *
      ((core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) ^ 2 / 12 + 720 * hasDerivDef_8 z ^ 2) = coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) +
      (z - a) * coreArithmeticDef_1614 * ((coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z)) ^ 2 / 12 + 720 * (coreArithmeticDef_2286 z * hasDerivDef_8 z) ^ 2) := by ring
  rw [e2]
  set P := coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) with hP
  set E := ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ with hE
  set n := ‖hasDerivDef_8 z‖ ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  have matrix_linear_eq_lem_1684 := norm_ne_zero_lem_22
  have ArtinGaloisNs896 : 0 ≤ E ^ 5 := by positivity
  have pp : ‖P‖ ≤ E ^ 5 := by linarith
  have pp2 : ‖P‖ ^ 2 ≤ E ^ 10 := by
    have := pow_le_pow_left₀ (norm_nonneg _) pp 2
    rw [← pow_mul] at this
    exact this
  have artin_galois_ne_zero_lem_828 : E ^ 10 ≤ E ^ 2 * n := by
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left CoreArithmeticNs2568 (by positivity : (0 : ℝ) ≤ E ^ 6)
    have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left matrixLinearDef_216 (by positivity : (0 : ℝ) ≤ E ^ 2)
    have x1 : E ^ 10 = E ^ 6 * E ^ 4 := by ring
    have core_arithmetic_le_lem_5742 : E ^ 2 * (16 / 25 * E ^ 4) = 16 / 25 * E ^ 6 := by ring
    have E6 : 0 ≤ E ^ 6 := by positivity
    linarith
  have matrix_linear_eq_lem_5842 : ‖coreArithmeticDef_2286 z‖ ^ 2 * n ≤ 121 / 100 * E ^ 2 * n := by
    have := pow_le_pow_left₀ (norm_nonneg _) s2 2
    have k := mul_le_mul_of_nonneg_right this n0
    rw [mul_pow] at k
    norm_num at k ⊢
    linarith
  have core_arithmetic_le_lem_4728 : ‖P ^ 2 / 12 + 720 * (coreArithmeticDef_2286 z * hasDerivDef_8 z) ^ 2‖ ≤ 873 * E ^ 2 * n := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖720 * (coreArithmeticDef_2286 z * hasDerivDef_8 z) ^ 2‖ = 720 * (‖coreArithmeticDef_2286 z‖ ^ 2 * n) := by
      rw [norm_mul, norm_pow, norm_mul, mul_pow, hn]
      simp
    rw [k, norm_div, norm_pow]
    simp only [Complex.norm_ofNat]
    have h_le_hyp_2654 : 0 ≤ E ^ 2 * n := by positivity
    linarith
  have complexAnalyticDef_38 : (1 + z.im) * E ^ 2 ≤ 14 / 10 ^ 8 := by
    have x : (1 + z.im) * E ^ 2 = E * E + (z.im * E) * E := by ring
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_right artinGaloisDef_162 PolynomialRingsNs1206.le
    have linear_recurrence_eq_lem_500 := mul_le_mul norm_le_lem_508 artinGaloisDef_162 PolynomialRingsNs1206.le (by norm_num)
    linarith
  have k := mul_le_mul (mul_le_mul surjDef_24 matrix_linear_eq_lem_1684 (norm_nonneg _) (by linarith)) core_arithmetic_le_lem_4728 (norm_nonneg _) (by positivity)
  have linear_recurrence_eq_lem_372 : (1 + z.im) * 7 * (873 * E ^ 2 * n) ≤ 6111 * (14 / 10 ^ 8) * n := by
    have x : (1 + z.im) * 7 * (873 * E ^ 2 * n) = 6111 * ((1 + z.im) * E ^ 2) * n := by ring
    rw [x]
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have core_arithmetic_le_of_matrix_zmod_lem : ‖P + (z - a) * coreArithmeticDef_1614 * (P ^ 2 / 12 + 720 * (coreArithmeticDef_2286 z * hasDerivDef_8 z) ^ 2)‖ ≤
      ‖P‖ + ‖z - (a : ℂ)‖ * ‖coreArithmeticDef_1614‖ * ‖P ^ 2 / 12 + 720 * (coreArithmeticDef_2286 z * hasDerivDef_8 z) ^ 2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((z - (a : ℂ)) * coreArithmeticDef_1614), norm_mul (z - (a : ℂ)) coreArithmeticDef_1614]
  linarith

theorem norm_abs_le_lem_108 (h0 : ConvexMeasureNs1902) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    |(coreArithmeticDef_1614 * coreArithmeticDef_660 z / 6 * e).im| ≤ 105 / 100 * |e.re| + 140 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 * ‖e‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, -, -⟩ := matrix_linear_le_lem_4 h0 h1
  have e1 : coreArithmeticDef_1614 * coreArithmeticDef_660 z / 6 * e = coreArithmeticDef_1614 / 6 * e + coreArithmeticDef_1614 * (coreArithmeticDef_660 z - 1) / 6 * e := by ring
  rw [e1, Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [(polynomial_rings_eq_of_ideal_lem e).2.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
  have linear_recurrence_eq_lem_500 : |(coreArithmeticDef_1614 * (coreArithmeticDef_660 z - 1) / 6 * e).im| ≤ ‖coreArithmeticDef_1614‖ * ‖coreArithmeticDef_660 z - 1‖ / 6 * ‖e‖ := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_mul]
    simp
  have linear_recurrence_eq_lem_320 : ‖coreArithmeticDef_1614‖ * ‖coreArithmeticDef_660 z - 1‖ ≤ 7 * (120 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6) :=
    mul_le_mul norm_ne_zero_lem_22 a1 (norm_nonneg _) (by norm_num)
  have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_320 (norm_nonneg e)
  have p : Real.pi / 3 ≤ 105 / 100 := by linarith [Real.pi_lt_d2]
  have linear_recurrence_eq_lem_372 := mul_le_mul_of_nonneg_right p (abs_nonneg e.re)
  linarith

theorem norm_abs_le_lem_156 (h0 : ConvexMeasureNs1902) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    2 * |e.re| ≤ |(coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3) * e * hasDerivDef_8 z).im| +
        7 / 3 * (3800 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6) * ‖e‖ ∧
      2 * |e.im| ≤ |(coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3) * e * hasDerivDef_8 z).re| +
        7 / 3 * (3800 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6) * ‖e‖ := by
  obtain ⟨-, -, -, -, hsg, -, -, -, -, -, dl, -⟩ := matrix_linear_le_lem_4 h0 h1
  have hX : coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3) * e * hasDerivDef_8 z =
      -(coreArithmeticDef_1614 / 3) * e + -(coreArithmeticDef_1614 / 3) * ((coreArithmeticDef_1016 z / coreArithmeticDef_482 z - 1) * e) := by
    linear_combination (-(coreArithmeticDef_1614 / 3) * e) * hsg
  rw [hX]
  set u := -(coreArithmeticDef_1614 / 3) * ((coreArithmeticDef_1016 z / coreArithmeticDef_482 z - 1) * e) with hu
  have err : ‖u‖ ≤ 7 / 3 * (3800 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6) * ‖e‖ := by
    rw [hu, norm_mul, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have linear_recurrence_eq_lem_486 := mul_le_mul norm_ne_zero_lem_22 dl (norm_nonneg _) (by norm_num)
    have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 (norm_nonneg e)
    linarith
  have p2 : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  constructor
  · have k : -(2 * Real.pi / 3) * e.re = (-(coreArithmeticDef_1614 / 3) * e + u).im + -u.im := by
      rw [Complex.add_im, (polynomial_rings_eq_of_ideal_lem e).1]
      ring
    have linear_recurrence_eq_lem_500 : |-(2 * Real.pi / 3) * e.re| ≤ |(-(coreArithmeticDef_1614 / 3) * e + u).im| + |u.im| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at linear_recurrence_eq_lem_500
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.re)
    have := (Complex.abs_im_le_norm u).trans err
    linarith
  · have k : 2 * Real.pi / 3 * e.im = (-(coreArithmeticDef_1614 / 3) * e + u).re + -u.re := by
      rw [Complex.add_re, (polynomial_rings_eq_of_ideal_lem e).2.1]
      ring
    have linear_recurrence_eq_lem_500 : |2 * Real.pi / 3 * e.im| ≤ |(-(coreArithmeticDef_1614 / 3) * e + u).re| + |u.re| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at linear_recurrence_eq_lem_500
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.im)
    have := (Complex.abs_re_le_norm u).trans err
    linarith

theorem cond_2 (h0 : ConvexMeasureNs1902) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) * (coreArithmeticDef_14 z * coreArithmeticDef_14 z)‖ < 1 ∧ ‖(z - a) * coreArithmeticDef_2286 z * (hasDerivDef_8 z * hasDerivDef_8 z)‖ ≤ 1 / 4 ∧
    ∀ e : ℂ, |(coreArithmeticDef_1614 * coreArithmeticDef_660 z / 6 * e).im| +
      4 * (‖deriv (fun w => (w - a) * coreArithmeticDef_2286 w * (hasDerivDef_8 w * hasDerivDef_8 w)) z‖ +
        ‖deriv (fun w => (w - a) * coreArithmeticDef_2286 w * (core_arithmetic_le_lem_14 w - coreArithmeticDef_2204 w * hasDerivDef_8 w)) z‖) * ‖e‖ ≤
      2 * |(coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3) * e * hasDerivDef_8 z).im| +
        2 * ‖hasDerivDef_8 z‖ ^ 2 * |(coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3) * e * hasDerivDef_8 z).re| := by
  obtain ⟨c1, c2⟩ := norm_le_of_abs_lem_38 h0 a h1 h2
  refine ⟨c1, c2, fun e => ?_⟩
  obtain ⟨-, -, matrixLinearDef_936, -⟩ := matrix_linear_le_lem_4 h0 h1
  obtain ⟨-, -, -, -, -, n1, CoreArithmeticNs842, -⟩ := norm_le_lem_972 h0 h1
  have hz : z ∈ PolynomialRingsNs360.MatrixLinearNs4 := show 0 < z.im by linarith
  rw [(core_arithmetic_eq_lem_3242 h0 (a : ℂ) hz matrixLinearDef_936).deriv, (has_deriv_eq_lem_62 h0 (a : ℂ) hz matrixLinearDef_936).deriv]
  have mvpoly_poly_eq_lem_1986 := norm_le_of_abs_lem_10 h0 a h1 h2
  have polynomial_rings_eq_lem_4406 := norm_le_of_abs_lem_20 h0 a h1 h2
  have bL := norm_abs_le_lem_108 h0 h1 e
  obtain ⟨IsMvpolyPolyMvpolyLePred2, matrixLinearDef_1328⟩ := norm_abs_le_lem_156 h0 h1 e
  set E := ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ with hE
  set n := ‖hasDerivDef_8 z‖ ^ 2 with hn
  set IsCoreArithmeticLePred110 := 7 / 3 * (3800 * E ^ 6) with h_le_hyp_916
  have MatrixLinearNs996 : 0 ≤ ‖e‖ := norm_nonneg _
  have hAB : ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
  have n0 : 0 ≤ n := by positivity
  have det_ne_zero_lem_24 : 0 ≤ IsCoreArithmeticLePred110 := by positivity
  have matrix_eq_lem_630 : n * IsCoreArithmeticLePred110 ≤ IsCoreArithmeticLePred110 := mul_le_of_le_one_left det_ne_zero_lem_24 n1
  have hc : 140 * E ^ 6 + 4 * (n / 10 + n / 1000) + 2 * IsCoreArithmeticLePred110 + 2 * (n * IsCoreArithmeticLePred110) ≤ 41 / 100 * n := by
    rw [h_le_hyp_916] at matrix_eq_lem_630 ⊢
    linarith
  have h_le_hyp_2026 := mul_le_mul hc hAB MatrixLinearNs996 (by positivity)
  have hnA : n * |e.re| ≤ |e.re| := mul_le_of_le_one_left (abs_nonneg _) n1
  have hnB : 0 ≤ n * |e.im| := by positivity
  have hd := mul_le_mul_of_nonneg_right (add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) MatrixLinearNs996
  have x1 := mul_le_mul_of_nonneg_left matrixLinearDef_1328 (by positivity : (0 : ℝ) ≤ 2 * n)
  have PolynomialRingsNs498 := abs_nonneg e.re
  linarith

end CoreArithmeticNs2978

end

end MatrixLinearNs610.K
