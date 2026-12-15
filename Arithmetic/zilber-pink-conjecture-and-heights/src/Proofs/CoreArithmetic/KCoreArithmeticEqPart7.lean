import Mathlib
import Proofs.CoreArithmetic.KNormLeAbs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs2978

open CoreArithmeticNs820

theorem core_arithmetic_eq_lem_18680 (z : ℂ) (a : ℝ) :
    coreArithmeticDef_14 z * Complex.exp (coreArithmeticDef_1614 * a / 3) = absDef_232 z * Complex.exp (coreArithmeticDef_1614 * (a - z) / 3) := by
  have x1 : PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ^ 2 = Complex.exp (coreArithmeticDef_1614 * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (coreArithmeticDef_1614 * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [coreArithmeticDef_1614]
    push_cast
    ring
  simp only [absDef_232]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem core_arithmetic_eq_lem_18642 (z : ℂ) (a : ℝ) : (coreArithmeticDef_1614 * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (coreArithmeticDef_1614 * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [coreArithmeticDef_1614]
  constructor <;> simp

theorem core_arithmetic_eq_of_has_deriv_lem_2 (h0 : ConvexMeasureNs1902) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(coreArithmeticDef_14 z * Complex.exp (coreArithmeticDef_1614 * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖coreArithmeticDef_14 z * Complex.exp (coreArithmeticDef_1614 * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := norm_le_lem_614 h0 h
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := core_arithmetic_eq_lem_18642 z a
  rw [core_arithmetic_eq_lem_18680]
  set w := Complex.exp (coreArithmeticDef_1614 * ((a : ℂ) - z) / 3) with hw
  have normSumDef_16 : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, abelianHeightsDef_260]
  have core_arithmetic_iff_lem_702 : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, abelianHeightsDef_260, complexAnalyticDef_38]
  have e : absDef_232 z * w = w + (absDef_232 z - 1) * w := by ring
  constructor
  · rw [e, Complex.add_re, core_arithmetic_iff_lem_702, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, normSumDef_16]
    have := mul_le_mul_of_nonneg_right p (Real.exp_pos (2 * Real.pi * z.im / 3)).le
    linarith
  · rw [norm_mul, normSumDef_16]
    have := norm_le_lem_482 p
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem exp_lt_of_abs_lem (h0 : ConvexMeasureNs1902) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1 / 8) (hy : 20 ≤ z.im) :
    0 < (coreArithmeticDef_14 z * Complex.exp (coreArithmeticDef_1614 * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := core_arithmetic_eq_of_has_deriv_lem_2 h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have core_arithmetic_ne_zero_lem_70 := Real.pi_gt_three
  have matrix_linear_le_lem_512 := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have linear_recurrence_eq_lem_486 : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have linear_recurrence_eq_lem_500 : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have linear_recurrence_eq_lem_320 : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 linear_recurrence_eq_lem_486).1 (abs_le.1 linear_recurrence_eq_lem_486).2
      linarith
    have linear_recurrence_eq_lem_844 : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [linear_recurrence_eq_lem_500]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have MatrixLinearNs1918 : 0 < R := Real.exp_pos _
  have ArtinGaloisNs1956 : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have linear_recurrence_eq_lem_500 := (abs_le.1 k).1
  have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left c MatrixLinearNs1918.le
  have witt_subspace_eq_lem_2668 := Real.exp_pos (8 * Real.pi)
  linarith

theorem core_arithmetic_eq_of_abs_lem_14 (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem core_arithmetic_eq_zero_lem_8 (h0 : ConvexMeasureNs1902) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (coreArithmeticDef_14 z * Complex.exp (coreArithmeticDef_1614 * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, combinatoricsGraphDef_234⟩ := core_arithmetic_eq_of_has_deriv_lem_2 h0 a hy
  have witt_subspace_eq_lem_2668 := Real.exp_pos (8 * Real.pi)
  have MatrixLinearNs1918 := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have witt_subspace_eq_lem_336 : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [core_arithmetic_eq_of_abs_lem_14 _ witt_subspace_eq_lem_336] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have witt_subspace_eq_lem_336 : z.im = 12 := by linarith
    have linear_recurrence_eq_lem_500 := (Complex.re_le_norm _).trans combinatoricsGraphDef_234
    rw [witt_subspace_eq_lem_336, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at linear_recurrence_eq_lem_500
    linarith

theorem core_arithmetic_le_lem_4218 (h0 : ConvexMeasureNs1902) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (coreArithmeticDef_14 z).re * (coreArithmeticDef_14 z).re + (coreArithmeticDef_14 z).im * (coreArithmeticDef_14 z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, matrix_linear_ne_zero_lem_38, -⟩ := matrix_linear_le_lem_4 h0 h
  obtain ⟨PolynomialRingsNs1206, artinGaloisDef_162, norm_le_lem_508, -⟩ := norm_le_lem_972 h0 h
  have e : (coreArithmeticDef_14 z).re * (coreArithmeticDef_14 z).re + (coreArithmeticDef_14 z).im * (coreArithmeticDef_14 z).im = ‖coreArithmeticDef_14 z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖coreArithmeticDef_14 z‖ * ‖hasDerivDef_8 z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖
  have matrix_linear_mem_lem_616 : z.im * ‖hasDerivDef_8 z‖ ≤ 1 := by
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left matrix_linear_ne_zero_lem_38 (show (0 : ℝ) ≤ z.im by linarith)
    have linear_recurrence_eq_lem_500 : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have linear_recurrence_eq_lem_320 := mul_le_mul norm_le_lem_508 artinGaloisDef_162 PolynomialRingsNs1206.le (by norm_num)
    nlinarith
  have polynomialRingsDef_754 : ‖hasDerivDef_8 z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (hasDerivDef_8 z)]
  have g1 : 1 ≤ ‖coreArithmeticDef_14 z‖ := by nlinarith [norm_nonneg (coreArithmeticDef_14 z), norm_nonneg (hasDerivDef_8 z)]
  have core_arithmetic_le_lem_1694 : z.im ≤ ‖coreArithmeticDef_14 z‖ := by nlinarith [norm_nonneg (coreArithmeticDef_14 z), norm_nonneg (hasDerivDef_8 z)]
  nlinarith

end CoreArithmeticNs2978

end

end MatrixLinearNs610.K
