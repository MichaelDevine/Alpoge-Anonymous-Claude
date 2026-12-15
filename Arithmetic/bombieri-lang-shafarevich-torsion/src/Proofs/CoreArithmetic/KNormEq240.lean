import Mathlib
import Proofs.CoreArithmetic.KCoreArithmeticLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs2978

open CoreArithmeticNs820

theorem norm_eq_lem_240 (z : ℂ) : (z / 6).im = z.im / 6 := by simp

theorem exp_norm_le_lem_24 (z : ℂ) : ‖PolynomialRingsNs360.complexAnalyticDef_42 z‖ = ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 := by
  rw [exp_norm_eq_lem_42, exp_norm_eq_lem_42, ← Real.exp_nat_mul, norm_eq_lem_240]
  congr 1
  push_cast
  ring

theorem exp_norm_le_lem_60 {z : ℂ} (h : 12 ≤ z.im) : ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ≤ 1 / 10 ^ 5 := by
  rw [exp_norm_eq_lem_42, Real.exp_neg, inv_eq_one_div, norm_eq_lem_240]
  apply one_div_le_one_div_of_le (by norm_num)
  have e1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * (z.im / 6)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 : (27 / 10 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  rw [Real.exp_one_pow] at e2
  have matrix_linear_eq_lem_9940 : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [matrix_linear_eq_lem_9940] at e2
  have matrix_linear_eq_lem_662 : (10 : ℝ) ^ 5 ≤ (27 / 10) ^ 12 := by norm_num
  linarith

theorem norm_le_lem_508 {z : ℂ} (h : 12 ≤ z.im) : z.im * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ≤ 1 / 72 := by
  have sumDef_200 : (0 : ℝ) ≤ z.im := by linarith
  have e1 : ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ≤ Real.exp (-z.im) := by
    rw [exp_norm_eq_lem_42, norm_eq_lem_240]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 := Real.pow_div_factorial_le_exp z.im sumDef_200 4
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f] at e2
  have matrix_linear_eq_lem_9940 : Real.exp (-z.im) * Real.exp z.im = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (-z.im)
  have k : z.im ^ 4 * Real.exp (-z.im) ≤ 24 := by
    have a := mul_le_mul_of_nonneg_left e2 p.le
    have b : z.im ^ 4 * Real.exp (-z.im) = 24 * (Real.exp (-z.im) * (z.im ^ 4 / 24)) := by ring
    rw [b]
    nlinarith
  have h_val_hyp_172 : (1728 : ℝ) ≤ z.im ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) h 3
    norm_num at this
    linarith
  have linear_recurrence_eq_lem_500 : z.im * Real.exp (-z.im) ≤ 1 / 72 := by
    have a := mul_le_mul_of_nonneg_left h_val_hyp_172 (mul_nonneg sumDef_200 p.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left e1 sumDef_200
  linarith

theorem norm_le_lem_740 (h0 : ConvexMeasureNs1902) {z : ℂ} (h : 12 ≤ z.im) :
    ‖coreArithmeticDef_660 z - 1‖ ≤ 120 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ∧ ‖coreArithmeticDef_482 z - 1‖ ≤ 1200 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ∧
    ‖coreArithmeticDef_1016 z - 1‖ ≤ 2520 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ∧ 9 / 10 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ≤ ‖coreArithmeticDef_2286 z‖ ∧
    ‖coreArithmeticDef_2286 z‖ ≤ 11 / 10 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ∧ ‖coreArithmeticDef_2286 z / PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) - 1‖ ≤ 10 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h0.2 z (by linarith)
  rw [exp_norm_le_lem_24] at a1 a2 a3 polynomial_rings_le_lem_1128
  have PolynomialRingsNs1206 := norm_nonneg (PolynomialRingsNs360.complexAnalyticDef_42 (z / 6))
  have q : 10 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ≤ 1 / 10 := by
    have := pow_le_pow_left₀ PolynomialRingsNs1206 (exp_norm_le_lem_60 h) 6
    norm_num at this
    linarith
  have t0 : PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have sum_eq_lem_1098 : ‖coreArithmeticDef_2286 z‖ = ‖coreArithmeticDef_2286 z / PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have mvpoly_poly_eq_lem_1986 := norm_le_lem_482 polynomial_rings_le_lem_1128
  have polynomial_rings_eq_lem_4406 := norm_le_lem_622 polynomial_rings_le_lem_1128
  refine ⟨a1, a2, a3, ?_, ?_, polynomial_rings_le_lem_1128⟩
  · rw [sum_eq_lem_1098]; exact mul_le_mul_of_nonneg_right (by linarith) PolynomialRingsNs1206
  · rw [sum_eq_lem_1098]; exact mul_le_mul_of_nonneg_right (by linarith) PolynomialRingsNs1206

theorem norm_le_lem_1204 {z : ℂ} (h : 12 ≤ z.im) : ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 30 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (exp_norm_le_lem_60 h) 6
  norm_num at this ⊢
  linarith

def absDef_232 (z : ℂ) : ℂ := coreArithmeticDef_14 z * PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ^ 2

theorem matrix_linear_mem_lem_16 (z : ℂ) : HasDerivAt (fun w => PolynomialRingsNs360.complexAnalyticDef_42 (w / 6)) (PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) * (coreArithmeticDef_1614 / 6)) z := by
  have k : HasDerivAt (fun w => PolynomialRingsNs360.complexAnalyticDef_42 (w / 6)) (Complex.exp (coreArithmeticDef_1614 * (z / 6)) * (coreArithmeticDef_1614 * (1 / 6))) z :=
    (((hasDerivAt_id z).div_const (6 : ℂ)).const_mul coreArithmeticDef_1614).cexp
  exact k.congr_deriv (by rw [show Complex.exp (coreArithmeticDef_1614 * (z / 6)) = PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) from rfl]; ring)

theorem norm_le_lem_614 (h0 : ConvexMeasureNs1902) {z : ℂ} (h : 12 ≤ z.im) : ‖absDef_232 z - 1‖ ≤ 1 / 100 := by
  obtain ⟨-, a2, -, s1, -, polynomial_rings_le_lem_1128⟩ := norm_le_lem_740 h0 h
  have q := norm_le_lem_1204 h
  have t0 : PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have CoreArithmeticNs3744 : 0 < ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : coreArithmeticDef_2286 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := coreArithmeticDef_2286 z / PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) with hs
  have sl := norm_le_lem_622 polynomial_rings_le_lem_1128
  have sh := norm_le_lem_482 polynomial_rings_le_lem_1128
  have h_ne_zero_hyp_944 : s ≠ 0 := div_ne_zero s0 t0
  have e : absDef_232 z - 1 = (coreArithmeticDef_482 z - 1 - (s - 1) * (s + 1)) / s ^ 2 := by
    simp only [absDef_232, coreArithmeticDef_14, hs]
    field_simp
    ring
  rw [e, norm_div, norm_pow]
  have n1 : ‖s + 1‖ ≤ 3 := by
    have := norm_add_le (s - 1) 2
    rw [show s - 1 + 2 = s + 1 by ring] at this
    simp only [Complex.norm_ofNat] at this
    linarith
  have polynomial_rings_not_lem_24 : ‖coreArithmeticDef_482 z - 1 - (s - 1) * (s + 1)‖ ≤ 1230 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 := by
    have := norm_sub_le (coreArithmeticDef_482 z - 1) ((s - 1) * (s + 1))
    rw [norm_mul] at this
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have convexMeasureDef_106 : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem has_deriv_prop_lem_30 (h0 : ConvexMeasureNs1902) {z : ℂ} (hz : z ∈ PolynomialRingsNs360.MatrixLinearNs4) :
    HasDerivAt absDef_232 (coreArithmeticDef_1614 / 3 * PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ^ 2 * (coreArithmeticDef_14 z - coreArithmeticDef_2286 z * coreArithmeticDef_2204 z)) z := by
  obtain ⟨-, -, -, -, -, d2, -⟩ := h0.1 z hz
  have k := d2.mul ((matrix_linear_mem_lem_16 z).pow 2)
  refine k.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

theorem norm_le_lem_42 (h0 : ConvexMeasureNs1902) {z : ℂ} (h : 12 ≤ z.im) :
    ‖coreArithmeticDef_1614 / 3 * PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ^ 2 * (coreArithmeticDef_14 z - coreArithmeticDef_2286 z * coreArithmeticDef_2204 z)‖ ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, a2, a3, s1, -, polynomial_rings_le_lem_1128⟩ := norm_le_lem_740 h0 h
  have q := norm_le_lem_1204 h
  have t0 : PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have CoreArithmeticNs3744 : 0 < ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : coreArithmeticDef_2286 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := coreArithmeticDef_2286 z / PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) with hs
  have sl := norm_le_lem_622 polynomial_rings_le_lem_1128
  have h_ne_zero_hyp_944 : s ≠ 0 := div_ne_zero s0 t0
  have e : coreArithmeticDef_1614 / 3 * PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ^ 2 * (coreArithmeticDef_14 z - coreArithmeticDef_2286 z * coreArithmeticDef_2204 z) = coreArithmeticDef_1614 / 3 * ((coreArithmeticDef_482 z - 1) - (coreArithmeticDef_1016 z - 1)) / s ^ 2 := by
    simp only [coreArithmeticDef_14, coreArithmeticDef_2204, hs]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_div]
  simp only [Complex.norm_ofNat]
  have polynomial_rings_not_lem_24 : ‖(coreArithmeticDef_482 z - 1) - (coreArithmeticDef_1016 z - 1)‖ ≤ 3720 * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ^ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have convexMeasureDef_106 : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  have t := norm_ne_zero_lem_22
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul t polynomial_rings_not_lem_24 (norm_nonneg _) (by linarith [norm_nonneg coreArithmeticDef_1614])
  nlinarith [norm_nonneg ((coreArithmeticDef_482 z - 1) - (coreArithmeticDef_1016 z - 1))]

end CoreArithmeticNs2978

end

end MatrixLinearNs610.K
