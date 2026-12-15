import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville CoreArithmeticNs3666

namespace CoreArithmeticNs3130

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem core_arithmetic_eq_lem_9962 (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * norm_integral_eq_of_measurable_lem x ^ 2 - norm_integral_eq_of_measurable_lem y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, hc, tensorLiouvilleDef_126]
  ring

theorem core_arithmetic_le_lem_5352 (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ norm_integral_eq_of_measurable_lem x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y / 2 + e ^ 2 / c := by
  have h4 := core_arithmetic_eq_lem_9962 x y
  have hr : norm_integral_eq_of_measurable_lem y ≤ norm_integral_eq_of_measurable_lem x + dist y x := by
    have := dist_triangle y x 0
    unfold norm_integral_eq_of_measurable_lem
    linarith
  have core_arithmetic_exists_lem_828 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have polynomial_rings_eq_lem_1442 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y := by linarith
  have h_diff_on_diff_hyp_6 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA polynomial_rings_eq_lem_1442]
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end CoreArithmeticNs3130

theorem core_arithmetic_eq_lem_20186 : CoreArithmeticNs3130 := fun x y e c hd hc hx => by
  have := CoreArithmeticNs3130.core_arithmetic_le_lem_5352 x y e c hd hc hx
  linarith

end Arithmetic2.E.CoreArithmeticNs3914
