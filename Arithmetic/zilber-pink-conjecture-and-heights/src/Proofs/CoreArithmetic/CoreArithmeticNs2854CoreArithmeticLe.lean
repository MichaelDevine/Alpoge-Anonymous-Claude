import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

theorem core_arithmetic_le_lem_6162 : IsCoreArithmeticEqPred458 := by
  intro X _ _ _ y z r e hr hd abelianHeightsDef_526 he
  have det_eq_lem_342 : norm_integral_eq_of_measurable_lem y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [abs_le_lem_16, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - norm_integral_eq_of_measurable_lem y / 2) * (e ^ 2 / r) := mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - norm_integral_eq_of_measurable_lem y), sq_nonneg (e ^ 2 / r)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
