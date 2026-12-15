module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart14

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

namespace CoreArithmeticNs3666
variable {X Y : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y]
open CoreArithmeticNs176

theorem core_arithmetic_eq_lem_8704 (z x y : X) : tensorLiouvilleDef_126 z (mid x y) = tensorLiouvilleDef_126 z (x ⊞₂ y) / 2 := by
  rw [convex_measure_le_lem_1232, convex_measure_eq_lem_5064]; push_cast; ring

theorem core_arithmetic_eq_lem_1054 (x y : X) : norm_integral_eq_of_measurable_lem (mid x y) ^ 2 = (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [convex_measure_le_lem_1232, convex_measure_eq_lem_6884, mul_pow, convex_measure_le_lem_3988, abs_le_lem_16]; push_cast; ring

theorem core_arithmetic_mem_lem_1168 {z x y : X} (e : tensorLiouvilleDef_126 z (x ⊞₂ y) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have det_eq_lem_278 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (polynomial_rings_eq_lem_2166 x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, abs_le_lem_16 z, core_arithmetic_eq_lem_8704, core_arithmetic_eq_lem_1054, e, abs_le_lem_16 z x, abs_le_lem_16 z y]; ring
  have flat := convex_measure_eq_lem_5480 (by norm_num) cn det_eq_lem_278 det_eq_lem_278
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [convex_measure_eq_lem_5090 x, convex_measure_eq_lem_5090 y, box, box, convex_measure_eq_zero_lem, mul_pow, mid, mid, flat]
  push_cast; ring

end CoreArithmeticNs3666

end PlacedTensorLiouville
