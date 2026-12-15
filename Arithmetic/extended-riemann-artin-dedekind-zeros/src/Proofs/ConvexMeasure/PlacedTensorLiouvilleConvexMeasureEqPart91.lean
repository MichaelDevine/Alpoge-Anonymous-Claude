module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {L : Type*} [CoreArithmeticExtendNs4 L] (hm : mass_2 L = 1)
include hm

theorem convex_measure_eq_zero_lem_532 (x : FilteredRingGrading L) : x.matrix_linear_eq_lem_3254.integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_802, hm]; ring

theorem convex_measure_eq_lem_6644 (x : FilteredRingGrading L) (c : ℝ) : (x.convex_measure_eq_lem_126 c).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 := by
  simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_lem_364, convex_measure_eq_zero_lem_802, hm]
  congr 1; ring

theorem convex_measure_eq_zero_lem_670 (x : FilteredRingGrading L) : x.matrix_linear_eq_lem_3254.matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 := by
  show x.matrix_linear_eq_lem_3254.convex_measure_eq_lem_126 (-x.matrix_linear_eq_lem_3254.integrable_integral_eq_of_tendsto_lem) = x.matrix_linear_eq_lem_3254
  rw [convex_measure_eq_zero_lem_532 hm, neg_zero, convex_measure_eq_lem_2798]

theorem convex_measure_eq_zero_lem_1124 (c : ℝ) : (const c : FilteredRingGrading L).matrix_linear_eq_lem_3254 = 0 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, card_sum_eq_lem_40, hm, ← convex_measure_eq_lem_6068, convex_measure_eq_lem_364,
    show c + -(c * 1) = 0 by ring, convex_measure_eq_lem_2798]

theorem convex_measure_eq_lem_3122 (x y : FilteredRingGrading L) : tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 x y - x.integrable_integral_eq_of_tendsto_lem * y.integrable_integral_eq_of_tendsto_lem := by
  simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_lem_1172, convex_measure_eq_lem_5708, convex_measure_eq_zero_lem_802, hm]
  ring

theorem convex_measure_eq_lem_4926 (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 - x.integrable_integral_eq_of_tendsto_lem ^ 2 := by
  rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_3122 hm]; ring

theorem convex_measure_le_lem_2794 (x y : FilteredRingGrading L) :
    dist x y ^ 2 = dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ^ 2 + (x.integrable_integral_eq_of_tendsto_lem - y.integrable_integral_eq_of_tendsto_lem) ^ 2 := by
  rw [abs_le_lem_16, abs_le_lem_16, convex_measure_eq_lem_4926 hm, convex_measure_eq_lem_4926 hm, convex_measure_eq_lem_3122 hm]; ring

theorem abs_le_lem_1176 (x y : FilteredRingGrading L) : dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ≤ dist x y := by
  have := convex_measure_le_lem_2794 hm x y
  nlinarith [dist_nonneg (x := x.matrix_linear_eq_lem_3254) (y := y.matrix_linear_eq_lem_3254), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.integrable_integral_eq_of_tendsto_lem - y.integrable_integral_eq_of_tendsto_lem)]

theorem convex_measure_le_lem_202 (x : FilteredRingGrading L) (c : ℝ) : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ dist x (const c) := by
  have h := abs_le_lem_1176 hm x (const c)
  rw [convex_measure_eq_zero_lem_1124 hm] at h
  exact h

theorem matrix_linear_le_lem_668 (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem x := by
  have h := convex_measure_le_lem_202 hm x 0
  rw [← convex_measure_eq_lem_6068, convex_measure_eq_lem_2798] at h
  exact h

theorem convex_measure_le_lem_2944 (x : FilteredRingGrading L) (c : ℝ) :
    dist x (const c) ^ 2 = norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + (x.integrable_integral_eq_of_tendsto_lem - c) ^ 2 := by
  rw [convex_measure_le_lem_2794 hm, convex_measure_eq_zero_lem_1124 hm, card_sum_eq_lem_40, hm, mul_one]
  rfl

theorem convex_measure_le_lem_3094 (x y : FilteredRingGrading L) :
    norm_integral_eq_of_measurable_lem (mid x y).matrix_linear_eq_lem_3254 ^ 2 ≤ (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2) / 2 - dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ^ 2 / 4 := by
  have h := tendsto_le_lem_12 x y (const ((x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem) / 2))
  rw [dist_comm _ x, dist_comm _ y, dist_comm _ (mid x y), convex_measure_le_lem_2944 hm, convex_measure_le_lem_2944 hm,
    convex_measure_le_lem_2944 hm, convex_measure_le_lem_2794 hm x y] at h
  nlinarith [sq_nonneg ((mid x y).integrable_integral_eq_of_tendsto_lem - (x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem) / 2)]

end FilteredRingGrading
end PlacedTensorLiouville
