module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {L : Type*} [CoreArithmeticExtendNs4 L] (hm : mass_2 L = 1)
include hm

theorem convex_measure_eq_zero_lem_532 (x : FilteredRingGrading L) : x.matrix_linear_eq_lem_3254.integrable_integral_eq_of_tendsto_lem = 0 := by rw [matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_802, hm]; ring

theorem convex_measure_eq_lem_6644 (x : FilteredRingGrading L) (c : ℝ) : (x.convex_measure_eq_lem_126 c).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 := by
  rw [matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, convex_measure_eq_lem_364, convex_measure_eq_zero_lem_802, hm]; congr 1; ring

theorem convex_measure_eq_zero_lem_670 (x : FilteredRingGrading L) : x.matrix_linear_eq_lem_3254.matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 := convex_measure_eq_lem_6644 hm x _

theorem convex_measure_eq_zero_lem_1124 (c : ℝ) : (const c : FilteredRingGrading L).matrix_linear_eq_lem_3254 = 0 := by
  rw [← convex_measure_eq_lem_6068, convex_measure_eq_lem_6644 hm, matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_854, neg_zero, convex_measure_eq_lem_2798]

theorem convex_measure_eq_lem_3122 (x y : FilteredRingGrading L) : tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 x y - x.integrable_integral_eq_of_tendsto_lem * y.integrable_integral_eq_of_tendsto_lem := by
  rw [show y.matrix_linear_eq_lem_3254 = y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem) from rfl, convex_measure_eq_lem_5708, convex_measure_eq_zero_lem_532 hm, matrix_linear_eq_lem_3254, convex_measure_eq_lem_1172]; ring

theorem convex_measure_eq_lem_4926 (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 - x.integrable_integral_eq_of_tendsto_lem ^ 2 := by
  rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_3122 hm, sq]

theorem convex_measure_le_lem_2794 (x y : FilteredRingGrading L) : dist x y ^ 2 = dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ^ 2 + (x.integrable_integral_eq_of_tendsto_lem - y.integrable_integral_eq_of_tendsto_lem) ^ 2 := by
  rw [abs_le_lem_16, abs_le_lem_16, convex_measure_eq_lem_4926 hm, convex_measure_eq_lem_4926 hm, convex_measure_eq_lem_3122 hm]; ring

theorem abs_le_lem_1176 (x y : FilteredRingGrading L) : dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [convex_measure_le_lem_2794 hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem convex_measure_le_lem_202 (x : FilteredRingGrading L) (c : ℝ) : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ dist x (const c) := by
  have := abs_le_lem_1176 hm x (const c)
  rwa [convex_measure_eq_zero_lem_1124 hm] at this

theorem matrix_linear_le_lem_668 (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem x := convex_measure_le_lem_202 hm x 0

theorem convex_measure_le_lem_2944 (x : FilteredRingGrading L) (c : ℝ) : dist x (const c) ^ 2 = norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + (x.integrable_integral_eq_of_tendsto_lem - c) ^ 2 := by
  rw [convex_measure_le_lem_2794 hm, convex_measure_eq_zero_lem_1124 hm, card_sum_eq_lem_40, hm, mul_one, norm_integral_eq_of_measurable_lem]

theorem convex_measure_le_lem_3094 (x y : FilteredRingGrading L) :
    norm_integral_eq_of_measurable_lem (mid x y).matrix_linear_eq_lem_3254 ^ 2 ≤ (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2) / 2 - dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ^ 2 / 4 := by
  have cn := convex_measure_le_lem_3406 x y (const ((x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, convex_measure_le_lem_2944 hm, convex_measure_le_lem_2944 hm, convex_measure_le_lem_2944 hm,
    convex_measure_le_lem_2794 hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((polynomial_rings_eq_lem_2166 x y (1 / 2)).integrable_integral_eq_of_tendsto_lem - (x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem) / 2)]

end FilteredRingGrading
end PlacedTensorLiouville
