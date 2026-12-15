module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq1230

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3666
theorem convex_measure_eq_lem_2752 {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [CoreArithmeticNs3666 X]
    [CoreArithmeticNs176 X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C) (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (core_arithmetic_eq_lem_15176 : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ tensorLiouvilleDef_126 (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v core_arithmetic_eq_lem_15176
  have hn : ∀ u ∈ C, norm_integral_eq_of_measurable_lem (f u) = ‖u‖ := fun u hu => by rw [norm_integral_eq_of_measurable_lem, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, tensorLiouvilleDef_126 (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [tensorLiouvilleDef_126, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v core_arithmetic_eq_lem_15176 w hw
  have hb : norm_integral_eq_of_measurable_lem (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [convex_measure_le_lem_3988, hn v core_arithmetic_eq_lem_15176, hn w hw, hi v core_arithmetic_eq_lem_15176 w hw, norm_add_sq_real]; ring
  refine ⟨convex_measure_eq_lem_7478 (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (convex_measure_eq_zero_lem_728 _)) (le_of_eq ?_), hi v core_arithmetic_eq_lem_15176 w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v core_arithmetic_eq_lem_15176, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hn _ (hC a v core_arithmetic_eq_lem_15176), hn v core_arithmetic_eq_lem_15176, hi _ (hC a v core_arithmetic_eq_lem_15176) v core_arithmetic_eq_lem_15176, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end CoreArithmeticNs3666

end PlacedTensorLiouville
