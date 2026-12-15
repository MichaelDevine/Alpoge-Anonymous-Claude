module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq1230Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3666
theorem convex_measure_eq_lem_2752 {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    [CoreArithmeticNs3666 X]
    [CoreArithmeticNs176 X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C)
      (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E}
      (core_arithmetic_eq_lem_15176 : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ tensorLiouvilleDef_126 (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v :=
  by
  have h_log_eq_hyp_24 : (0 : E) ∈ C := by simpa using hC 0 v core_arithmetic_eq_lem_15176
  have hn : ∀ u ∈ C, norm_integral_eq_of_measurable_lem (f u) = ‖u‖ := fun u hu => by
    rw [norm_integral_eq_of_measurable_lem, ← h0, hf u hu 0 h_log_eq_hyp_24, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, tensorLiouvilleDef_126 (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [tensorLiouvilleDef_126, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v core_arithmetic_eq_lem_15176 w hw
  refine ⟨?_, hi v core_arithmetic_eq_lem_15176 w hw, fun a => ?_⟩
  · have hs : norm_integral_eq_of_measurable_lem (f v ⊞₂ f w) = norm_integral_eq_of_measurable_lem (f (v + w)) := by
      have hb := convex_measure_le_lem_3988 (f v) (f w)
      rw [hn v core_arithmetic_eq_lem_15176, hn w hw, hi v core_arithmetic_eq_lem_15176 w hw] at hb
      rw [hn _ hvw, ← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (norm_nonneg _), hb, norm_add_sq_real]; ring
    refine convex_measure_eq_lem_7478 hs.ge (le_of_eq ?_)
    rw [hs, hn _ hvw, hi _ hvw v core_arithmetic_eq_lem_15176, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · have ha := hC a v core_arithmetic_eq_lem_15176
    have he := convex_measure_eq_lem_7478 (w := f ((a : ℝ) • v)) (x := a • f v) (y := 0) ?_ ?_
    · rwa [convex_measure_eq_lem_2852] at he
    · rw [convex_measure_eq_lem_2852, hn _ ha, convex_measure_eq_lem_6884, hn v core_arithmetic_eq_lem_15176, norm_smul, NNReal.norm_eq]
    · rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hi _ ha v core_arithmetic_eq_lem_15176, hn v core_arithmetic_eq_lem_15176,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact le_of_eq (by ring)
end CoreArithmeticNs3666

end PlacedTensorLiouville
