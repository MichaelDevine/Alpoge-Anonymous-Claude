module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

theorem measurable_le_lem_40 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : core_arithmetic_prop_of_matrix_lem j I m μ ≤ 1 := by
  unfold core_arithmetic_prop_of_matrix_lem
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem convex_measure_lt_of_measurable_lem {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : ConvexMeasureNs1910 n (core_arithmetic_prop_of_matrix_lem j I) := by
  refine ⟨fun m => ?_, ⟨1, measurable_le_lem_40 j I⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold core_arithmetic_prop_of_matrix_lem
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold core_arithmetic_prop_of_matrix_lem
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | simp
  · simp only [core_arithmetic_prop_of_matrix_lem, ite_eq_right_iff]
    intro h
    omega

theorem convex_measure_eq_zero_lem_58 (I : Set ℝ) : core_arithmetic_prop_of_matrix_lem 0 I = 0 := by
  funext m
  simp [core_arithmetic_prop_of_matrix_lem]

end AnalyticZeroFree
