module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLe

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666

theorem CoreArithmeticNs3666.core_arithmetic_mem_lem_1008 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {J : Type*} {x x' : J → X}
    (matrix_linear_eq_lem_3368 : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, ConvexMeasureNs1122 (x i) (x' i) (x j) ∧ ConvexMeasureNs1122 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, CoreArithmeticNs488 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, ConvexMeasureNs1122 (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, ConvexMeasureNs1122 (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → ConvexMeasureNs1122 y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, convex_measure_eq_lem_2852 0, fun j => convex_measure_eq_zero_lem_1000 _ _, fun j => convex_measure_eq_zero_lem_1000 _ _, fun z _ => by simp [ConvexMeasureNs1122]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', convex_measure_eq_zero_lem_706 h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).abs_eq_lem_10 a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', matrix_le_lem_204⟩
    obtain ⟨h₁, h₂⟩ := convex_measure_eq_zero_lem_826 k h (matrix_le_lem_204 y hy) (matrix_le_lem_204 y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => ConvexMeasureNs1122.box (matrix_linear_eq_lem_3368 j) (hy j) (hw j), fun j => ConvexMeasureNs1122.box (matrix_linear_eq_lem_3368 j) (hy' j) (hw' j),
      fun z h => h₂ z (matrix_le_lem_204 z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact ConvexMeasureNs1122.convex_measure_eq_lem_5946 h (hz y hy) (hz w hw)
  · exact ⟨x' j, matrix_linear_eq_lem_3368 j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (convex_measure_eq_lem_5090 _ _).trans (matrix_linear_eq_lem_3368 j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem FilteredRingGrading.ConvexMeasureNs1104.core_arithmetic_mem_lem_708 {L : Type*} [CoreArithmeticExtendNs4 L] {J : Type} {x x' : J → FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureNs1104 x x') :
    ∃ 𝒦 : Set (FilteredRingGrading L), CoreArithmeticNs488 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, FilteredRingGrading.WittSubspacePointsNs4 (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := CoreArithmeticNs3666.core_arithmetic_mem_lem_1008 (x := x) (x' := x') h.matrix_linear_eq_lem_3368 fun i j =>
    ⟨((h.matrix_linear_eq_lem_3368 i).polynomial_rings_iff_lem_330 _).1 (h.polynomial_rings_prop_lem_2038 i j).1, ((h.matrix_linear_eq_lem_3368 i).polynomial_rings_iff_lem_330 _).1 (h.polynomial_rings_prop_lem_2038 i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.matrix_linear_eq_lem_3368 j).polynomial_rings_iff_lem_330 y).2 (h₃ j y hy)⟩

end PlacedTensorLiouville
