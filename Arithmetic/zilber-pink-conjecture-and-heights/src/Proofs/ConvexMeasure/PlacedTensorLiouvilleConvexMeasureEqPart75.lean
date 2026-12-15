module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992Part2
import Proofs.ConvexMeasure.ConvexMeasureNs2146ConvexMeasureMeasurablePart2
import Proofs.ConvexMeasure.ConvexMeasureCellsNsCellsConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
open CoreArithmeticNs3666
theorem ConvexMeasureNs1104.convex_measure_eq_lem_7418 {J : Type} [Countable J] {x x' : J → FilteredRingGrading L} (h : ConvexMeasureNs1104 x x') :
    ∃ C : ConvexMeasureNs992 (J → ℝ) L,
      (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, ConvexMeasureShiftNs2 (x j) (x' j) S) → C.ConvexMeasureShiftNs2 S :=
  ConvexMeasureCellsNs.convex_measure_eq_lem_7418 h
theorem ConvexMeasureNs1104.tensor_liouville_exists_lem_56 {J : Type} [Fintype J] {x x' : J → FilteredRingGrading L} (h : ConvexMeasureNs1104 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (core_arithmetic_eq_of_matrix_lem_476 : Lp ℝ 2 ν → FilteredRingGrading L), Isometry core_arithmetic_eq_of_matrix_lem_476 ∧
      (∀ f g, core_arithmetic_eq_of_matrix_lem_476 (f + g) = core_arithmetic_eq_of_matrix_lem_476 f ⊞₂ core_arithmetic_eq_of_matrix_lem_476 g) ∧ (∀ (c : ℝ≥0) f, core_arithmetic_eq_of_matrix_lem_476 ((c : ℝ) • f) = c • core_arithmetic_eq_of_matrix_lem_476 f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ core_arithmetic_eq_of_matrix_lem_476 f = x j ∧ core_arithmetic_eq_of_matrix_lem_476 (-f) = x' j) ∧
      (∀ f, (core_arithmetic_eq_of_matrix_lem_476 f).schemes_curves_eq_lem_2 = ν.map f) ∧
      ∀ S, (∀ j, ConvexMeasureShiftNs2 (x j) (x' j) S) → ∀ f, ConvexMeasureShiftNs2 (core_arithmetic_eq_of_matrix_lem_476 f) (core_arithmetic_eq_of_matrix_lem_476 (-f)) S := by
  obtain ⟨C, hc, hk⟩ := ConvexMeasureCellsNs.convex_measure_eq_lem_7418 h
  refine ⟨C.ν, inferInstance, C.core_arithmetic_eq_of_matrix_lem_476, C.convex_measure_eq_zero_lem_458, C.convex_measure_eq_lem_2026, fun c f => C.convex_measure_eq_lem_2470 c f,
    fun j => ConvexMeasureNs2146.convex_measure_eq_of_measurable_abs_lem_2 C (measurable_pi_apply j) (hc j), C.measurable_eq_lem_242,
    fun S hS f => (C.convex_measure_iff_lem_22 S).1 (hk S hS) f⟩
theorem convex_measure_eq_lem_4896 {J : Type} {x x' : J → FilteredRingGrading L} (C : ConvexMeasureNs992 (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a)
    (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.core_arithmetic_eq_of_matrix_lem_476 f = x j ∧ C.core_arithmetic_eq_of_matrix_lem_476 (-f) = x' j :=
  ConvexMeasureNs2146.convex_measure_eq_of_measurable_abs_lem_2 C (measurable_pi_apply j) (h j)
end FilteredRingGrading

end PlacedTensorLiouville
