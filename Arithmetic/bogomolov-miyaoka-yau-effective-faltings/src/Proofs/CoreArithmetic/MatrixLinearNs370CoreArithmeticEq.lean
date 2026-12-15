module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {Ξ x y z : M.F}

theorem MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (Ξ x : M.F) : MatrixLinearExpansionNs Ξ x x := convex_measure_iff_lem_332 (t := 0) rfl
theorem MatrixLinearExpansionNs.symm (h : MatrixLinearExpansionNs Ξ x y) : MatrixLinearExpansionNs Ξ y x := (convex_measure_le_lem_1056 Ξ y x).trans h
theorem MatrixLinearExpansionNs.trans (h : MatrixLinearExpansionNs Ξ x y) (h' : MatrixLinearExpansionNs Ξ y z) : MatrixLinearExpansionNs Ξ x z :=
  le_antisymm ((convex_measure_le_lem_1928 Ξ x y z).trans (by rw [h, h', add_zero])) (convex_measure_le_lem_3508 Ξ x z)
theorem MatrixLinearExpansionNs.smul (h : MatrixLinearExpansionNs Ξ x y) (c : ℝ≥0) : MatrixLinearExpansionNs Ξ (c • x) (c • y) := by rw [MatrixLinearExpansionNs, convex_measure_eq_lem_4244, h, mul_zero]
theorem tendsto_iff_lem :
    MatrixLinearExpansionNs Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_eq_lem_194 Ξ x y, tendsto_nhds_unique (tendsto_eq_lem_194 Ξ x y)⟩
theorem MatrixLinearExpansionNs.core_arithmetic_eq_lem_7428 (h : MatrixLinearExpansionNs Ξ x y) (z : M.F) : convexMeasureDef_746 Ξ x z = convexMeasureDef_746 Ξ y z :=
  le_antisymm ((convex_measure_le_lem_1928 Ξ x y z).trans (by rw [h, zero_add]))
    ((convex_measure_le_lem_1928 Ξ y x z).trans (by rw [h.symm, zero_add]))

end PlacedTensorLiouville.MatrixLinearNs370
