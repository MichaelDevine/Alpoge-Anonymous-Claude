module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {Ξ x y z : M.F}

theorem MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (Ξ x : M.F) : MatrixLinearExpansionNs Ξ x x :=
  le_antisymm ((convex_measure_le_lem_3152 Ξ x x).trans_eq (dist_self x)) (convex_measure_le_lem_3508 Ξ x x)
theorem MatrixLinearExpansionNs.symm (h : MatrixLinearExpansionNs Ξ x y) : MatrixLinearExpansionNs Ξ y x := (convex_measure_le_lem_1056 Ξ y x).trans h
theorem MatrixLinearExpansionNs.trans (h : MatrixLinearExpansionNs Ξ x y) (h' : MatrixLinearExpansionNs Ξ y z) : MatrixLinearExpansionNs Ξ x z :=
  le_antisymm ((convex_measure_le_lem_1928 Ξ x y z).trans_eq (by rw [h, h', add_zero])) (convex_measure_le_lem_3508 Ξ x z)
theorem MatrixLinearExpansionNs.smul (h : MatrixLinearExpansionNs Ξ x y) (c : ℝ≥0) : MatrixLinearExpansionNs Ξ (c • x) (c • y) := by
  unfold MatrixLinearExpansionNs at h ⊢
  rw [convex_measure_eq_lem_4244, h, mul_zero]
theorem tendsto_iff_lem :
    MatrixLinearExpansionNs Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_eq_lem_194 Ξ x y, fun h => tendsto_nhds_unique (tendsto_eq_lem_194 Ξ x y) h⟩
theorem MatrixLinearExpansionNs.core_arithmetic_eq_lem_7428 (h : MatrixLinearExpansionNs Ξ x y) (z : M.F) : convexMeasureDef_746 Ξ x z = convexMeasureDef_746 Ξ y z := by
  have h₁ := convex_measure_le_lem_1928 Ξ x y z
  have h₂ := convex_measure_le_lem_1928 Ξ y x z
  have h₃ : convexMeasureDef_746 Ξ y x = 0 := h.symm
  unfold MatrixLinearExpansionNs at h
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
