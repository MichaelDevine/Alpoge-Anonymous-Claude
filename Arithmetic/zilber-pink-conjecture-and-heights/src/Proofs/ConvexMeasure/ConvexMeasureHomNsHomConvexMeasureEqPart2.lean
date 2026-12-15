module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod176Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureHomNs
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : ConvexMeasureNs1594 Γ M} {b : ConvexMeasureNs1594 Γ N} (i : ConvexMeasureNs142 a b)
theorem convex_measure_eq_lem_4708 : Isometry i.convexMeasureDef_370 := convex_measure_eq_lem_5174 _ _
theorem convex_measure_eq_lem_5240 (x y : M.F) : dist (i.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) = dist x y := (convex_measure_eq_lem_4708 i).dist_eq x y
theorem convex_measure_eq_lem_1532 (x y : M.F) : tensorLiouvilleDef_126 (i.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 _ _ x y
theorem convex_measure_eq_lem_1536 (x : M.F) : norm_integral_eq_of_measurable_lem (i.convexMeasureDef_370 x) = norm_integral_eq_of_measurable_lem x := convex_measure_eq_lem_3402 _ _ x
theorem convex_measure_eq_lem_1314 (x y : M.F) : i.convexMeasureDef_370 (x ⊞₂ y) = i.convexMeasureDef_370 x ⊞₂ i.convexMeasureDef_370 y := convex_measure_eq_lem_1150 _ _ x y
theorem artin_galois_eq_zero_of_mvpoly_poly_lem_26 (t : ℝ≥0) (x : M.F) : i.convexMeasureDef_370 (t • x) = t • i.convexMeasureDef_370 x := convex_measure_eq_zero_lem_1064 _ _ t x
theorem convex_measure_eq_lem_3898 (x : M.F) : (i.convexMeasureDef_370 x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := convex_measure_iff_lem_26 _ _ x
theorem convex_measure_iff_lem_128 (A : ℝ≥0) (x : M.F) : i.convexMeasureDef_370 (x.convex_measure_le_lem_8 A) = (i.convexMeasureDef_370 x).convex_measure_le_lem_8 A := convex_measure_eq_lem_4680 _ _ A x
theorem convex_measure_iff_lem_250 {x y z : M.F} : FilteredRingGrading.WittSubspacePointsNs4 (i.convexMeasureDef_370 x) (i.convexMeasureDef_370 y) (i.convexMeasureDef_370 z) ↔ FilteredRingGrading.WittSubspacePointsNs4 x y z :=
  convex_measure_prop_lem_716 _ _
theorem prime_zmod_eq_lem_6 (A : ℝ≥0) (x : M.F) : dist (i.convexMeasureDef_370 x) ((i.convexMeasureDef_370 x).convex_measure_le_lem_8 A) = dist x (x.convex_measure_le_lem_8 A) := by
  rw [← convex_measure_iff_lem_128, convex_measure_eq_lem_5240]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
theorem convex_measure_eq_lem_2740 (i : ConvexMeasureNs142 a b) (z : OnePoint (ZMod p) → M.F) : zmodDef_400 (fun s => i.convexMeasureDef_370 (z s)) = zmodDef_400 z :=
  convex_measure_eq_of_zmod_lem _ _ z
theorem convex_measure_eq_lem_2834 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : (X.convexMeasureDef_358 i).convexMeasureDef_654 = i.convexMeasureDef_370 X.convexMeasureDef_654 := by
  simp [ConvexMeasureNs34.convexMeasureDef_654, zmodZmodDef_176, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_prop_lem_1358]
theorem zmod_eq_lem_676 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : (X.convexMeasureDef_358 i).matrixLinearDef_20 = X.matrixLinearDef_20 := by
  simp [ConvexMeasureNs34.matrixLinearDef_20, convex_measure_eq_lem_2834, convex_measure_eq_lem_1536]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_658 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : (X.convexMeasureDef_358 i).V' = i.convexMeasureDef_370 X.V' :=
  (convex_measure_eq_lem_1314 i _ _).symm
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureHomNs
