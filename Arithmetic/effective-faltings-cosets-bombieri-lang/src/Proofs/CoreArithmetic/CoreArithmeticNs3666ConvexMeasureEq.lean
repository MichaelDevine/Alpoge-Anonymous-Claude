module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart14

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' m m' x y : X}

theorem ConvexMeasureNs1122.convex_measure_eq_lem_4540 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (IsCombinatoricsGraphLePred60 : ConvexMeasureNs1122 n n' x) (ny : ConvexMeasureNs1122 n n' y)
    (IsMatrixLinearLePred76 : ConvexMeasureNs1122 m m' x) (my : ConvexMeasureNs1122 m m' y) (mvpolyPolySumDef_62 : ConvexMeasureNs1122 m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 hm (ConvexMeasureNs1122.box hm IsMatrixLinearLePred76 mvpolyPolySumDef_62) my, convex_measure_eq_lem_5090 (x ⊞₂ n), ← ConvexMeasureNs1122.convex_measure_eq_lem_18 hn ny IsCombinatoricsGraphLePred60, convex_measure_eq_lem_5090 y,
    ConvexMeasureNs1122.convex_measure_eq_lem_18 hm (ConvexMeasureNs1122.box hm IsMatrixLinearLePred76 my) mvpolyPolySumDef_62]

theorem ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 (hn : n ⊞₂ n' = 0) (IsCombinatoricsGraphLePred60 : ConvexMeasureNs1122 n n' x) (ny : ConvexMeasureNs1122 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (convex_measure_eq_lem_5090 _ _).trans hn
  rw [ConvexMeasureNs1122.convex_measure_eq_lem_4540 hn hn' IsCombinatoricsGraphLePred60 ny IsCombinatoricsGraphLePred60.symm ny.symm (convex_measure_eq_lem_1828 hn).symm, hn, convex_measure_eq_lem_2852]

theorem ConvexMeasureNs1122.core_arithmetic_le_lem_5946 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (IsCombinatoricsGraphLePred60 : ConvexMeasureNs1122 n n' x) (ny : ConvexMeasureNs1122 n n' y)
    (nm : ConvexMeasureNs1122 n n' m) (IsMatrixLinearLePred76 : ConvexMeasureNs1122 m m' x) (my : ConvexMeasureNs1122 m m' y) (mvpolyPolySumDef_62 : ConvexMeasureNs1122 m m' n) :
    tensorLiouvilleDef_126 (x ⊞₂ n) (y ⊞₂ m) = tensorLiouvilleDef_126 x y + tensorLiouvilleDef_126 n y + (tensorLiouvilleDef_126 x m + tensorLiouvilleDef_126 n m) := by
  rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 hm my (ConvexMeasureNs1122.box hm IsMatrixLinearLePred76 mvpolyPolySumDef_62), convex_measure_eq_lem_500 _ y, convex_measure_eq_lem_500 _ m, ConvexMeasureNs1122.convex_measure_le_lem_3684 hn IsCombinatoricsGraphLePred60 ny, ConvexMeasureNs1122.convex_measure_le_lem_3684 hn IsCombinatoricsGraphLePred60 nm,
    convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 m, convex_measure_eq_lem_500 m]

end PlacedTensorLiouville.CoreArithmeticNs3666
