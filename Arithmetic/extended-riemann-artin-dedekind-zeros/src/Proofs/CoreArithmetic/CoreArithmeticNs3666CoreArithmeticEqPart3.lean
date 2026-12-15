module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38

@[expose] public section


open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' m m' x y : X}

private theorem core_arithmetic_eq_lem_19126 (hn : n ⊞₂ n' = 0) (IsCombinatoricsGraphLePred60 : ConvexMeasureNs1122 n n' x) (ny : ConvexMeasureNs1122 n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [convex_measure_eq_lem_5090 (x ⊞₂ n) y, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 hn ny IsCombinatoricsGraphLePred60, convex_measure_eq_lem_5090 y x]

theorem ConvexMeasureNs1122.convex_measure_eq_lem_4540 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (IsCombinatoricsGraphLePred60 : ConvexMeasureNs1122 n n' x) (ny : ConvexMeasureNs1122 n n' y)
    (IsMatrixLinearLePred76 : ConvexMeasureNs1122 m m' x) (my : ConvexMeasureNs1122 m m' y) (mvpolyPolySumDef_62 : ConvexMeasureNs1122 m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 hm (ConvexMeasureNs1122.box hm IsMatrixLinearLePred76 mvpolyPolySumDef_62) my, core_arithmetic_eq_lem_19126 hn IsCombinatoricsGraphLePred60 ny,
    ConvexMeasureNs1122.convex_measure_eq_lem_18 hm (ConvexMeasureNs1122.box hm IsMatrixLinearLePred76 my) mvpolyPolySumDef_62]

theorem ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 (hn : n ⊞₂ n' = 0) (IsCombinatoricsGraphLePred60 : ConvexMeasureNs1122 n n' x) (ny : ConvexMeasureNs1122 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [convex_measure_eq_lem_5090]
  have suppCoeffSumDef_2 : ConvexMeasureNs1122 n' n n := (convex_measure_eq_lem_1828 hn).symm
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 hn' (ConvexMeasureNs1122.box hn' IsCombinatoricsGraphLePred60.symm suppCoeffSumDef_2) ny.symm, core_arithmetic_eq_lem_19126 hn IsCombinatoricsGraphLePred60 ny,
    ConvexMeasureNs1122.witt_subspace_prop_lem_2 hn (ConvexMeasureNs1122.box hn IsCombinatoricsGraphLePred60 ny)]

theorem ConvexMeasureNs1122.core_arithmetic_le_lem_5946 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (IsCombinatoricsGraphLePred60 : ConvexMeasureNs1122 n n' x) (ny : ConvexMeasureNs1122 n n' y)
    (nm : ConvexMeasureNs1122 n n' m) (IsMatrixLinearLePred76 : ConvexMeasureNs1122 m m' x) (my : ConvexMeasureNs1122 m m' y) (mvpolyPolySumDef_62 : ConvexMeasureNs1122 m m' n) :
    tensorLiouvilleDef_126 (x ⊞₂ n) (y ⊞₂ m) = tensorLiouvilleDef_126 x y + tensorLiouvilleDef_126 n y + (tensorLiouvilleDef_126 x m + tensorLiouvilleDef_126 n m) := by
  rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 hm my (ConvexMeasureNs1122.box hm IsMatrixLinearLePred76 mvpolyPolySumDef_62), convex_measure_eq_lem_500 (x ⊞₂ n) y, convex_measure_eq_lem_500 (x ⊞₂ n) m,
    ConvexMeasureNs1122.convex_measure_le_lem_3684 hn IsCombinatoricsGraphLePred60 ny, ConvexMeasureNs1122.convex_measure_le_lem_3684 hn IsCombinatoricsGraphLePred60 nm, convex_measure_eq_lem_500 y x, convex_measure_eq_lem_500 y n, convex_measure_eq_lem_500 m x, convex_measure_eq_lem_500 m n]

end PlacedTensorLiouville.CoreArithmeticNs3666
