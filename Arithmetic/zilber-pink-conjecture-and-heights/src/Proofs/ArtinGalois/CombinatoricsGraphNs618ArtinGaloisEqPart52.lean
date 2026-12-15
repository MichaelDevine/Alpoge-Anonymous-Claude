module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_114 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (B : WittSubspaceNs122) : FilteredRingGrading.ConvexMeasureShiftNs (B.top W) (B.mvpoly_poly_eq_lem_14 W) := by
  show B.top W ⊞₂ B.mvpoly_poly_eq_lem_14 W = 0
  rw [convex_measure_eq_lem_5090]
  exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 B

theorem artin_galois_prop_lem_1298 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (B : WittSubspaceNs122) {y y' : W.M.F}
    (hy : FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y) (hy' : FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y') :
    FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) (y ⊞₂ y') :=
  (artin_galois_eq_zero_lem_114 W B).convex_measure_eq_lem_6714 hy hy'

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
