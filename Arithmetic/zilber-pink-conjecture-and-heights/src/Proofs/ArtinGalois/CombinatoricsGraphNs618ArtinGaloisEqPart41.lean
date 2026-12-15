module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_10388 (B : WittSubspaceNs122) : FilteredRingGrading.ConvexMeasureShiftNs (B.top h.W) (B.mvpoly_poly_eq_lem_14 h.W) :=
  WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := h.W) B

theorem artin_galois_eq_lem_4182 (B : WittSubspaceNs122) {y : h.W.M.F} (hy : B.ArtinGaloisNs2186 y) : FilteredRingGrading.WittSubspacePointsNs4 (B.top h.W) (B.mvpoly_poly_eq_lem_14 h.W) y := by
  haveI := h.toExt.artin_galois_eq_lem_1964
  exact ((artin_galois_eq_lem_10388 h B).convex_measure_iff_lem_44).2 (ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (W := h.W) hy)

theorem convex_measure_eq_lem_5446 (B : WittSubspaceNs122) {y : h.W.M.F} (hy : ConvexMeasureConeNs14 y) (hoff : B.MatrixLinearNs2764 h.W y) :
    FilteredRingGrading.WittSubspacePointsNs4 (B.top h.W) (B.mvpoly_poly_eq_lem_14 h.W) y ∧ tensorLiouvilleDef_126 (B.top h.W) y = 0 ∧ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 h.W) y = 0 := by
  haveI := h.toExt.artin_galois_eq_lem_1964
  exact convex_measure_eq_zero_lem_976 (artin_galois_eq_lem_10388 h B) ⟨(WittSubspaceNs122.coreArithmeticDef_824 (W := h.W) B).1, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := h.W) B).1⟩
    ⟨(WittSubspaceNs122.coreArithmeticDef_824 (W := h.W) B).2, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := h.W) B).2⟩ hoff

theorem artin_galois_prop_lem_1184 (B : WittSubspaceNs122) {y y' : h.W.M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 (B.top h.W) (B.mvpoly_poly_eq_lem_14 h.W) y)
    (hy' : FilteredRingGrading.WittSubspacePointsNs4 (B.top h.W) (B.mvpoly_poly_eq_lem_14 h.W) y') : FilteredRingGrading.WittSubspacePointsNs4 (B.top h.W) (B.mvpoly_poly_eq_lem_14 h.W) (y ⊞₂ y') :=
  (artin_galois_eq_lem_10388 h B).convex_measure_eq_lem_6714 hy hy'

theorem artin_galois_prop_lem_1426 (B : WittSubspaceNs122) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : FilteredRingGrading.WittSubspacePointsNs4 (B.top h.W) (B.mvpoly_poly_eq_lem_14 h.W) y) :
    FilteredRingGrading.ConvexMeasureShiftNs (c • B.top h.W) (c • B.mvpoly_poly_eq_lem_14 h.W) ∧ FilteredRingGrading.WittSubspacePointsNs4 (c • B.top h.W) (c • B.mvpoly_poly_eq_lem_14 h.W) y :=
  ⟨(artin_galois_eq_lem_10388 h B).smul c, (artin_galois_eq_lem_10388 h B).convex_measure_eq_lem_2440 hy c⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
