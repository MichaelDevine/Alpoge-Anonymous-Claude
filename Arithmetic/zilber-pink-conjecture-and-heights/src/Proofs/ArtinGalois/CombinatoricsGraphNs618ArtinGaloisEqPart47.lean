module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart69
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois560

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L)

theorem artin_galois_eq_lem_10246 {u u' y : h.W.M.F} (hu : CoreArithmeticNs3832 h u) (hu' : CoreArithmeticNs3832 h u')
    (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u') (h0 : u ⊞₂ u' = 0) (hk : FilteredRingGrading.WittSubspacePointsNs4 u u' y)
    (hr : FilteredRingGrading.ConvexMeasureShiftNs (h.primeDef_126 p u) (h.primeDef_126 p u')) :
    FilteredRingGrading.WittSubspacePointsNs4 (h.primeDef_126 p u) (h.primeDef_126 p u') (h.primeDef_126 p y) ∧ tensorLiouvilleDef_126 (h.primeDef_126 p y) (h.primeDef_126 p u) = tensorLiouvilleDef_126 y u ∧
      h.primeDef_126 p (y ⊞₂ u) = h.primeDef_126 p y ⊞₂ h.primeDef_126 p u :=
  ArtinGaloisNs1186.artin_galois_eq_lem_10246 h p hu hu' h_eq_hyp_3362 h0 hk hr

theorem artin_galois_eq_of_disjoint_lem {ι : Type} (s : Finset ι) (g : convexMeasureDef_312) (I : ι → Finset CombinatoricsGraphNs16)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    FilteredRingGrading.ConvexMeasureShiftNs (h.primeDef_126 p (core_arithmetic_prop_lem_1546 s fun i => c i • (WittSubspaceNs122.mk g (I i)).top h.W))
      (h.primeDef_126 p (core_arithmetic_prop_lem_1546 s fun i => c i • (WittSubspaceNs122.mk g (I i)).mvpoly_poly_eq_lem_14 h.W)) :=
  ArtinGaloisNs1186.artin_galois_eq_of_disjoint_lem h p s g I hI c

theorem convex_measure_eq_lem_3152 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) : h.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 h.W Z) = IsMvpolyPolyIdealEqZeroPred12 (h.A.res p.1.P) Z := by
  unfold IsMvpolyPolyIdealEqZeroPred12
  exact ConvexMeasureReductionNs.witt_subspace_eq_of_prime_lem_82 h p _ (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)

theorem artin_galois_eq_lem_4882 (B : WittSubspaceNs122) : h.primeDef_126 p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := h.W), WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := h.A.res p.1.P), ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14,
    ConvexMeasureReductionNs.convex_measure_eq_lem_7158, convex_measure_eq_lem_3152 h p (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 _)]

theorem artin_galois_eq_lem_5518 (B : WittSubspaceNs122) : h.primeDef_126 p (B.mvpoly_poly_eq_lem_14 h.W) = B.mvpoly_poly_eq_lem_14 (h.A.res p.1.P) := by
  unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14 convexMeasureDef_424
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureReductionNs.convex_measure_eq_lem_7158, ConvexMeasureReductionNs.witt_subspace_eq_of_prime_lem_82 h p _ (convex_measure_eq_lem_3806 _)]

theorem artin_galois_prop_lem_448 (B : WittSubspaceNs122) (c : ℝ≥0) :
    FilteredRingGrading.ConvexMeasureShiftNs (h.primeDef_126 p (c • B.top h.W)) (h.primeDef_126 p (c • B.mvpoly_poly_eq_lem_14 h.W)) := by
  rw [ConvexMeasureReductionNs.primeDef_126, ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.convex_measure_eq_lem_6320, CoreArithmeticNs2216.convex_measure_eq_lem_6320, ← ConvexMeasureReductionNs.primeDef_126, ← ConvexMeasureReductionNs.primeDef_126, artin_galois_eq_lem_4882, artin_galois_eq_lem_5518]
  exact (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := h.A.res p.1.P) B).smul c

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
