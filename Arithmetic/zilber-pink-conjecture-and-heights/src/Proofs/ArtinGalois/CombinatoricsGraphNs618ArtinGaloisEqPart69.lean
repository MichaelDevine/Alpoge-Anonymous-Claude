module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L)

theorem artin_galois_eq_lem_10246 {u u' y : h.W.M.F} (hu : CoreArithmeticNs3832 h u) (hu' : CoreArithmeticNs3832 h u')
    (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u') (h0 : u ⊞₂ u' = 0) (hk : FilteredRingGrading.WittSubspacePointsNs4 u u' y)
    (hr : FilteredRingGrading.ConvexMeasureShiftNs (h.primeDef_126 p u) (h.primeDef_126 p u')) :
    FilteredRingGrading.WittSubspacePointsNs4 (h.primeDef_126 p u) (h.primeDef_126 p u') (h.primeDef_126 p y) ∧ tensorLiouvilleDef_126 (h.primeDef_126 p y) (h.primeDef_126 p u) = tensorLiouvilleDef_126 y u ∧
      h.primeDef_126 p (y ⊞₂ u) = h.primeDef_126 p y ⊞₂ h.primeDef_126 p u := by
  have key : ∀ a b : h.W.M.F, tensorLiouvilleDef_126 a b ≤ tensorLiouvilleDef_126 (h.primeDef_126 p a) (h.primeDef_126 p b) :=
    fun a b => (FilteredRingGrading.convex_measure_le_lem_168 _ (fun S => (h.res p).convex_measure_eq_lem_6836 S) (h.res p).witt_subspace_eq_lem_2762 a b).1
  have core_arithmetic_exists_lem_758 := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 y).1 hk
  have hle := hr.convex_measure_iff_lem_230 (h.primeDef_126 p y)
  have h1 := key y u
  have h2 := key y u'
  have hip : tensorLiouvilleDef_126 (h.primeDef_126 p y) (h.primeDef_126 p u) = tensorLiouvilleDef_126 y u := by linarith
  refine ⟨(hr.polynomial_rings_iff_lem_330 _).2 (by linarith), hip, ?_⟩
  exact FilteredRingGrading.convex_measure_eq_lem_5756 _ (fun S => (h.res p).convex_measure_eq_lem_6836 S) (h.res p).witt_subspace_eq_lem_2762 y u hip

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1186
