module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2682
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def polynomial_rings_prop_of_mvpoly_poly_lem_412 (ν : h.ConvexMeasureNs) (s : Finset (CoreArithmeticNs226 L)) (u : ∀ p : CoreArithmeticNs226 L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.sumDef_304 S + ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.galoisLogCardDef p * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red S)) (u p)

end AnalyticZeroFree.Field.ArtinGaloisNs2682
