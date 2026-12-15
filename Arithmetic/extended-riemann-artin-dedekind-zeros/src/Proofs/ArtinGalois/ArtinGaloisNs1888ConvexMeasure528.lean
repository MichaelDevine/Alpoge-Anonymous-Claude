module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
import Proofs.ArtinGalois.QuantitativeAbsEq290
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1888

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_prop_lem_528 (w : Quantitative.CombinatoricsGraphNs232 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : towerBound → Γ} {T' : towerBound → Δ}
    (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T')) {x x' u u' : w.W.M.F} (hx : ConvexMeasureConeNs2 T x) (hx' : ConvexMeasureConeNs2 T x') (hu : ConvexMeasureConeNs2 T' u)
    (hu' : ConvexMeasureConeNs2 T' u') (h_step_hyp_16150 : ConvexMeasureConeNs14 x) (h_step_hyp_52976 : ConvexMeasureConeNs14 x') (h_step_hyp_32366 : ConvexMeasureConeNs14 u) (h_eq_hyp_8940 : ConvexMeasureConeNs14 u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ tensorLiouvilleDef_126 (x ⊞₂ u) (x' ⊞₂ u') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 u u' := by
  haveI := w.toExt.artin_galois_eq_lem_1964
  have hI := ConvexMeasureNs344.convex_measure_eq_lem_6820 hT
  have hxx' : ConvexMeasureConeNs14 (x ⊞₂ x') :=
    ((AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2466.abs_eq_lem_290 w.toConvexMeasureReductionNs T).box x ⟨hx, h_step_hyp_16150⟩ x' ⟨hx', h_step_hyp_52976⟩).2
  obtain ⟨-, hip, prod_prop_lem⟩ := convex_measure_eq_lem_7626 (W := w.W) hI h_step_hyp_16150 h_step_hyp_52976 hxx' hx hx' hu hu'
  exact ⟨prod_prop_lem, hip⟩

end ArtinDedekindLSeries.ArtinGaloisNs1888

end
