module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.ArtinGaloisNs764ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1070
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem disjoint_exists_lem_62 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (hX : E.IsArtinGaloisPropPred54 X) :
    ∃ (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      MatrixLinearNs1134 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) := by
  obtain ⟨W, hW⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.convex_measure_eq_lem_214
    (Θ := (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))) (fun ω i => X i ω) hX
  exact ⟨fun i ω => (W ω).1 i, fun i ω => (W ω).2 i, hW⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1070

end
