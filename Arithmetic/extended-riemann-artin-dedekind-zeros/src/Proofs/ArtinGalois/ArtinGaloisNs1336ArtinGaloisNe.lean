module

public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ArtinGalois.ArtinGaloisNs3098PolynomialRingsEq
public import Proofs.ConvexMeasure.ConvexMeasureNs616ConvexMeasure1490

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1336
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_lem_66 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)), (∀ z, E.SchemesCurvesNs40 m r (q z)) →
      (∀ z, E.SchemesCurvesNs40 m r (q' z)) → E.IsArtinGaloisPropPred54 X →
      ∃ X' : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q' z), E.IsArtinGaloisPropPred54 X' ∧
        ∀ z, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X z) o ≠ E.tensor_liouville_le_lem_2 r (X' z) o) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := ArtinGaloisNs3098.polynomial_rings_eq_lem_5426 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι _ _ m r q q' _ _ X hS hS' hX
  choose Θ h_exists_hyp_50 h_le_hyp_3946 f hf using fun z => hc E hE m r (q z) (q' z) (hS z) (hS' z)
  letI : ∀ z, Fintype (Θ z) := h_exists_hyp_50
  haveI : ∀ z, Nonempty (Θ z) := h_le_hyp_3946
  obtain ⟨W, h_le_hyp_4652, hout⟩ := ConvexMeasureNs616.convex_measure_prop_lem_1490 Θ f (fun z => (hf z).1) X hX
  refine ⟨fun z o => f z (X z o) (W z o), hout, fun z => (hf z).2 (X z) (W z) ?_⟩
  exact (convex_measure_iff_lem_316.mp h_le_hyp_4652).1 z

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1336

end
