module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs2494ZmodEq988

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_card_sum_eq_zero_lem : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * r) q →
      MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ :=
  log_card_sum_eq_zero_lem_2

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

end
