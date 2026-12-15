module

public import Proofs.ArtinGalois.SchemesCurvesNs564WittSubspaceLePart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart8
public import Proofs.ArtinGalois.SchemesCurvesNs564CoreArithmeticLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_336 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      dist F.IsPolynomialRingsExistsPred102 F.x' ≤ E.g.β * (E.Z ^ k)⁻¹ ∧ E.S.convex_measure_eq_lem_7024 F.IsPolynomialRingsExistsPred102 = 0 :=
  ArtinGaloisNs488.artin_galois_eq_zero_lem_806 hH

end ArtinDedekindLSeries.SchemesCurvesNs564

end
