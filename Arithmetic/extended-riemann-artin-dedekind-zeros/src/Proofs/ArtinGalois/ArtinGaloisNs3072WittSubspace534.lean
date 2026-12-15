module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLePart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem wittSubspaceDef_534 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a s : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s → E.SchemesCurvesNs40 m r E.top →
      ∀ (D D' A : towerBound → convexMeasureDef_696 E.w.D E.top) (W : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 E.υ)),
        MatrixLinearNs1134 D → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W D') → MatrixLinearNs1134 A → card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r D ω ≠ E.tensor_liouville_le_lem_2 r D' ω) ≤ E.sc.τ / 8 →
        card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A ω ≠ E.w.artinGaloisDef_1058 1 W ω + 1 * E.w.artinGaloisDef_1058 1 D' ω) ≤ E.sc.τ / 8 →
        sumDef_634 m a a - (E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (E.core_arithmetic_le_lem_14 a (E.artinGaloisDef_740 E.υ) W ⊞₂ E.core_arithmetic_le_lem_14 s E.top D) (E.core_arithmetic_le_lem_14 a E.top A) := by
  exact artin_galois_le_lem_720

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072

end
