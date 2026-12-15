module

public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGaloisEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_eq_lem_4730 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 (artinGaloisDef_274 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 F.polyMatrixProdDef) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  have IsConvexMeasureExistsPred82 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.val_fld_5168.le (inv_nonneg.2 (pow_pos IsConvexMeasureExistsPred82 k).le)
  rw [poly_eq_of_mvpoly_lem_94 E F]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948

end
