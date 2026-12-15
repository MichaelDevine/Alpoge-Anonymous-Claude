module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogLe478

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772

theorem log_le_lem_540 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {y z h_step_hyp_38408 h_step_hyp_50582 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : ConvexMeasureConeNs14 (h_step_hyp_38408 ⊞₂ h_step_hyp_50582))
    (hd₁ : dist y h_step_hyp_38408 ≤ ε₁) (hd₂ : dist z h_step_hyp_50582 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.artinGaloisDef_1328 * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.artinGaloisDef_1328 * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ δ ∧ dist u (h_step_hyp_38408 ⊞₂ h_step_hyp_50582) ≤ 4 * (w.artinGaloisDef_1328 + 1) * (ε₁ + ε₂ + 5 * δ) := by
  exact log_le_lem_478 w hy hz hR₁ hR₂ hN hd₁ hd₂ hδ hδ1

end ArtinGaloisNs1772

end ArtinDedekindLSeries
