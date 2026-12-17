module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberFieldLe79

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919

theorem dist_log_le_lem_19 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {y z h_step_33912 h_step_44783 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : AuxNs3846 (h_step_33912 ⊞₂ h_step_44783))
    (hd₁ : dist y h_step_33912 ≤ ε₁) (hd₂ : dist z h_step_44783 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.aux_sym_9065 * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.aux_sym_9065 * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      aux_sym_2804 (aux_sym_10645 u) ≤ δ ∧ dist u (h_step_33912 ⊞₂ h_step_44783) ≤ 4 * (w.aux_sym_9065 + 1) * (ε₁ + ε₂ + 5 * δ) := by
  exact dist_log_le_lem_17 w hy hz hR₁ hR₂ hN hd₁ hd₂ hδ hδ1

end AuxNs3919

end aux_sym_10207
