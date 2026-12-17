module
public import Proofs.Measure.MeasureGaloisNumberField364
import Proofs.Measure.MeasureGaloisNumberField350
import Proofs.Measure.MeasureGaloisNumberField306

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_log_lem_17 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {V : Fin 2 → aux_sym_1797 → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.zmodDef_130 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.nnrealDef_144 ω S G n V := by
  exact AuxNs3554.of_log_lem_22 w hreg hR hn

theorem of_log_lem_19 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {V : Fin 2 → aux_sym_1797 → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.zmodDef_130 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.nnrealDef_229 ω S G n V β q := by
  exact AuxNs3554.of_log_lem_20 w hreg hR hn

end aux_sym_9833.Field.AuxNs305
