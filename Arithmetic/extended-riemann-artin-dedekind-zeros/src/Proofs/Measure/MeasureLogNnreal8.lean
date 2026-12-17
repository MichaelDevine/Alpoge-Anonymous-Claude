module
public import Proofs.Measure.MeasureMatrixDetDefs4
import Proofs.Measure.MeasureZmodLog6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem of_log_lem_17 (w : AuxNs1686) {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {V : Fin 2 → aux_sym_1797 → ℤ}
    {q aux_sym_4240 : ℕ} [NeZero q] (hR : zmodDef_130 ω S n V q aux_sym_4240) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    nnrealDef_144 w ω S G n V := by
  exact AuxNs3554.of_log_lem_22 w hreg hR hn

theorem of_log_lem_19 (w : AuxNs1686) {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {V : Fin 2 → aux_sym_1797 → ℤ}
    {q aux_sym_4240 : ℕ} [NeZero q] (hR : zmodDef_130 ω S n V q aux_sym_4240) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    nnrealDef_229 w ω S G n V q := by
  exact AuxNs3554.of_log_lem_20 w hreg hR hn

end aux_sym_9833
