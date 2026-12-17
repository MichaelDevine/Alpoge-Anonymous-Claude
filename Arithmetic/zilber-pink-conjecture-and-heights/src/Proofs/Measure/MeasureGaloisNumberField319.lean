module
public import Proofs.Measure.MeasureIntegralGalois21
public import Proofs.Measure.MeasureGaloisNumberField313
public import Proofs.Measure.MeasureLogNnreal23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
namespace AuxNs423
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_log_lem_14 {w : AuxNs1686 L} {ω : AuxNs26} {S G l : ℝ} (hreg : w.AuxNs6363 ω S G)
    (h_step_660 : ∀ P ∈ ω.S, Real.log P ≤ S) : nnrealDef_186 w ω S G l := by
  intro β e q q' _ _ B err he hq hq' h_step_55426 hB h_step_1806 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h' := AuxNs1686.AuxNs346.aux_sym_50 hreg (aux_sym_9833.AuxNs423.of_log_nnreal_lem_13 hS1 h_step_660 he) (by simp; linarith [hreg.1.1]) hq hq'
    (fun _ => h_step_55426) hB h_step_1806 h
  refine of_nnreal_lem_234 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end AuxNs423
end aux_sym_9833.Field.AuxNs305
