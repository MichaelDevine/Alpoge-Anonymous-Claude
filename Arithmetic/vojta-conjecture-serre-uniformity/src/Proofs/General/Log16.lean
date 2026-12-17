import Proofs.General.AuxLemmas704
import Proofs.General.AuxLemmas239
import Proofs.NumberField.NumberFieldMvpolyMatrixLe40

namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.AuxNs1303

theorem log_lem_19 :
    numberFieldFinrankLogDef_77 (fun n β _ => aux_sym_8097 3 (10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] n β + 1) ^ 5)) fun n β d L =>
      aux_sym_8097 3 (10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] n β + 1) ^ 5) *
        (d * (1 + Real.log d) ^ aux_sym_8097 3 (10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] n β + 1) ^ 5) + L) + d := by
  have frames := AuxNs395.aux_lem_10243
  unfold AuxNs395.auxDef_12403 at frames
  have h := aux_sym_7088 aux_lem_13822.aux_sym_7738 aux_sym_6476.reg aux_sym_6476.linear aux_sym_6476.dependent _ _
    (log_lem_48 aux_lem_22141.bounded aux_lem_293.root frames)
  beta_reduce at h
  exact h

theorem aux_sym_9188 : auxDef_14136 ∧ auxDef_11827 ∧ auxDef_8248 :=
  of_log_lem_37 aux_lem_293 aux_sym_7389 (fun n β => aux_sym_8097 3 (10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] n β + 1) ^ 5))
    (fun g => by rw [aux_sym_6064]) log_lem_19

theorem aux_lem_28152 : auxDef_14136 := aux_sym_9188.1

theorem aux_lem_13460 : auxDef_11827 := aux_sym_9188.2.1

theorem aux_lem_22903 : auxDef_8248 := aux_sym_9188.2.2

theorem aux_sym_6875 : aux_sym_956.auxDef_8873 := aux_lem_15015 aux_lem_22903

end aux_sym_5167.AuxNs5494
