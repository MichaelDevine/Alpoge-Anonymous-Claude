module
public import Proofs.NumberField.NumberFieldFinrankNormLe5

@[expose] public section

namespace aux_sym_5167.AuxNs416
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_6904 : AuxNs5360 := by
  intro hPL h_step_35767 h_step_11496 hFE hCF G G' hL hS h_step_15831 hBC h_step_2826 h_step_44322 h_step_41299 h_step_14151
  exact ⟨fun h_step_49295 => AuxNs5360.of_log_lem_26 hPL h_step_35767 h_step_11496 hFE hCF hL.1 hS h_step_15831 hBC h_step_2826 h_step_44322 h_step_41299 h_step_14151 h_step_49295
      (fun g d => (AuxNs5360.log_le_lem_365 hL g d).1) (fun g d L h_step_14704 => (AuxNs5360.log_le_lem_365 hL g d).2 L h_step_14704),
    fun h_step_49295 => AuxNs5360.of_log_lem_26 hPL h_step_35767 h_step_11496 hFE hCF hL.1 hS h_step_15831 hBC h_step_2826 h_step_44322 h_step_41299 h_step_14151 h_step_49295
      (fun g d => (AuxNs5360.log_le_lem_101 hL g d).1) (fun g d L h_step_14704 => (AuxNs5360.log_le_lem_101 hL g d).2 L h_step_14704)⟩

end aux_sym_5167.AuxNs416
