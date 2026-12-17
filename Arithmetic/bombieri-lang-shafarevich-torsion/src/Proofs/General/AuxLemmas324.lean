import Proofs.General.LogLe9

namespace aux_sym_5167.V.AuxNs1303
open AuxNs4190

theorem aux_sym_5323 : AuxNs4190 := by
  intro hPL h_step_35767 h_step_18731 hLP h_step_1720 hSR hCe h_step_25299 hBC h_step_21776 h_step_14151 h_step_52251 e err hDF
  exact aux_lem_18327 hPL h_step_35767 h_step_18731 hLP h_step_1720 hSR hCe h_step_25299 hBC h_step_21776 h_step_14151 (h_step_52251 e err hDF) auxDef_6723 _ _ fun g j =>
    aux_exists_lem_580 ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))

end aux_sym_5167.V.AuxNs1303
