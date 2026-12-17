import Proofs.General.AuxLemmas1218
import Proofs.NumberField.NumberFieldLogLe10
import Proofs.General.AuxLemmas1227
import Proofs.General.AuxLemmas1217

namespace aux_sym_5167.AuxNs1827
open aux_sym_5167.V aux_sym_5167.AuxNs5494

theorem aux_lem_6264 : logDef_140 := aux_lem_26470.2 aux_lem_28152

theorem aux_lem_14119 : auxDef_12996 := by
  have lang := aux_lem_13460
  unfold auxDef_11827 at lang
  have h := aux_lem_5770 lang
  beta_reduce at h
  exact h

theorem aux_lem_12489 : logDef_145 :=
  aux_lem_26283 AuxNs2703.aux_le_lem_2275 AuxNs1303.aux_lem_17569

theorem aux_lem_24440 : logDef_77 := aux_lem_22499 aux_lem_293.aux_sym_7738 _ _ aux_lem_12489

end aux_sym_5167.AuxNs1827
