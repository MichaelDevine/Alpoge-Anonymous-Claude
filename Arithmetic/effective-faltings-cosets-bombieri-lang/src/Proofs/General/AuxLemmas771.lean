import Proofs.Computability.Computable28

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.E aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_21467 : auxDef_13859 := by
  intro b
  have h := (aux_le_lem_872 aux_le_lem_1323 8 b).trans (aux_le_lem_1409 12 5 b)
  rw [auxDef_13708, Nat.add_comm b 5]
  exact h

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
