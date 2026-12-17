import Proofs.Computability.Computable28

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.AuxNs1934

theorem aux_lem_9484 : computableDef_33 := by
  unfold computableDef_33
  have h : auxDef_13708 = fun g => ack 13 (g + 5) := rfl
  rw [h]
  exact computable₂_ack.comp (Computable.const 13)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
