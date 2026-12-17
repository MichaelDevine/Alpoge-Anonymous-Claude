import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.General.AuxLemmas38
import Proofs.Computability.ComputableFinsetListMem

namespace AuxNs4304.AuxNs98

open AuxNs4304.aux_sym_223

theorem aux_decl_373 : AuxNs6858 := fun e C => ⟨AuxNs6858.computable_lem_748, fun G hG he hC g d => by
  have : AuxNs117 (aux_sym_1727 G) C := ⟨fun n d => (hC n d).trans (hG.aux_sym_5424 _)⟩
  have : AuxNs1675 (aux_sym_1727 G) e := @AuxNs117.bound _ e ⟨he⟩ hG
  have key := AuxNs6858.aux_le_lem_7332 (E := e) (C := C) hG.aux_sym_1727 g d
  rw [Function.iterate_succ_apply']
  exact key.trans (hG.aux_sym_1727.aux_sym_1727.aux_sym_5424 _)⟩

end AuxNs4304.AuxNs98
