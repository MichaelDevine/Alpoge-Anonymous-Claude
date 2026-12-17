import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler4
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe3
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5130
open AuxNs5267.aux_sym_2504.J

theorem aux_sym_138 (aux_sym_7269 : aux_sym_9017.auxDef_10264) : aux_sym_9017.auxDef_4220 := by
  intro K L _ _ _ _ t tr top gt
  obtain ⟨D, du⟩ := aux_sym_10823 (aux_lem_4887 tr top)
  obtain ⟨m, m0, g, aux_sym_6713, h⟩ := (aux_sym_7269 K L gt.1 Unit _ D ⟨gt.1, aux_lem_4887 tr top, du⟩ Unit fun _ => t).1 gt
  refine aux_lem_4469 tr top (D ()) ((du () ()).trans (if_pos rfl)) m0 aux_sym_6713 fun O aux_sym_3308 o => ?_
  obtain ⟨u, hu, b⟩ := h O ⟨aux_sym_3308, o⟩
  refine ⟨u (), hu (), b.trans ?_⟩
  rw [aux_sym_7980, Matrix.det_unique]
  exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ (le_max_left _ _))

end aux_sym_9017.AuxNs5130
