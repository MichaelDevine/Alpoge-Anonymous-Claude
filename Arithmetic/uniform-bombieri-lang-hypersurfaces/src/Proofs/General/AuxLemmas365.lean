import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe5
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5130

theorem aux_sym_5422 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_3308 : aux_sym_9017.ringHomAlgHomProdDef) (eta : aux_sym_9017.auxDef_8522) : aux_sym_9017.mvpolyOptionAevalDef_12 := fun N B m =>
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ f ξ => ne_zero_of_mvpoly_option_lem_2 aux_sym_7649 aux_sym_3308 f eta (N := N) (B := B) (m := m) (a := 2 * N * m) rfl rfl ξ⟩

end aux_sym_9017.AuxNs5130
