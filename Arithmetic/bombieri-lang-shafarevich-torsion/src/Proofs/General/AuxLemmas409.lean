import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe6
set_option autoImplicit false

namespace aux_sym_9017.AuxNs6426

theorem aux_sym_10741 : aux_sym_9017.finrankSubmoduleFrequentlyDef := fun _ _ _ _ _ _ U d h hd => ⟨finrank_le_of_submodule_lem_13 U d h hd, fun _ => (finrank_le_of_submodule_lem_13 U d h hd).elim fun _ w => aux_le_lem_8998 w⟩

end aux_sym_9017.AuxNs6426
