import Proofs.IntermediateField.IntermediateFieldMvpolyTraceDefs
import Proofs.Submodule.SubmoduleLinearMapAlgHom2
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9203
theorem aux_sym_6384 (k : Type) [Field k] [CharZero k] : AuxNs251 k := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (aux_sym_2504.J.prod_le_of_valuation_derivation_lem_7 (aux_sym_2504.aux_decl_176 k) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
end AuxNs5267.aux_sym_9203
