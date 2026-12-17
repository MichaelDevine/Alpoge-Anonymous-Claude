import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3
import Proofs.IntermediateField.IntermediateFieldAlgHom
set_option autoImplicit false

namespace aux_sym_9017.AuxNs2039
theorem map : aux_sym_9017.auxDef_2046 := by
  intro sub aux_sym_1843 aux_sym_9166 k K W _ _ _ _ _ _ _ f g
  have := aux_sym_9166 k W inferInstance g
  refine fin ((aux_sym_1843 k K f).subset ?_)
  rintro _ ⟨φ, rfl⟩
  exact sub k k φ.fieldRange W φ.equivFieldRange.toAlgHom g (aux_lem_433 φ.equivFieldRange g.1) (aux_sym_299 φ.equivFieldRange)
end aux_sym_9017.AuxNs2039
