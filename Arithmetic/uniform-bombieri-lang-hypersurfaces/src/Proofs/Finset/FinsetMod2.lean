import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe3
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5130

theorem aux_sym_5807 : aux_sym_9017.AuxNs4880 := by
  intro k K _ _ _ _ ι κ _ _ z x a
  refine aux_lem_7786 (ht z) (fun O => le_max_left _ _) (fun O s m => ?_) a
  obtain ⟨b, rfl⟩ := m
  exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))

end aux_sym_9017.AuxNs5130
