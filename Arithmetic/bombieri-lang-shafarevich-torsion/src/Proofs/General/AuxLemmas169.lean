import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler4
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5130

theorem aux_sym_7649 : aux_sym_9017.auxDef_12162 := by
  intro k K _ _ _ _ fg σ _ _ z tb
  obtain ⟨D, du⟩ := aux_sym_10823 tb
  exact ⟨⟨D, ⟨fg, tb, du⟩, fun D' h => funext fun a => aux_eq_lem_11666 tb fun b => (h.dual a b).trans (du a b).symm⟩,
    fun z' E h => ⟨aux_sym_9316 tb h.dual, fun D' h' u => aux_sym_6998 tb h'.dual E u⟩⟩

end aux_sym_9017.AuxNs5130
