module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly102

@[expose] public section

namespace aux_sym_5167.AuxNs1607

theorem aux_lem_16934 : intermediateFieldNumberFieldAlgHomDef_6 := by
  intro F _ _ θ h
  exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).mpr
    fun σ τ hστ => h σ τ hστ

end aux_sym_5167.AuxNs1607
