import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero
import Proofs.IntermediateField.IntermediateFieldDerivationRingHomEq

set_option autoImplicit false
namespace aux_sym_9017.AuxNs6759

theorem aux_sym_317 (sub : aux_sym_9017.auxDef_6731) (rat : aux_sym_9017.auxDef_4220) (aux_sym_4751 : aux_sym_9017.auxDef_5391) : aux_sym_9017.derivationMatrixLinIndepDef := by
  intro F K _ _ _ _ r ψ B μ δ gt aux_sym_3431 li top hδ
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 F K gt.1 (AlgebraicClosure F)
  obtain ⟨d, hd⟩ := aux_eq_lem_16258 j fr.1 δ
  exact aux_sym_5205 j fr.1 ((aux_sym_4751.1 F (AlgebraicClosure F) L K j gt.1 aux_sym_3431 fr).2.1 _ ψ li) top hδ hd fun ⟨K₀, t, tr, aux_sym_5862⟩ => ne_of_intermediate_field_lem_2 j sub rat gt fr.1 K₀ t tr aux_sym_5862

end aux_sym_9017.AuxNs6759
