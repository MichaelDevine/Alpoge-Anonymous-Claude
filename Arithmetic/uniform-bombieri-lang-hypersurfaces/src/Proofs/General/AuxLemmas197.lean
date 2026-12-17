import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem8
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5130

theorem aux_sym_4855 (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) : aux_sym_9017.algHomComapDef_14 := by
  intro k Ω R _ _ _ _ _ _ _ _ fg τ κ _ _ _ _ t u O i tt aux_sym_3308
  have := (aux_sym_1466 k R fg (τ ⊕ κ) O u i aux_sym_3308).1.1
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨s, hs⟩ := not_forall.1 n
  exact mvpoly_alg_hom_ne_zero_of_comap_lem O tt aux_sym_3308.1 aux_sym_3308.2.1 aux_sym_3308.2.2 s hs _ rfl

end aux_sym_9017.AuxNs5130
