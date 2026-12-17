import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem8
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5130
open IntermediateField Set

theorem aux_sym_1508 (eta : aux_sym_9017.auxDef_8522) (aux_sym_4978 : aux_sym_9017.auxDef_7272) : aux_sym_9017.auxDef_13631 := by
  intro k K _ _ _ _ fg σ _ _ O u i δ aux_sym_3308 un aux_sym_4428
  obtain ⟨θ, χ, top, aux_sym_4369⟩ := (aux_sym_4978 k K fg σ O u i aux_sym_3308).2 un
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have e := eta (adjoin k (range u)) K O θ χ δ aux_sym_4369 (by
    rintro _ ⟨a, rfl⟩ o
    exact aux_decl_445 aux_sym_3308.2.1 aux_sym_3308.2.2 un.1 δ (fun c => aux_sym_4428 _ (Or.inl ⟨c, rfl⟩) (aux_sym_8507 aux_sym_3308.2.2 c))
      (fun j => aux_sym_4428 _ (Or.inr ⟨j, rfl⟩) (aux_mem_lem_317 aux_sym_3308.2.1 aux_sym_3308.2.2 j)) _ a.2 o)
  rw [top] at e
  exact fun a _ o => e a IntermediateField.mem_top o

end aux_sym_9017.AuxNs5130
