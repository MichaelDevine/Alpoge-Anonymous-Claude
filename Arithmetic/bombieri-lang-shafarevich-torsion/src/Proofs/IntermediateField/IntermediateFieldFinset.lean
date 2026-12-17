import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe3
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5130
open GT

theorem aux_sym_158 (sub : aux_sym_9017.auxDef_6731) (add : aux_sym_9017.auxDef_6544) : aux_sym_9017.auxDef_10406 := by
  classical
  intro k L _ _ _ _ ι _ W h
  let _ := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, auxDef_13048 k (s.sup W : IntermediateField k L) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨(intermediate_field_iff_lem _).2 IntermediateField.fg_bot, 0, Fin.elim0, Fin.elim0, 1, 1, aux_sym_8565, Subsingleton.elim _ _, one_pos,
        one_ne_zero, fun O _ _ => ⟨1, Fin.elim0, by simp⟩, fun i => i.elim0⟩
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      obtain ⟨_, _, j, f, a⟩ := aux_sym_302 (W i) (s.sup W) ((intermediate_field_iff_lem _).1 (h i).1) ((intermediate_field_iff_lem _).1 ih.1)
      exact add k (W i) _ (h i) (sub k (W i) _ _ j ih f a)
  rw [← Finset.sup_univ_eq_iSup]
  exact key _

end aux_sym_9017.AuxNs5130
