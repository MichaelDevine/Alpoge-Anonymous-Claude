module

public import Proofs.General.AuxModule21

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct318
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toAuxStruct26.Sub ι}

theorem aux_eq_lem_15241 (h : a ≤ A) (B : M.toAuxStruct26.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have h₁ : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [inf_comm, ← sup_inf_assoc_of_le B h, inf_comm, M.fld_2898, ← M.aux_eq_lem_15046, ← sup_assoc, sup_eq_left.2 h]
  have h₂ : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.aux_eq_lem_3497]
    exact M.aux_eq_lem_146 (by rw [← inf_assoc, inf_right_comm _ a B, inf_assoc A B B, inf_idem])
  rw [M.rel_add le_sup_left (sup_le h inf_le_left), h₁, h₂]

theorem aux_eq_lem_11512 (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.aux_eq_lem_15241 h B, M.aux_eq_lem_15241 h' a, sup_comm B, sup_comm b, inf_comm B, inf_comm b,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B), M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    add_add_add_comm]
end AuxStruct318

end aux_sym_4249
