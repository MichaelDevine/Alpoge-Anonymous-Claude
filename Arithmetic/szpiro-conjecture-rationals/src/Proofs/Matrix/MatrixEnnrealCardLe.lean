module

public import Proofs.General.AuxModule21

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_42 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => aux_lem_614.2 fun i => h (aux_lem_614.1 hx i)

theorem aux_eq_lem_568 (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).aux_sym_6126 (pow κ U) :=
  aux_eq_lem_16641 fun x => by simp only [aux_lem_614, aux_iff_lem_1132, Sum.forall]

theorem eq_of_matrix_lem_463 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).aux_sym_254 t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (iff_of_matrix_lem_2.1 (le_of_matrix_lem_94 t U))
  rw [← aux_sym_324 (R := R) x, ← h, aux_sym_10662]
  exact le_of_matrix_lem_94 s U ⟨_, hx, rfl⟩
end AuxStruct26.Sub

namespace AuxStruct318
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open AuxStruct26 AuxStruct26.Sub

theorem aux_eq_lem_6819 (e : ι ≃ κ) (U V : M.toAuxStruct26.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : matrixDef_26 R e.symm * (matrixDef_26 R e.symm).transpose = 1 := matrix_eq_lem_219 e.symm.injective
  have h₂ : (matrixDef_26 R e.symm).transpose * matrixDef_26 R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← aux_eq_lem_240 h₁ U, ← aux_eq_lem_240 h₁ V, M.of_matrix_lem_44 h₂]

theorem card_eq_lem_202 (ι : Type) [Fintype ι] (U V : M.toAuxStruct26.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.aux_eq_lem_6819 e, ih, Fintype.card_congr e]
  · rw [M.aux_sym_7315 (aux_eq_lem_13290 _ _).le]; simp
  · intro α _ ih
    rw [M.aux_eq_lem_6819 (Equiv.optionEquivSumPUnit.{0} α).symm, aux_eq_lem_568, aux_eq_lem_568, M.aux_eq_lem_368, ih, aux_eq_lem_16223,
      aux_eq_lem_16223, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem aux_eq_lem_8750 {A C : M.toAuxStruct26.Sub ι} (h : A ≤ C) (B : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.aux_eq_lem_15046, sup_right_comm, sup_eq_right.2 h, M.aux_eq_lem_3497]

theorem aux_le_lem_420 (A B N : M.toAuxStruct26.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.aux_le_lem_7259 (A ⊔ B) (A ⊔ N) N
    rwa [M.aux_eq_lem_8750 le_sup_left, M.aux_eq_lem_15046] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.fld_2898 B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.aux_eq_lem_15046]
    exact add_le_add (M.aux_le_lem_9646 _ (sup_le_sup inf_le_left inf_le_right)) (M.aux_le_lem_9646 _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem le_of_matrix_lem_55 (t : Matrix κ ι R) (A : M.toAuxStruct26.Sub ι) {N : M.toAuxStruct26.Sub ι} {N' : M.toAuxStruct26.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ aux_sym_254 t ⊥) N ≤ M.rel A N := by
  rw [← M.fld_2898 A N, M.eq_of_matrix_lem_835 t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.aux_le_lem_9646 _ ((aux_lem_91 t inf_le_right).trans h)) (M.aux_le_lem_9646 _ inf_le_right)
end AuxStruct318

end aux_sym_4249
