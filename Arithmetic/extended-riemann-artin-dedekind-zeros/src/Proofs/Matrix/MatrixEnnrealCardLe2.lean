module

public import Proofs.General.AuxModule21

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_42 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := aux_lem_22845 h

theorem aux_eq_lem_568 (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).aux_sym_6126 (pow κ U) := by
  ext
  simp [aux_lem_614, aux_iff_lem_1132, Sum.forall]

theorem eq_of_matrix_lem_463 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (U : M.Sub Unit) : (pow κ U).aux_sym_254 t = pow ι U := by
  refine le_antisymm ?_ (iff_of_matrix_lem_7.mp (le_of_matrix_lem_94 t U))
  rw [← aux_lem_27450 (pow ι U), ← h, ← aux_eq_lem_255]
  exact aux_lem_427 t (iff_of_matrix_lem_7.mp (le_of_matrix_lem_94 s U))
end AuxStruct26.Sub

namespace AuxStruct318
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open AuxStruct26 AuxStruct26.Sub

private theorem aux_eq_lem_5222 [DecidableEq ι] (e : ι ≃ κ) : matrixDef_26 R e * matrixDef_26 R e.symm = 1 := by
  rw [eq_of_matrix_lem_103]
  ext i j
  simp [matrixDef_26, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_6819 (e : ι ≃ κ) (U V : M.toAuxStruct26.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h := e.symm_symm ▸ aux_eq_lem_5222 (R := R) e.symm
  rw [← aux_eq_lem_240 h U, ← aux_eq_lem_240 h V]
  exact M.of_matrix_lem_44 (aux_eq_lem_5222 e) _ _

private theorem aux_eq_lem_9974 (n : ℕ) (U V : M.toAuxStruct26.Sub Unit) :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.aux_sym_7315 (aux_iff_lem_16.mpr fun x _ => aux_lem_614.mpr fun i => i.elim0)]
    simp
  | succ n ih =>
    rw [M.aux_eq_lem_6819 finSumFinEquiv, aux_eq_lem_568, aux_eq_lem_568, M.aux_eq_lem_368, ih,
      ← M.aux_eq_lem_6819 finOneEquiv, aux_eq_lem_16223, aux_eq_lem_16223]
    push_cast
    ring

theorem card_eq_lem_202 (ι : Type) [Fintype ι] (U V : M.toAuxStruct26.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  rw [← M.aux_eq_lem_6819 (Fintype.equivFin ι), aux_eq_lem_9974]

theorem aux_eq_lem_8750 {A C : M.toAuxStruct26.Sub ι} (h : A ≤ C) (B : M.toAuxStruct26.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.aux_eq_lem_15046, sup_comm A, sup_assoc, sup_eq_right.mpr h, M.aux_eq_lem_15046]

theorem aux_le_lem_420 (A B N : M.toAuxStruct26.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have hb : B ⊓ N ≤ B := inf_le_left
  have h₁ : M.rel (A ⊔ B) (B ⊓ N ⊔ A) = M.rel B (B ⊓ N ⊔ A) := by
    rw [← M.aux_eq_lem_3497 B, sup_assoc, sup_eq_right.mpr (hb.trans le_sup_right)]
  calc M.rel (A ⊔ B) N + M.rel (A ⊓ B) N
      ≤ M.rel B (B ⊓ N ⊔ A) + M.rel A N + M.rel (B ⊓ (B ⊓ N ⊔ A)) (B ⊓ N) := by
        refine add_le_add ((M.aux_le_lem_7259 _ (B ⊓ N ⊔ A) N).trans_eq ?_)
          ((M.aux_le_lem_5168 (le_inf inf_le_right (inf_le_left.trans le_sup_right)) N).trans_eq
            (M.aux_eq_lem_146 ?_))
        · rw [h₁, M.aux_eq_lem_8750 inf_le_right]
        · rw [inf_assoc, inf_inf_distrib_left]
    _ = M.rel A N + M.rel B N := by
        rw [← M.fld_2898 B N, ← M.fld_2898 B (B ⊓ N ⊔ A),
          M.rel_add (le_inf hb (le_sup_left : B ⊓ N ≤ B ⊓ N ⊔ A)) inf_le_left]
        ac_rfl

theorem le_of_matrix_lem_55 (t : Matrix κ ι R) (A : M.toAuxStruct26.Sub ι) {N : M.toAuxStruct26.Sub ι}
    {N' : M.toAuxStruct26.Sub κ} (h : N.map t ≤ N') :
    M.rel (A.map t) N' + M.rel (A ⊓ aux_sym_254 t ⊥) N ≤ M.rel A N := by
  rw [← M.fld_2898 A N, M.eq_of_matrix_lem_835 t inf_le_left]
  exact add_le_add (M.aux_le_lem_9646 _ ((aux_lem_91 t inf_le_right).trans h))
    (M.aux_le_lem_9646 _ inf_le_right)
end AuxStruct318

end aux_sym_4249
