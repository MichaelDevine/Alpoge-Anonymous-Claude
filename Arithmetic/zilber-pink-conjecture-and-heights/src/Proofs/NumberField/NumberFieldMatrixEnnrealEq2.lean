import Proofs.NumberField.NumberFieldMatrixLog5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs5133

variable (A : AuxStruct6)

private theorem aux_eq_lem_7914 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    aux_sym_2775 A.F e * aux_sym_2775 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [aux_sym_2775, Ne.symm hk])
    (by simp)]
  simp [aux_sym_2775, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_415 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_14 (aux_sym_2775 A.F e), A.dg.reindex e ⊥ (AuxStruct26.AuxNs457.bot ι)]

theorem aux_eq_lem_12892 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_8 (aux_eq_lem_7914 A e), A.dg.reindex e ⊤ (AuxStruct26.AuxNs457.top ι)]

theorem aux_eq_lem_2345 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← AuxStruct26.Sub.aux_eq_lem_2298, A.dg.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.bot ι) (AuxStruct26.AuxNs457.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.aux_lem_32774
  rw [unit, add_zero]

theorem aux_eq_lem_2308 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← AuxStruct26.Sub.aux_eq_lem_15037, A.dg.aux_sym_6126 _ _ (AuxStruct26.AuxNs457.top ι) (AuxStruct26.AuxNs457.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.aux_eq_zero_lem_858
  rw [unit, add_zero]

theorem aux_eq_zero_lem_1093 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← aux_eq_lem_2345, aux_eq_lem_415 A (Equiv.emptySum (Fin 0) Unit), ← aux_eq_lem_2308,
      aux_eq_lem_12892 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.aux_lem_32774, A.aux_eq_zero_lem_858⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← aux_eq_lem_415 A e, aux_eq_lem_2345, ← aux_eq_lem_12892 A e, aux_eq_lem_2308]
    exact ih

end AuxNs5133

theorem aux_lem_17505 : AuxNs5133 := fun A ι _ => by
  rw [AuxNs5133.aux_eq_lem_415 A (Fintype.equivFin ι), AuxNs5133.aux_eq_lem_12892 A (Fintype.equivFin ι)]
  exact AuxNs5133.aux_eq_zero_lem_1093 A _

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
