module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_le_lem_48 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => submodule_iff_lem_6.2 fun i => h (submodule_iff_lem_6.1 hx i)

theorem matrix_eq_lem_128 (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).convex_measure_eq_lem_4092 (pow κ U) :=
  submodule_iff_lem_212 fun x => by simp only [submodule_iff_lem_6, matrix_linear_iff_lem_678, Sum.forall]

theorem core_arithmetic_eq_of_matrix_lem_464 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).tensorLiouvilleDef_10 t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (submodule_matrix_iff_lem_4.1 (sum_le_of_matrix_lem_28 t U))
  rw [← core_arithmetic_eq_lem_248 (R := R) x, ← h, core_arithmetic_eq_lem_24950]
  exact sum_le_of_matrix_lem_28 s U ⟨_, hx, rfl⟩
end CoreArithmeticNs170.Sub

namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem core_arithmetic_eq_lem_10596 (e : ι ≃ κ) (U V : M.toCoreArithmeticNs170.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : matrixDef_76 R e.symm * (matrixDef_76 R e.symm).transpose = 1 := core_arithmetic_eq_of_inj_lem_82 e.symm.injective
  have h₂ : (matrixDef_76 R e.symm).transpose * matrixDef_76 R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← core_arithmetic_eq_of_matrix_lem_14 h₁ U, ← core_arithmetic_eq_of_matrix_lem_14 h₁ V, M.core_arithmetic_eq_of_matrix_lem_112 h₂]

theorem card_eq_lem_648 (ι : Type) [Fintype ι] (U V : M.toCoreArithmeticNs170.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.core_arithmetic_eq_lem_10596 e, ih, Fintype.card_congr e]
  · rw [M.convex_measure_eq_zero_lem_766 (matrix_linear_eq_lem_11300 _ _).le]; simp
  · intro α _ ih
    rw [M.core_arithmetic_eq_lem_10596 (Equiv.optionEquivSumPUnit.{0} α).symm, matrix_eq_lem_128, matrix_eq_lem_128, M.core_arithmetic_eq_lem_420, ih, matrix_mem_lem_262,
      matrix_mem_lem_262, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem core_arithmetic_le_lem_3660 {A C : M.toCoreArithmeticNs170.Sub ι} (h : A ≤ C) (B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.matrix_linear_eq_lem_12718, sup_right_comm, sup_eq_right.2 h, M.core_arithmetic_eq_lem_5254]

theorem core_arithmetic_le_lem_324 (A B N : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.convex_measure_le_lem_2974 (A ⊔ B) (A ⊔ N) N
    rwa [M.core_arithmetic_le_lem_3660 le_sup_left, M.matrix_linear_eq_lem_12718] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.prop_fld_2318 B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.matrix_linear_eq_lem_12718]
    exact add_le_add (M.convex_measure_le_lem_3936 _ (sup_le_sup inf_le_left inf_le_right)) (M.convex_measure_le_lem_3936 _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem core_arithmetic_le_of_matrix_lem_28 (t : Matrix κ ι R) (A : M.toCoreArithmeticNs170.Sub ι) {N : M.toCoreArithmeticNs170.Sub ι} {N' : M.toCoreArithmeticNs170.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ tensorLiouvilleDef_10 t ⊥) N ≤ M.rel A N := by
  rw [← M.prop_fld_2318 A N, M.core_arithmetic_eq_of_matrix_lem_782 t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.convex_measure_le_lem_3936 _ ((matrix_le_lem_6 t inf_le_right).trans h)) (M.convex_measure_le_lem_3936 _ inf_le_right)
end CoreArithmeticNs3730

end PlacedTensorLiouville
