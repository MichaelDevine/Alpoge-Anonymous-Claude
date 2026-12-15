module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_le_lem_48 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := matrix_linear_le_lem_1692 h

theorem matrix_eq_lem_128 (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).convex_measure_eq_lem_4092 (pow κ U) := by
  ext
  simp [submodule_iff_lem_6, matrix_linear_iff_lem_678, Sum.forall]

theorem core_arithmetic_eq_of_matrix_lem_464 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (U : M.Sub Unit) : (pow κ U).tensorLiouvilleDef_10 t = pow ι U := by
  refine le_antisymm ?_ (matrix_iff_lem_18.mp (sum_le_of_matrix_lem_28 t U))
  rw [← matrix_eq_lem_2506 (pow ι U), ← h, ← submodule_matrix_abs_lt_lem]
  exact matrix_le_lem_8 t (matrix_iff_lem_18.mp (sum_le_of_matrix_lem_28 s U))
end CoreArithmeticNs170.Sub

namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

private theorem matrix_eq_lem_970 [DecidableEq ι] (e : ι ≃ κ) : matrixDef_76 R e * matrixDef_76 R e.symm = 1 := by
  rw [core_arithmetic_eq_of_matrix_lem_92]
  ext i j
  simp [matrixDef_76, Matrix.one_apply, eq_comm]

theorem core_arithmetic_eq_lem_10596 (e : ι ≃ κ) (U V : M.toCoreArithmeticNs170.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h := e.symm_symm ▸ matrix_eq_lem_970 (R := R) e.symm
  rw [← core_arithmetic_eq_of_matrix_lem_14 h U, ← core_arithmetic_eq_of_matrix_lem_14 h V]
  exact M.core_arithmetic_eq_of_matrix_lem_112 (matrix_eq_lem_970 e) _ _

private theorem core_arithmetic_eq_lem_15452 (n : ℕ) (U V : M.toCoreArithmeticNs170.Sub Unit) :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.convex_measure_eq_zero_lem_766 (convex_measure_iff_lem.mpr fun x _ => submodule_iff_lem_6.mpr fun i => i.elim0)]
    simp
  | succ n ih =>
    rw [M.core_arithmetic_eq_lem_10596 finSumFinEquiv, matrix_eq_lem_128, matrix_eq_lem_128, M.core_arithmetic_eq_lem_420, ih,
      ← M.core_arithmetic_eq_lem_10596 finOneEquiv, matrix_mem_lem_262, matrix_mem_lem_262]
    push_cast
    ring

theorem card_eq_lem_648 (ι : Type) [Fintype ι] (U V : M.toCoreArithmeticNs170.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  rw [← M.core_arithmetic_eq_lem_10596 (Fintype.equivFin ι), core_arithmetic_eq_lem_15452]

theorem core_arithmetic_le_lem_3660 {A C : M.toCoreArithmeticNs170.Sub ι} (h : A ≤ C) (B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.matrix_linear_eq_lem_12718, sup_comm A, sup_assoc, sup_eq_right.mpr h, M.matrix_linear_eq_lem_12718]

theorem core_arithmetic_le_lem_324 (A B N : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have hb : B ⊓ N ≤ B := inf_le_left
  have h₁ : M.rel (A ⊔ B) (B ⊓ N ⊔ A) = M.rel B (B ⊓ N ⊔ A) := by
    rw [← M.core_arithmetic_eq_lem_5254 B, sup_assoc, sup_eq_right.mpr (hb.trans le_sup_right)]
  calc M.rel (A ⊔ B) N + M.rel (A ⊓ B) N
      ≤ M.rel B (B ⊓ N ⊔ A) + M.rel A N + M.rel (B ⊓ (B ⊓ N ⊔ A)) (B ⊓ N) := by
        refine add_le_add ((M.convex_measure_le_lem_2974 _ (B ⊓ N ⊔ A) N).trans_eq ?_)
          ((M.convex_measure_le_lem_2076 (le_inf inf_le_right (inf_le_left.trans le_sup_right)) N).trans_eq
            (M.matrix_linear_le_lem_34 ?_))
        · rw [h₁, M.core_arithmetic_le_lem_3660 inf_le_right]
        · rw [inf_assoc, inf_inf_distrib_left]
    _ = M.rel A N + M.rel B N := by
        rw [← M.prop_fld_2318 B N, ← M.prop_fld_2318 B (B ⊓ N ⊔ A),
          M.rel_add (le_inf hb (le_sup_left : B ⊓ N ≤ B ⊓ N ⊔ A)) inf_le_left]
        ac_rfl

theorem core_arithmetic_le_of_matrix_lem_28 (t : Matrix κ ι R) (A : M.toCoreArithmeticNs170.Sub ι) {N : M.toCoreArithmeticNs170.Sub ι}
    {N' : M.toCoreArithmeticNs170.Sub κ} (h : N.map t ≤ N') :
    M.rel (A.map t) N' + M.rel (A ⊓ tensorLiouvilleDef_10 t ⊥) N ≤ M.rel A N := by
  rw [← M.prop_fld_2318 A N, M.core_arithmetic_eq_of_matrix_lem_782 t inf_le_left]
  exact add_le_add (M.convex_measure_le_lem_3936 _ ((matrix_le_lem_6 t inf_le_right).trans h))
    (M.convex_measure_le_lem_3936 _ inf_le_right)
end CoreArithmeticNs3730

end PlacedTensorLiouville
