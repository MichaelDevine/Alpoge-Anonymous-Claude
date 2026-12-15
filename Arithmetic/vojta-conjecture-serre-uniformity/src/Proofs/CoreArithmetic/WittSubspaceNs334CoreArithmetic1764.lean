import Proofs.CoreArithmetic.WittSubspaceNs334ConvexMeasureNs1842

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs1964
universe u

def coreArithmeticDef_1764 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem core_arithmetic_eq_lem_2856 (F : Type) [Field F] (e : ℕ) :
    matrixDef_274 F (coreArithmeticDef_1764 e) * matrixMatrixDef_262 F (matrixDef_774 (Fin 1) (Fin e)) = matrixMatrixDef_262 F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e) := by
  ext k j
  simp [Matrix.mul_apply, matrixDef_274, matrixDef_774, ConvexMeasureNs2026.matrixDef_328, coreArithmeticDef_1764]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem core_arithmetic_eq_lem_13354 (F : Type) [Field F] (e : ℕ) :
    (matrixMatrixDef_262 F (matrixDef_774 (Fin 1) (Fin e))).transpose * matrixMatrixDef_262 F (matrixDef_774 (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_774, Matrix.one_apply, eq_comm]

theorem core_arithmetic_eq_of_matrix_lem_722 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).tensorLiouvilleDef_10 t = A := by
  rw [CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).tensorLiouvilleDef_10 t = (((⊥ : M.Sub κ).tensorLiouvilleDef_10 t).map t).map s := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ (⊥ : M.Sub κ).map s := CoreArithmeticNs170.Sub.matrix_le_lem_6 s ((CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 t).l_u_le ⊥)
    _ = ⊥ := CoreArithmeticNs170.Sub.matrix_eq_lem_58 s

theorem log_card_le_lem_178 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * coreArithmeticDef_2634 (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, coreArithmeticDef_2634]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end CoreArithmeticNs1964

open CoreArithmeticNs1964 in
theorem core_arithmetic_eq_lem_17786 : CoreArithmeticNs1964 := by
  intro A e S hS
  have hY : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S.map (matrixMatrixDef_262 A.F (matrixDef_774 (Fin 1) (Fin e)))) := CoreArithmeticNs170.ConvexMeasureNs104.map _ hS
  have hX : S.map (matrixMatrixDef_262 A.F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e)) =
      (S.map (matrixMatrixDef_262 A.F (matrixDef_774 (Fin 1) (Fin e)))).map (matrixDef_274 A.F (coreArithmeticDef_1764 e)) := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_lem_2856]
  have cut := A.dg.cut _ hY
  rw [core_arithmetic_eq_of_matrix_lem_722 (core_arithmetic_eq_lem_13354 A.F e)] at cut
  have left := A.dg.nonpos _ (CoreArithmeticNs170.ConvexMeasureNs104.map (matrixMatrixDef_262 A.F (matrixDef_212 (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.tau_2 (matrixDef_212 (Fin 1) (Fin e)) (S.map (matrixMatrixDef_262 A.F (matrixDef_774 (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := log_card_le_lem_178 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
