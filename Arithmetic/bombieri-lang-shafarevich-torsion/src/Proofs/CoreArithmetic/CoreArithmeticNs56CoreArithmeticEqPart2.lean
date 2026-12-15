import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticNs3008

variable (A : ConvexMeasureReductionNs)

private theorem core_arithmetic_eq_lem_12282 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    matrixDef_274 A.F e * matrixDef_274 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [matrixDef_274, Ne.symm hk])
    (by simp)]
  simp [matrixDef_274, Matrix.one_apply, eq_comm]

theorem core_arithmetic_eq_lem_484 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_58 (matrixDef_274 A.F e), A.dg.reindex e ⊥ (CoreArithmeticNs170.ConvexMeasureNs104.bot ι)]

theorem core_arithmetic_eq_lem_20014 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (core_arithmetic_eq_lem_12282 A e), A.dg.reindex e ⊤ (CoreArithmeticNs170.ConvexMeasureNs104.top ι)]

theorem core_arithmetic_eq_lem_3444 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← CoreArithmeticNs170.Sub.abs_eq_zero_lem_34, A.dg.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.bot ι) (CoreArithmeticNs170.ConvexMeasureNs104.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.matrix_linear_eq_zero_lem_1686
  rw [unit, add_zero]

theorem core_arithmetic_eq_lem_3400 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_12710, A.dg.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.top ι) (CoreArithmeticNs170.ConvexMeasureNs104.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.matrix_log_prime_eq_zero_lem
  rw [unit, add_zero]

theorem core_arithmetic_eq_zero_lem_528 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← core_arithmetic_eq_lem_3444, core_arithmetic_eq_lem_484 A (Equiv.emptySum (Fin 0) Unit), ← core_arithmetic_eq_lem_3400,
      core_arithmetic_eq_lem_20014 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.matrix_linear_eq_zero_lem_1686, A.matrix_log_prime_eq_zero_lem⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← core_arithmetic_eq_lem_484 A e, core_arithmetic_eq_lem_3444, ← core_arithmetic_eq_lem_20014 A e, core_arithmetic_eq_lem_3400]
    exact ih

end CoreArithmeticNs3008

theorem core_arithmetic_eq_lem_13562 : CoreArithmeticNs3008 := fun A ι _ => by
  rw [CoreArithmeticNs3008.core_arithmetic_eq_lem_484 A (Fintype.equivFin ι), CoreArithmeticNs3008.core_arithmetic_eq_lem_20014 A (Fintype.equivFin ι)]
  exact CoreArithmeticNs3008.core_arithmetic_eq_zero_lem_528 A _

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
