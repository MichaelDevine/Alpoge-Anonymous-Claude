import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_eq_lem_7266 : IsCoreArithmeticEqZeroPred8 := by
  intro A S
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.convex_measure_eq_lem_4092 ⊥ ⊥ (CoreArithmeticNs170.ConvexMeasureNs104.bot _) (CoreArithmeticNs170.ConvexMeasureNs104.bot _), CoreArithmeticNs170.Sub.abs_eq_zero_lem_34]
  have h_step_hyp_4030 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (CoreArithmeticNs170.ConvexMeasureNs104.bot _), CoreArithmeticNs170.Sub.matrix_eq_lem_58]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
