import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem core_arithmetic_eq_lem_18134 (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) : IsMatrixPrimeEqZeroPred := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : matrixMatrixDef_262 A.F s * matrixMatrixDef_262 A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matrixMatrixDef_262 A.F t * matrixMatrixDef_262 A.F s = matrixMatrixDef_262 A.F (1 - t * s) := by
    ext i j
    simp [matrixMatrixDef_262, Matrix.mul_apply, Matrix.one_apply]
  have h_step_hyp_6472 : S.map (matrixMatrixDef_262 A.F t) = (⊤ ⊓ S.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F s)) ⊓ Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (1 - t * s)) ⊥ := by
    rw [core_arithmetic_eq_of_matrix_lem_616 hc, top_inf_eq, inf_comm, e]
  have h_step_hyp_40868 : A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) ≤ (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t := by
    rw [h_step_hyp_6472, (IsPolynomialRingsExistsPred102 A ℓ (1 - t * s) _).2.2.1, A.B.core_arithmetic_eq_of_matrix_prime_lem_12, core_arithmetic_eq_of_matrix_lem_616 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 h_step_hyp_40868

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
