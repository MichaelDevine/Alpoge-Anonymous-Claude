import Proofs.CoreArithmetic.AllDegreesFormMatrixEq1142Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace CoreArithmeticNs3104

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F} (val_fld_4966 : FinrankStruct64 (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem core_arithmetic_eq_of_matrix_prime_lem_10 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (finrankMatrixSumDef e t) (wittSubspaceDef_908 val_fld_4966 e S) =
        2 * A.matrixMatrixPrimeDef ℓ (lin_indep_eq_lem ω t) (val_fld_4966.st.e ι S) := by
  classical
  have hV : finrankMatrixDef_2 ω e ι * finrankMatrixDef ω e ι = 1 := matrix_abs_lt_lem_16 ω e
  have hV' : finrankMatrixDef ω e ι * finrankMatrixDef_2 ω e ι = 1 := matrix_eq_lem_3010 ω e
  have h_le_hyp_12146 : finrankMatrixDef_2 ω e κ * finrankMatrixDef ω e κ = 1 := matrix_abs_lt_lem_16 ω e
  have h_eq_hyp_422 : matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e ι) * matrixMatrixDef_262 ℚ (finrankMatrixDef ω e ι) = 1 := by
    rw [← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, hV, CombinatoricsGraphNs838.matrix_lt_lem_2]
  have h_step_hyp_49318 : matrixMatrixDef_262 ℚ (finrankMatrixDef ω e ι) * matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e ι) = 1 := by
    rw [← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, hV', CombinatoricsGraphNs838.matrix_lt_lem_2]
  have h_step_hyp_62876 : matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e κ) * matrixMatrixDef_262 ℚ (finrankMatrixDef ω e κ) = 1 := by
    rw [← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, h_le_hyp_12146, CombinatoricsGraphNs838.matrix_lt_lem_2]
  have hc := matrix_eq_lem_138 ω e t
  set Z := MatrixLinearNs110.matrix_linear_prop_lem_1388 (val_fld_4966.st.e ι S) (val_fld_4966.st.e ι S)
  have ha := MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_18 ℓ (finrankMatrixSumDef e t) (finrankMatrixDef ω e ι) Z
  have hb := MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_18 ℓ (finrankMatrixDef ω e κ)
      (Matrix.fromBlocks (lin_indep_eq_lem ω t) 0 0 (lin_indep_eq_lem ω t)) Z
  rw [MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 ℓ hV, add_zero] at ha
  rw [MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 ℓ h_le_hyp_12146, zero_add] at hb
  have abs_eq_lem_1206 : MatrixLinearNs110.card_eq_lem_12 (finrankMatrixDef ω e κ)
      (MatrixLinearNs110.IsAbsExistsPred156 (Matrix.fromBlocks (lin_indep_eq_lem ω t) 0 0 (lin_indep_eq_lem ω t)) Z) = ⊥ := by
    rw [MatrixLinearNs110.card_eq_lem_12, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 h_step_hyp_62876, inf_bot_eq]
  rw [abs_eq_lem_1206, MatrixLinearNs110.matrix_eq_lem_1346, (A.pl ℓ).T.convex_measure_eq_zero_lem_766 bot_le, add_zero, hc] at hb
  have hka : MatrixLinearNs110.card_eq_lem_12 (finrankMatrixSumDef e t) (MatrixLinearNs110.IsAbsExistsPred156 (finrankMatrixDef ω e ι) Z) =
      MatrixLinearNs110.IsAbsExistsPred156 (finrankMatrixDef ω e ι) (MatrixLinearNs110.card_eq_lem_12 (finrankMatrixSumDef e t * finrankMatrixDef ω e ι) Z) := by
    rw [MatrixLinearNs110.IsAbsExistsPred156, MatrixLinearNs110.IsAbsExistsPred156, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 h_step_hyp_49318 h_eq_hyp_422, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 h_step_hyp_49318 h_eq_hyp_422, MatrixLinearNs110.card_eq_lem_12,
        MatrixLinearNs110.card_eq_lem_12,
      CoreArithmeticNs170.Sub.matrix_eq_lem_32, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, Matrix.mul_assoc, h_step_hyp_49318, Matrix.mul_one]
  rw [hka, MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_20 ℓ hV, (A.pl ℓ).T.convex_measure_eq_zero_lem_766 le_rfl, add_zero] at ha
  show A.matrixMatrixPrimeDef ℓ (finrankMatrixSumDef e t) (MatrixLinearNs110.IsAbsExistsPred156 (finrankMatrixDef ω e ι) Z) = _
  rw [← ha, hb, MatrixLinearNs110.matrix_eq_lem_1186, two_mul]

theorem finrank_eq_of_matrix_prime_lem (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (matrixMatrixDef_176 (Plane F) t) (wittSubspaceDef_908 val_fld_4966 e S) = 2 * finrank ℚ F * B.matrixMatrixPrimeDef ℓ t S := by
  have h := core_arithmetic_eq_of_matrix_prime_lem_10 val_fld_4966 e ℓ (matrixMatrixDef_262 (𝓞 F) t) S
  rw [matrix_inj_lt_lem_6, finrank_matrix_lt_lem_2, ← val_fld_4966.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit val_fld_4966 e in
theorem finrank_eq_of_matrix_prime_lem_2 (tensorPower : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.primeMatrixPrimeDef ℓ t S =
        A.matrixMatrixPrimeDef ℓ (lin_indep_eq_lem ω t) (tensorPower.st.e ι S) := by
  have hp := (tensorPower.pow ℓ).rel (B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t))) (B.op ℓ t (B.IsPolynomialRingsExistsPred102 ℓ S))
  rw [Fintype.card_fin, tensorPower.prop_fld_438, tensorPower.e_op, tensorPower.prop_fld_438, tensorPower.st.map,
      MatrixLinearRegularNs4.core_arithmetic_eq_of_finrank_matrix_lem ω tensorPower.b_eq] at hp
  exact hp

end CoreArithmeticNs3104

end Arithmetic2.AllDegreesForm
