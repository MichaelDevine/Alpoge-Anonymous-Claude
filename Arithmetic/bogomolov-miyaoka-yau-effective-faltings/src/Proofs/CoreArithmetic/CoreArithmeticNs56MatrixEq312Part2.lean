import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3772

variable {A : ConvexMeasureReductionNs} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_312 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 A.F (s * t) = matrixMatrixDef_262 A.F s * matrixMatrixDef_262 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem matrix_linear_eq_of_matrix_lem_934 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ) =
      S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ) := by
  rw [matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, inf_assoc, ← CoreArithmeticNs170.Sub.matrix_eq_lem_32, inf_bot_eq]

theorem core_arithmetic_eq_of_matrix_lem_170 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)).map (matrixMatrixDef_262 A.F t) =
      S.map (matrixMatrixDef_262 A.F t) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F s) (⊥ : A.M.Sub μ) := by
  rw [matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]

theorem core_arithmetic_eq_of_matrix_lem_4 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (matrixMatrixDef_262 A.F (s * t)) = (S.map (matrixMatrixDef_262 A.F t)).map (matrixMatrixDef_262 A.F s) := by
  rw [matrix_eq_lem_312, CoreArithmeticNs170.Sub.matrix_eq_lem_46]

theorem core_arithmetic_eq_of_matrix_lem_124 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.logPrimeSumDef_10 t S ≠ ∞) :
    A.B.tau_2 t S = (A.B.logPrimeSumDef_10 t S).toReal := by
  rw [CoreArithmeticNs2482.logPrimeSumDef_10, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), CoreArithmeticNs2482.tau_2]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem abs_exists_lem_250 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) (hS' : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.B.tau_2 t S + A.B.tau_2 t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.matrixMatrixPrimeDef ℓ t S + A.B.matrixMatrixPrimeDef ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [core_arithmetic_eq_of_matrix_lem_124 h, core_arithmetic_eq_of_matrix_lem_124 h', ← ENNReal.toReal_add h h', CoreArithmeticNs2482.logPrimeSumDef_10, CoreArithmeticNs2482.logPrimeSumDef_10,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem witt_subspace_eq_of_matrix_lem_78 (mul : CoreArithmeticNs3654) {S : A.M.Sub ι} (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.tau_2 (s * t) S + A.B.tau_2 t (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.tau_2 s (S.map (matrixMatrixDef_262 A.F t)) + A.B.tau_2 t S := by
  have hK : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    CoreArithmeticNs170.ConvexMeasureNs104.inf hS (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.bot μ))
  rw [abs_exists_lem_250 hS hK, abs_exists_lem_250 (CoreArithmeticNs170.ConvexMeasureNs104.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end CoreArithmeticNs3772

theorem core_arithmetic_eq_lem_7286 (mul : CoreArithmeticNs3654) : CoreArithmeticNs3772 := by
  intro A ι κ μ _ _ _ s t S hS
  have := CoreArithmeticNs3772.witt_subspace_eq_of_matrix_lem_78 mul hS s t
  simp only [combinatorics_graph_le_lem_16, CoreArithmeticNs3772.matrix_linear_eq_of_matrix_lem_934, CoreArithmeticNs3772.core_arithmetic_eq_of_matrix_lem_170, CoreArithmeticNs3772.core_arithmetic_eq_of_matrix_lem_4]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
