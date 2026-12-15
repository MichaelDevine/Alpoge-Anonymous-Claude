import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 CoreArithmeticNs170 CoreArithmeticNs170.Sub

namespace WittSubspaceNs236
variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem witt_subspace_eq_of_matrix_lem_128 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (det_exists_lem_30 : A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) = A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ tensorLiouvilleDef_10 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel ((A.B.IsPolynomialRingsExistsPred102 ℓ S).map t) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower ϑ ((A.B.IsPolynomialRingsExistsPred102 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixMatrixDef_262 A.F t))) := by
  have e := CoreArithmeticNs1216.core_arithmetic_eq_of_matrix_lem_202 t (A.B.prop_fld_224 ℓ S).1 (det_exists_lem_30 ▸ (A.B.prop_fld_224 ℓ _).1) h
  rw [← det_exists_lem_30, (A.B.prop_fld_224 ℓ S).2, (A.B.prop_fld_224 ℓ _).2, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (ConvexMeasureNs826.matrix_le_lem_220 _)) (mul_nonneg h (ConvexMeasureNs826.matrix_le_lem_220 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end WittSubspaceNs236

theorem witt_subspace_eq_lem_2486 (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) : WittSubspaceNs236 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : matrixMatrixDef_262 A.F (q • t) = (q : A.F) • matrixMatrixDef_262 A.F t := by
    ext
    simp [matrixMatrixDef_262]
  have hC := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.matrix_mem_fld_2 t _ (A.B.prop_fld_224 ℓ S).1.1
  have e' : (A.B.IsPolynomialRingsExistsPred102 ℓ S).map (q • t) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (padicValInt ℓ q) ((A.B.IsPolynomialRingsExistsPred102 ℓ S).map t) := by
    rw [← A.B.coeffAbsSumDef ℓ _ hC q hq, Sub.matrix_eq_lem_46, Matrix.smul_mul, Matrix.one_mul]
  rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, e, matrix_linear_eq_of_matrix_lem_842 (Int.cast_ne_zero.2 hq).isUnit,
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel_add (core_arithmetic_le_lem_4274 q t _) (IsPolynomialRingsExistsPred102 A ℓ t S).2.2.2, e',
    WittSubspaceNs236.witt_subspace_eq_of_matrix_lem_128 A ℓ t S (IsPolynomialRingsExistsPred102 A ℓ t S).2.2.1 (Nat.cast_nonneg _), CoreArithmeticNs2482.matrixMatrixPrimeDef]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
