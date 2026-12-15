import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2648

theorem core_arithmetic_eq_of_matrix_lem_658 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    matrixMatrixDef_262 R (t - t') = matrixMatrixDef_262 R t - matrixMatrixDef_262 R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem core_arithmetic_le_of_matrix_prime_lem (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t - matrixMatrixDef_262 A.F t') (⊥ : A.M.Sub κ)) :
    A.B.IsPolynomialRingsExistsPred102 ℓ S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t - t') ⊥ := by
  rw [← core_arithmetic_eq_of_matrix_lem_658] at h
  have det_exists_lem_30 := (IsPolynomialRingsExistsPred102 A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at det_exists_lem_30
  rw [det_exists_lem_30]
  exact inf_le_right

end CoreArithmeticNs2648

theorem core_arithmetic_eq_lem_11914 (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) : CoreArithmeticNs2648 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, CoreArithmeticNs2482.matrixMatrixPrimeDef, CombinatoricsGraphNs838.matrix_linear_eq_of_zmod_lem h,
    CombinatoricsGraphNs838.matrix_linear_eq_of_zmod_lem (CoreArithmeticNs2648.core_arithmetic_le_of_matrix_prime_lem IsPolynomialRingsExistsPred102 A ℓ h)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
