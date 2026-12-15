import Proofs.ConvexMeasure.CoreArithmeticNs2056ConvexMeasureLePart2

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2180

theorem matrix_eq_of_prime_lem_2 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.convex_measure_eq_lem_4092 S') =
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊔ S')) (A.B.IsPolynomialRingsExistsPred102 ℓ S ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ S') := by
  have cast : matrixMatrixDef_262 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, cast, A.B.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem_624,
      CoreArithmeticNs170.Sub.matrix_eq_lem,
    CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_log_eq_of_prime_lem (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.matrixPrimeDef_8 ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.convex_measure_eq_lem_4092 S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrix_eq_of_prime_lem_2]
  rfl

end CoreArithmeticNs2180

theorem core_arithmetic_eq_lem_584 : CoreArithmeticNs2180 := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.convex_measure_eq_lem_4092 S')
    (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 h h')
  simpa only [CoreArithmeticNs2180.matrix_log_eq_of_prime_lem] using ENNReal.summable_toReal fin

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
