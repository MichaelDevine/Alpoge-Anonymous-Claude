import Proofs.ConvexMeasure.CoreArithmeticNs2056ConvexMeasureLePart2

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

private theorem matrix_eq_lem_1782 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.IsPolynomialRingsExistsPred102 q (S ⊓ S') = A.B.IsPolynomialRingsExistsPred102 q S ⊓ A.B.IsPolynomialRingsExistsPred102 q S' := by
  classical
  simpa only [CoreArithmeticNs3282.matrix_inj_exists_lem_8, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using A.B.core_arithmetic_eq_of_matrix_prime_lem_12 q 1 S S'

private theorem matrix_eq_of_prime_lem_4 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.matrixMatrixPrimeDef q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.convex_measure_eq_lem_4092 S') =
      (A.B.pl q).T.rel (A.B.IsPolynomialRingsExistsPred102 q (S ⊔ S')) (A.B.IsPolynomialRingsExistsPred102 q S ⊔ A.B.IsPolynomialRingsExistsPred102 q S') := by
  have cast : matrixMatrixDef_262 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [CoreArithmeticNs2482.matrixMatrixPrimeDef, cast, A.B.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]

private theorem core_arithmetic_ne_of_prime_lem_2 (A : ConvexMeasureReductionNs) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.ConvexMeasureNs104 S)
    (hS' : A.ConvexMeasureNs104 S') : (A.B.pl q).T.rel (A.B.IsPolynomialRingsExistsPred102 q (S ⊔ S')) (A.B.IsPolynomialRingsExistsPred102 q S ⊔ A.B.IsPolynomialRingsExistsPred102 q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.convex_measure_eq_lem_4092 S')
      (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← matrix_eq_of_prime_lem_4]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem core_arithmetic_eq_lem_12714 : IsPrimeLePred92 := by
  intro A q S S' n hS hS'
  simp only [CoreArithmeticNs2482.primePrimeDef_26, CoreArithmeticNs2482.matrixPrimeDef_8, matrix_eq_lem_1782]
  exact Closed2.convex_measure_le_lem_3402 (A.B.prop_fld_224 q S).1 (A.B.prop_fld_224 q S').1 (A.B.prop_fld_224 q _).1
    ((A.B.IsPolynomialRingsExistsPred102 q).mono.le_map_sup S S') (core_arithmetic_ne_of_prime_lem_2 A q hS hS') n.pt.2

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
