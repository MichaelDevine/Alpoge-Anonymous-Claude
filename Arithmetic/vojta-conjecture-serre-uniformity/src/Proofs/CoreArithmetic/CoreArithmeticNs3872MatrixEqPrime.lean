import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace CoreArithmeticNs2180

theorem matrix_eq_of_prime_lem_4 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.convex_measure_eq_lem_4092 U') =
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U')) (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ U') := by
  have cast : matrixMatrixDef_262 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [CoreArithmeticNs2482.matrixMatrixPrimeDef, cast, A.B.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_ne_lem_10 (A : ConvexMeasureReductionNs) {U U' : A.M.Sub Unit} (hU : A.ConvexMeasureNs104 U) (hU' : A.ConvexMeasureNs104 U') :
    A.B.logPrimeSumDef_10 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.convex_measure_eq_lem_4092 U') ≠ ∞ :=
  A.dg.summable _ _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hU hU')

theorem core_arithmetic_ne_of_log_prime_lem {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem log_prime_eq_lem {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end CoreArithmeticNs2180

open CoreArithmeticNs2180 in
theorem core_arithmetic_eq_lem_584 : CoreArithmeticNs2180 := by
  intro A U U' hU hU'
  have h := matrix_ne_lem_10 A hU hU'
  simp only [CoreArithmeticNs2482.logPrimeSumDef_10, matrix_eq_of_prime_lem_4] at h
  exact ⟨core_arithmetic_ne_of_log_prime_lem h, log_prime_eq_lem h⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
