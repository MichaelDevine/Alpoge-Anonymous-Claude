import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_eq_lem_17958 : IsPrimeEqPred134 := by
  intro A ℓ U U'
  have h := A.B.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : matrixMatrixDef_262 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using h

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
