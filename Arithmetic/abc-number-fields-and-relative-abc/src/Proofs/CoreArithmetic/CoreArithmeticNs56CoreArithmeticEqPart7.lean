import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLePart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3466

variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_eq_lem_14748 : A.B.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub ι) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow ι :=
  CoreArithmeticNs1216.core_arithmetic_eq_lem_12322 (A.B.prop_fld_224 ℓ ⊤).1 CoreArithmeticNs1216.card_eq_zero_lem_52 (A.B.prop_fld_224 ℓ ⊤).1.2.1 (by
    rw [(A.B.prop_fld_224 ℓ ⊤).2, CoreArithmeticNs1216.matrix_card_le_lem_34, ConvexMeasureNs826.card_eq_lem_38, A.mass_2, mul_one])

theorem matrix_eq_lem_1346 : A.B.IsPolynomialRingsExistsPred102 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (CoreArithmeticNs1216.core_arithmetic_eq_lem_12322 CoreArithmeticNs1216.convex_measure_eq_zero_lem_876 (A.B.prop_fld_224 ℓ ⊥).1 bot_le
    (by rw [(A.B.prop_fld_224 ℓ ⊥).2, CoreArithmeticNs1216.core_arithmetic_eq_zero_lem_786, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm

theorem core_arithmetic_eq_of_matrix_lem_190 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) =
        A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ := by
  rw [A.B.core_arithmetic_eq_of_matrix_prime_lem_12, matrix_eq_lem_1346]

omit [Fintype ι] [Fintype κ] in
theorem matrix_le_lem_258 (t : Matrix κ ι ℤ) : matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 A.F) t) = matrixMatrixDef_262 A.F t := by
  ext k i
  simp [matrixLinearDef_18, matrixMatrixDef_262]

theorem core_arithmetic_le_of_matrix_lem_40 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) :=
  calc (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t = A.B.op ℓ (matrixMatrixDef_262 (𝓞 A.F) t) (A.B.IsPolynomialRingsExistsPred102 ℓ S) := (A.B.matrix_eq_fld_2 ℓ t _).symm
    _ ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 A.F) t))) := A.B.matrix_fld_12 ℓ _ S
    _ = A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) := by rw [matrix_le_lem_258]

end CoreArithmeticNs3466

theorem core_arithmetic_eq_lem_7866 : CoreArithmeticNs3466 := fun A ℓ _ _ _ _ t S =>
  ⟨CoreArithmeticNs3466.core_arithmetic_eq_lem_14748 A ℓ, CoreArithmeticNs3466.matrix_eq_lem_1346 A ℓ, CoreArithmeticNs3466.core_arithmetic_eq_of_matrix_lem_190 A ℓ t S,
      CoreArithmeticNs3466.core_arithmetic_le_of_matrix_lem_40 A ℓ t S⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
