import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.PolynomialRings.PolynomialRingsNs2134ProdExists2

set_option autoImplicit false
namespace ProjectiveVarieties.K
theorem core_arithmetic_eq_lem_8400 : CoreArithmeticStruct478 → IsMatrixLinearExistsPred378 := fun o Ω _ _ _ _ _ _ _ _ _ _ _ _ _ y μ _ tb polynomial_rings_iff_lem_218 _ IsNormAbsLtPred abs_lt_lem_418 =>
  ⟨PolynomialRingsNs2134.nu_2 Ω y μ, PolynomialRingsNs2134.matrix_linear_ne_zero_lem_22 o.val_exists_lem_48 o.matrixLinearDef_1116 o.val_iff_lem_404 o.val_abs_ne_zero_lem_4 o.val_exists_lem_172 o.matrix_linear_eq_lem_10120 tb polynomial_rings_iff_lem_218 IsNormAbsLtPred.2.1 abs_lt_lem_418, PolynomialRingsNs2134.abs_exists_lem_386 IsNormAbsLtPred.2.1, fun _ _ _ _ _ _ h => if_pos h⟩
end ProjectiveVarieties.K
