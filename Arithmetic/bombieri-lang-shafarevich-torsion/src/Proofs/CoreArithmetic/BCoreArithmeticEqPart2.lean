import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.PolynomialRingsNs2174AbsMem234
import Proofs.CoreArithmetic.CoreArithmeticNs2340MatrixLinearMem
set_option autoImplicit false

namespace ProjectiveVarieties.B

theorem core_arithmetic_eq_lem_19192 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 → IsMatrixCoeffExistsPred → IsPolynomialRingsEqPred414 → IsMatrixExistsPred236 := fun o =>
  PolynomialRingsNs2174.ideal_exists_of_prime_lem o.val_fld_4424 o.val_fld_5140 o.val_fld_5356 o.down fun _ _ _ _ _ h => CoreArithmeticNs2340.matrix_linear_mem_lem_1994 AlgebraicNumbers h

end ProjectiveVarieties.B
