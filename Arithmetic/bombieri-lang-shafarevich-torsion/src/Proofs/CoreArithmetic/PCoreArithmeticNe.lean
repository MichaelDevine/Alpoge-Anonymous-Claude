import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.MatrixLinear.PCombinatoricsGraphNs6
import Proofs.MatrixLinear.MatrixLinearNs2644MatrixLinearMvpolyPart2
import Proofs.PolynomialRings.PPolynomialRingsSurjPart2
import Proofs.PolynomialRings.PPolynomialRingsExistsPart2
import Proofs.PolynomialRings.PInjEq330Part2
set_option autoImplicit false

namespace MatrixLinearNs2554.P
end MatrixLinearNs2554.P
namespace CoreArithmeticNs1970.P
open MatrixLinearNs2554 MatrixLinearNs2554.P
variable [MatrixLinearNs16]
theorem core_arithmetic_ne_zero_lem_70 (core_arithmetic_eq_lem_8186 : MatrixDetSumStruct18) (alg : ArtinGaloisStruct436) (reg : LinIndepAbsStruct) (ker : IsFinrankLePred12) (ht : ComplexAnalyticNs108) : MatrixLinearNs1854 :=
  matrix_linear_eq_lem_13616 (polynomial_rings_exists_lem_648 core_arithmetic_eq_lem_8186 alg reg) (gen alg reg ker) abs_eq_lem_1508 (polynomial_rings_le_lem_1402 ht)
end CoreArithmeticNs1970.P
