import Proofs.MatrixLinear.PCombinatoricsGraphNs6Part2
import Proofs.MatrixLinear.MatrixLinearNs2644MatrixLinearMvpoly
import Proofs.PolynomialRings.PPolynomialRingsSurj
import Proofs.PolynomialRings.PPolynomialRingsExists
import Proofs.PolynomialRings.PInjEq330
set_option autoImplicit false

namespace MatrixLinearNs2554.P
theorem core_arithmetic_ne_zero_lem_70 (core_arithmetic_eq_lem_8186 : MatrixDetSumStruct18) (alg : ArtinGaloisStruct436) (reg : LinIndepAbsStruct) (ker : IsFinrankLePred12) (ht : ComplexAnalyticNs108) : MatrixLinearNs1854 :=
  matrix_linear_eq_lem_13616 (polynomial_rings_exists_lem_648 core_arithmetic_eq_lem_8186 alg reg) (gen alg reg ker) abs_eq_lem_1508 (polynomial_rings_le_lem_1402 ht)
end MatrixLinearNs2554.P
