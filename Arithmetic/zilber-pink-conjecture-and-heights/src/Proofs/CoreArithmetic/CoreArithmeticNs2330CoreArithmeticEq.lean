import Proofs.CoreArithmetic.CoreArithmeticNs2330ArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticIdealPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmetic1538
import Proofs.CoreArithmetic.XCoreArithmeticEqPart5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2330
open X CoreArithmeticNs2402
variable (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (w : IsNcardAbsExistsPred22)
include ty artinGaloisDef_1108 fb
theorem core_arithmetic_eq_lem_1990 : IsIdealMonoExistsPred → IsIdealCoprimeExistsPred6 := core_arithmetic_eq_lem_14236 (core_arithmetic_eq_lem_25226 ty fb artinGaloisDef_1108)
include nat w
theorem core_arithmetic_eq_lem_1646 : IsPolynomialRingsEqPred1474 → IsCoreArithmeticEqPred1658 → IsCoreArithmeticExistsPred512 → IsCoreArithmeticExistsPred36 → IsCoreArithmeticExistsPred286 → IsCoreArithmeticExistsPred192 → IsCoreArithmeticExistsPred240 → IsCoreArithmeticEqPred1492 → IsCoreArithmeticExistsPred334 → IsCoreArithmeticExistsPred246 → IsCoreArithmeticExistsPred414 → IsCoreArithmeticExistsPred520 → IsCoreArithmeticExistsPred68 := core_arithmetic_prop_lem_1538 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w)
variable (core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12) (matrix_linear_eq_lem_308 : IsIdealExistsPred24)
include core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308
theorem core_arithmetic_eq_lem_24250 (cp : IsMatrixLinearEqPred1916) : IsCoreArithmeticExistsPred44 → IsCoreArithmeticEqPred1492 := core_arithmetic_eq_lem_2852 (core_arithmetic_eq_lem_1138 (core_arithmetic_eq_lem_11838 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) (core_arithmetic_eq_lem_25226 ty fb artinGaloisDef_1108) core_arithmetic_eq_lem_3080 cp)
theorem core_arithmetic_eq_lem_1344 (cp : IsMatrixLinearEqPred1916) : IsCoreArithmeticExistsPred36 → IsIdealCoprimeExistsPred8 → IsCoreArithmeticExistsPred334 := core_arithmetic_eq_lem_16018 (core_arithmetic_eq_lem_1138 (core_arithmetic_eq_lem_11838 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) (core_arithmetic_eq_lem_25226 ty fb artinGaloisDef_1108) core_arithmetic_eq_lem_3080 cp)
theorem core_arithmetic_eq_lem_7458 (abs_lt_lem_178 : IsCoreArithmeticMemPred52) (ArtinGaloisNs2444 : IsIdealCoprimeExistsPred6) (witt_subspace_eq_lem_1904 : IsIdealMonoExistsPred) (den : IsCoreArithmeticExistsPred294) (core_arithmetic_eq_lem_15832 : IsIdealMemPred16) (aut : MatrixLinearNs1452.IsCoreArithmeticIffPred38) : IsCoreArithmeticExistsPred36 → IsCoprimeEqPred → IsIdealExistsPred72 → IsCoprimeExistsPred :=
  core_arithmetic_eq_lem_25054 (core_arithmetic_eq_lem_22238 (core_arithmetic_eq_lem_11838 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den) (core_arithmetic_eq_lem_13124 w core_arithmetic_eq_lem_15832) (core_arithmetic_eq_lem_12020 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) aut)
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2330
