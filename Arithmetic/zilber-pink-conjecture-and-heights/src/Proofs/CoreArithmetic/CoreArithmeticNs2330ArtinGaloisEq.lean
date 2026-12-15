import Proofs.CoreArithmetic.XCoreArithmeticEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs2402AbsEq412
import Proofs.CoreArithmetic.CoreArithmeticNs2402PolynomialRingsSurj
import Proofs.CoreArithmetic.CoreArithmeticNs2402Low

set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2330
open X CoreArithmeticNs2402
variable (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (w : IsNcardAbsExistsPred22)
include ty artinGaloisDef_1108 fb
theorem artin_galois_eq_lem_742 : IsIdealMonoExistsPred2 → IsIdealCoprimeExistsPred2 := ArtinGaloisNs2444 (core_arithmetic_eq_lem_11536 ty fb artinGaloisDef_1108)
include nat w
theorem core_arithmetic_eq_lem_17650 : IsSubmoduleAbsExistsPred60 → IsCoreArithmeticEqPred118 → IsMvpolyPolyHasDerivEventuallyPred2 → IsCoreArithmeticExistsPred52 → IsCoreArithmeticExistsPred470 → IsMatrixLinearEqPred1208 → IsSurjExistsPred2 → IsCoreArithmeticEqPred754 → IsArtinGaloisExistsPred218 → IsCoreArithmeticExistsPred446 → IsCoreArithmeticExistsPred508 → IsCoreArithmeticExistsPred290 → IsArtinGaloisExistsPred140 := core_arithmetic_prop_lem_288 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w)
variable (core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12) (matrix_linear_eq_lem_308 : IsIdealExistsPred44)
include core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308
theorem core_arithmetic_eq_lem_20868 (cp : IsMatrixLinearEqPred1916) : MeasurableExpNormStruct → IsCoreArithmeticEqPred754 := core_arithmetic_eq_lem_11432 (polynomial_rings_le_lem_1506 (core_arithmetic_eq_lem_20176 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) (core_arithmetic_eq_lem_11536 ty fb artinGaloisDef_1108) core_arithmetic_eq_lem_3080 cp)
theorem polynomial_rings_exists_lem_142 (cp : IsMatrixLinearEqPred1916) : IsCoreArithmeticExistsPred52 → IsIdealCoprimeExistsPred4 → IsArtinGaloisExistsPred218 := polynomial_rings_eq_lem_5700 (polynomial_rings_le_lem_1506 (core_arithmetic_eq_lem_20176 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) (core_arithmetic_eq_lem_11536 ty fb artinGaloisDef_1108) core_arithmetic_eq_lem_3080 cp)
theorem core_arithmetic_eq_lem_8194 (abs_lt_lem_178 : IsCoreArithmeticMemPred56) (ArtinGaloisNs2444 : IsIdealCoprimeExistsPred2) (witt_subspace_eq_lem_1904 : IsIdealMonoExistsPred2) (den : IsCoreArithmeticExistsPred418) (core_arithmetic_eq_lem_15832 : IsIdealMemPred14) (aut : MatrixLinearNs1452.IsArtinGaloisExistsPred448) : IsCoreArithmeticExistsPred52 → IsCoprimeEqPred → IsIdealExistsPred54 → IsPolynomialRingsExistsPred184 :=
  polynomial_rings_prop_of_surj_lem (core_arithmetic_eq_lem_17826 (core_arithmetic_eq_lem_20176 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den) (core_arithmetic_eq_lem_10180 w core_arithmetic_eq_lem_15832) (artin_galois_exists_lem_598 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) aut)

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2330
