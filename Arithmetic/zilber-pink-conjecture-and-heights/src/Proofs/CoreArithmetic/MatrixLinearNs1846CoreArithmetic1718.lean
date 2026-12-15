import Proofs.CoreArithmetic.MatrixLinearNs1846CoreArithmetic3582
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.HCoreArithmeticLe
import Proofs.MatrixLinear.HMatrixLinearExistsPart2
import Proofs.MatrixLinear.HMatrixLinearExists
import Proofs.PolynomialRings.HPolynomialRingsLe
import Proofs.PolynomialRings.HPolynomialRingsEqPart2
import Proofs.PolynomialRings.HPolynomialRingsEqPart4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1846
open CoreArithmeticNs3740 MatrixLinearNs1676
theorem core_arithmetic_prop_lem_1718 (lv : PureShimuraBounds.CoreArithmeticNs3752.IsMatrixLinearExistsPred50) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (mu : MatrixLinearNs656) (up : MatrixLinearNs2050) (norm_iff_lem_82 : MatrixLinearNs2556)
    (matrix_linear_le_lem_1054 : U.PolynomialRingsNs986) (matrixDetMatrixDef_20 : MatrixLinearNs2684) (matrix_linear_eq_zero_lem_412 : IsMatrixLinearExistsPred346) (s1 : MatrixLinearNs594) (core_arithmetic_eq_lem_9302 : MatrixLinearNs1258) (IsNormAbsLtPred : MatrixLinearNs2118.PolynomialRingsNs258) (convexMeasureDef_662 : MatrixLinearNs1676.MatrixLinearNs2130) (fg : IsNormExistsPred60) (matrix_linear_eq_lem_7214 : MatrixLinearNs1964) (matrix_linear_mem_of_tendsto_lem_2 : MatrixLinearNs1732)
    (matrix_linear_eq_lem_5338 : MatrixLinearNs1684) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (core_arithmetic_prop_lem_3660 : MatrixLinearNs1106) (abs_eq_lem_212 : MatrixLinearNs1986) (core_arithmetic_eq_lem_20566 : MatrixLinearNs294) (mvpolyPolyDef_720 : MatrixLinearNs1846.MatrixLinearNs1228) (core_arithmetic_eq_lem_20200 : MatrixLinearNs1846.MatrixLinearNs1448) (matrix_linear_eq_lem_6678 : MatrixLinearNs1846.MatrixLinearNs486) : MatrixLinearNs1846.MatrixLinearNs1382 :=
  have artin_galois_eq_lem_6500 := MatrixLinearNs2118.H.matrix_linear_eq_lem_3656 cn matrix_linear_le_lem_368 core_arithmetic_le_lem_6338 IsNormAbsLtPred matrixDetMatrixDef_20 core_arithmetic_eq_lem_9302 convexMeasureDef_662
  MatrixLinearNs2118.H.polynomial_rings_eq_lem_7102 (Ab.H.core_arithmetic_prop_lem_2698 matrix_linear_eq_lem_7214 matrix_linear_mem_of_tendsto_lem_2 matrix_linear_eq_lem_5338 cn mu sum_eq_lem_2258 core_arithmetic_prop_lem_3660 abs_eq_lem_212 core_arithmetic_eq_lem_20566 core_arithmetic_eq_lem_20200 matrix_linear_eq_lem_6678 (MatrixLinearNs2322.H.polynomial_rings_prop_lem_1484 lv a2 core_arithmetic_le_lem_6338 cn h_step_hyp_5834 mu mvpolyPolyDef_720 up norm_iff_lem_82 matrix_linear_le_lem_1054 matrixDetMatrixDef_20 matrix_linear_eq_zero_lem_412 s1)
    (MatrixLinearNs2118.H.matrix_linear_prop_lem_1480 sqrtNormIntegralDef core_arithmetic_le_lem_6338 mu up norm_iff_lem_82 fg matrixDetMatrixDef_20 core_arithmetic_eq_lem_9302 artin_galois_eq_lem_6500 W.PolynomialRingsNs1122.H.polynomial_rings_eq_lem_768)) artin_galois_eq_lem_6500
end PureShimura.MatrixLinearNs1846
