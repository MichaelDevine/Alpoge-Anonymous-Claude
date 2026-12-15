import Proofs.MatrixLinear.AMvpolyPolyTot
import Proofs.MatrixLinear.AMatrixLinearEventually
import Proofs.MatrixLinear.AMatrixLinearNs16
import Proofs.CoreArithmetic.CoreArithmeticNs3368MatrixLinearNs1586
import Proofs.MatrixLinear.CoreArithmeticNs3368MatrixLinearLe
import Proofs.TensorLiouville.CoreArithmeticNs3740TensorLiouvilleEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3740CombinatoricsGraphMem
import Proofs.MatrixLinear.CoreArithmeticNs3740DiffSumMem
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs2522
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearEqPart3
import Proofs.MatrixLinear.CoreArithmeticNs3740SumEqZero
import Proofs.CoreArithmetic.CoreArithmeticNs3740AbsLt246
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixEq1202
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixEq1308
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinear394
import Proofs.ConvexMeasure.CoreArithmeticNs3740DetAbsMem
import Proofs.ConvexMeasure.CoreArithmeticNs3740ConvexMeasureEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3740CombinatoricsGraph496
import Proofs.CombinatoricsGraph.UMatrixEq926
import Proofs.MatrixLinear.UMatrixLinearEqPart4
import Proofs.CoreArithmetic.UCoreArithmeticEqPart4
import Proofs.MatrixLinear.UConvexMeasureLt
import Proofs.MatrixLinear.UMatrixLinearDvd
import Proofs.CombinatoricsGraph.UCard6
import Proofs.CoreArithmetic.HMatrixLinearExists
import Proofs.MatrixLinear.HMatrixEq1370
import Proofs.CoreArithmetic.HComputableExists16
import Proofs.MatrixLinear.MatrixLinearNs126MatrixMemDet
import Proofs.MatrixLinear.MatrixLinearNs1124MatrixLinearIff
import Proofs.MatrixLinear.EMatrixLinearEqPart4
import Proofs.MatrixLinear.EMatrixEq192
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs1676DetEq342
import Proofs.ConvexMeasure.ConvexMeasureNs670MvpolyPolySupp
import Proofs.ConvexMeasure.ConvexMeasureNs670MatrixEq760
import Proofs.MatrixLinear.MSumLt
import Proofs.ConvexMeasure.MConvexMeasurePrime
import Proofs.CoreArithmetic.VCoreArithmeticIff
import Proofs.CombinatoricsGraph.VDiffOnDiff

set_option autoImplicit false
namespace PureShimura.PolynomialRingsNs1568.CoreArithmeticNs186
open CoreArithmeticNs3740

structure MatrixLinearNs2470 : Prop where
  cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred
  matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10
  finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8
  IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302
  core_arithmetic_le_lem_6338 : F.MatrixLinearNs992
  matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504
  sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94
  sum_prop_of_coeff_lem : MatrixLinearNs1452.IsSubmoduleEqZeroPred8
  matrix_linear_eq_lem_1756 : PureShimura.E.IsMatrixLinearExistsPred252
variable (o : MatrixLinearNs2470)
include o
theorem mvpoly_poly_eq_lem_4 : ArtinGaloisNs3102 := A.mvpoly_poly_eq_lem_4 o.cn o.matrix_linear_le_lem_368
theorem tensorKronecker : ArtinGaloisStruct496 := A.matrix_linear_eq_lem_5284 o.cn o.matrix_linear_le_lem_368
theorem abelian_heights_le_lem_14 : CoreArithmeticNs938 := CoreArithmeticNs3368.abelian_heights_le_lem_14 (tensorKronecker o)
theorem artin_galois_eq_lem_5994 : IsPolynomialRingsNeZeroPred40 := CoreArithmeticNs3368.artin_galois_eq_lem_5994 (tensorKronecker o)
theorem computable_eq_lem_18 : artinGaloisDef_846 := combinatorics_graph_eq_lem_4708 (tensorKronecker o) (abelian_heights_le_lem_14 o) tensor_liouville_eq_lem_512
theorem IsSumZmodLePred8 : W.IsAnalyticNormLePred := matrix_linear_eq_lem_3026 (tensorKronecker o) (abelian_heights_le_lem_14 o) (artin_galois_eq_lem_5994 o)
theorem sum_le_lem_1426 : IsCardExistsPred132 := U.sum_le_lem_1426 o.matrix_linear_exists_lem_470 o.sqrtNormIntegralDef matrix_linear_eq_lem_11960
theorem core_arithmetic_eq_lem_10090 : IsMatrixLinearExistsPred208 := U.core_arithmetic_eq_lem_10090 (sum_le_lem_1426 o)
theorem matrix_linear_exists_lem_22 : IsMatrixExistsPred16 := CoreArithmeticNs3740.H.matrix_linear_exists_lem_22 (sum_le_lem_1426 o) U.matrix_linear_exists_lem_564 abs_lt_lem_246
theorem matrix_linear_prop_lem_1924 : IsCompactEventuallyPred := CoreArithmeticNs3740.H.matrix_linear_prop_lem_1924 o.matrix_linear_le_lem_368 o.finrankDef_12 o.IsNormLePred22 (abelian_heights_le_lem_14 o)
theorem matrix_linear_eq_lem_3886 : MatrixLinearNs1676.IsSubmoduleExistsPred8 := MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_lem_3886 (abelian_heights_le_lem_14 o) MatrixLinearNs1124.matrix_linear_iff_lem_946
theorem polynomial_rings_dvd_of_mvpoly_poly_lem : W.WittSubspaceNs386 := CoreArithmeticNs3740.E.polynomial_rings_dvd_of_mvpoly_poly_lem (mvpoly_poly_eq_lem_4 o) (tensorKronecker o) A.mvpolyPolySumDef (abelian_heights_le_lem_14 o) (artin_galois_eq_lem_5994 o) (matrix_linear_eq_lem_11602 o.matrix_linear_exists_lem_470 o.sqrtNormIntegralDef) (CoreArithmeticNs3740.E.matrix_linear_eq_lem_3254 A.mvpolyPolySumDef matrix_linear_eq_lem_13538) MatrixLinearNs1124.matrix_linear_iff_lem_946
theorem core_arithmetic_eq_lem_9206 : MatrixLinearNs1676.IsMatrixLinearExistsPred610 := MatrixLinearNs1676.matrix_linear_eq_lem_10082 (mvpoly_poly_eq_lem_4 o) (tensorKronecker o) A.polynomial_rings_ne_zero_lem_88 (polynomial_rings_dvd_of_mvpoly_poly_lem o) (matrix_linear_eq_lem_3886 o) MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_exists_of_surj_lem
theorem matrix_linear_eq_lem_192 : W.IsArtinGaloisEqPred1606 := ConvexMeasureNs670.matrix_linear_eq_lem_192 o.cn (mvpoly_poly_eq_lem_4 o) (tensorKronecker o) A.mvpolyPolySumDef (abelian_heights_le_lem_14 o) (artin_galois_eq_lem_5994 o) combinatorics_graph_eq_lem_1980
  (ConvexMeasureNs670.proj o.cn o.matrix_linear_le_lem_368 (mvpoly_poly_eq_lem_4 o) (tensorKronecker o) A.mvpolyPolySumDef (abelian_heights_le_lem_14 o) (artin_galois_eq_lem_5994 o) convex_measure_eq_lem_810 (convex_measure_eq_lem_4268 (tensorKronecker o) A.mvpolyPolySumDef (abelian_heights_le_lem_14 o) tensor_liouville_eq_lem_512))
variable (matrix_sum_eq_zero_lem_18 : IsConvexMeasureExistsPred44)
include matrix_sum_eq_zero_lem_18
theorem core_arithmetic_ne_zero_lem_632 : MatrixLinearSpanNs2 := matrix_linear_eq_lem_13304 o.cn o.matrix_linear_le_lem_368 (tensorKronecker o) (abelian_heights_le_lem_14 o) (computable_eq_lem_18 o) matrix_sum_eq_zero_lem_18
theorem bij_dvd_lem : IsBijExistsPred2 := M.bij_dvd_lem (tensorKronecker o) A.mvpolyPolySumDef (abelian_heights_le_lem_14 o) matrix_sum_eq_zero_lem_18 (MatrixLinearNs126.sum_eq_lem_2258 A.mvpolyPolySumDef).1 (mvpoly_poly_eq_lem_4 o) A.polynomial_rings_ne_zero_lem_88 o.matrix_linear_exists_lem_470 o.sqrtNormIntegralDef (M.schemes_curves_eq_lem_1218 A.mvpolyPolySumDef o.sum_prop_of_coeff_lem) o.matrix_linear_eq_lem_1756 (U.convex_measure_eq_lem_7024 (sum_le_lem_1426 o))
omit o in
theorem core_arithmetic_eq_lem_11764 : IsMatrixLinearExistsPred504 := U.core_arithmetic_eq_lem_11764 matrix_sum_eq_zero_lem_18 matrix_linear_eq_lem_6322 CoreArithmeticNs3368.polynomial_rings_eq_lem_776
theorem core_arithmetic_eq_lem_24946 : IsMatrixLinearEqZeroPred4 := MatrixLinearNs1676.V.core_arithmetic_eq_lem_702 o.cn o.core_arithmetic_le_lem_6338 (tensorKronecker o) (abelian_heights_le_lem_14 o) (core_arithmetic_eq_lem_10090 o) (U.card_le_of_mvpoly_poly_lem_20 matrix_sum_eq_zero_lem_18) (matrix_linear_exists_lem_22 o) (IsSumZmodLePred8 o) (core_arithmetic_ne_zero_lem_632 o matrix_sum_eq_zero_lem_18) (core_arithmetic_eq_lem_11764 matrix_sum_eq_zero_lem_18)
theorem core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6 := MatrixLinearNs1676.V.core_arithmetic_eq_lem_10460 o.cn o.core_arithmetic_le_lem_6338 (tensorKronecker o) (abelian_heights_le_lem_14 o) (core_arithmetic_eq_lem_10090 o) (U.card_le_of_mvpoly_poly_lem_20 matrix_sum_eq_zero_lem_18) (matrix_linear_exists_lem_22 o) (IsSumZmodLePred8 o) (core_arithmetic_ne_zero_lem_632 o matrix_sum_eq_zero_lem_18) A.mvpolyPolySumDef (bij_dvd_lem o matrix_sum_eq_zero_lem_18) (core_arithmetic_eq_lem_11764 matrix_sum_eq_zero_lem_18) (matrix_linear_eq_lem_3886 o)
theorem core_arithmetic_eq_lem_9110 : MatrixLinearNs1676.IdealSubmodulePrimeStruct2 := MatrixLinearNs1676.V.core_arithmetic_eq_lem_22876 o.cn o.core_arithmetic_le_lem_6338 (tensorKronecker o) (abelian_heights_le_lem_14 o) (core_arithmetic_eq_lem_10090 o) (U.card_le_of_mvpoly_poly_lem_20 matrix_sum_eq_zero_lem_18) (matrix_linear_exists_lem_22 o) (IsSumZmodLePred8 o) (core_arithmetic_ne_zero_lem_632 o matrix_sum_eq_zero_lem_18) A.mvpolyPolySumDef (bij_dvd_lem o matrix_sum_eq_zero_lem_18)
theorem low : MatrixLinearNs1676.IsLogExpExistsPred4 := MatrixLinearNs1676.V.matrix_linear_eq_zero_lem_228 o.cn (tensorKronecker o) (abelian_heights_le_lem_14 o) (artin_galois_eq_lem_5994 o) MatrixLinearNs1676.det_eq_lem_342 (core_arithmetic_eq_lem_10090 o) (U.card_le_of_mvpoly_poly_lem_20 matrix_sum_eq_zero_lem_18) (matrix_linear_exists_lem_22 o) (IsSumZmodLePred8 o) (core_arithmetic_ne_zero_lem_632 o matrix_sum_eq_zero_lem_18) (core_arithmetic_eq_lem_9206 o) (matrix_linear_eq_lem_3886 o)

end PureShimura.PolynomialRingsNs1568.CoreArithmeticNs186
