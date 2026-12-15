import Proofs.ArtinGalois.ZMvpolyPolyMem
import Proofs.PolynomialRings.CoreArithmeticNs226ConvexMeasure106
import Proofs.CoreArithmetic.ComplexAnalyticNs78Pow
import Proofs.MatrixLinear.PolynomialRingsNs804SumLe616
import Proofs.PolynomialRings.PolynomialRingsNs804MvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs842Shift
import Proofs.ArtinGalois.ConvexMeasureSitesNsCardExists38
import Proofs.ComplexAnalytic.ComplexAnalyticNs52ArtinGaloisExists
import Proofs.MatrixLinear.ComplexAnalyticNs152MatrixLinearNs1610
import Proofs.PolynomialRings.MatrixLinearNs2644CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs1496MatrixLinearNs718
import Proofs.MatrixLinear.MatrixLinearNs1588MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs898PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs186Low

set_option autoImplicit false
namespace PureShimuraBounds.Z.CoreArithmeticNs186
open PureShimura PureShimura.Z
structure CoreArithmeticNs14 : Prop where
  (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (artin_galois_iff_lem_284 : G.IsComplexAnalyticExistsPred76) (matrix_linear_eq_lem_818 : G.IsComplexAnalyticMemPred) (matrixDef_332 : MatrixLinearNs1428) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) (pc : MatrixLinearNs806.TensorLiouvilleNs122)
  (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (f1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (t1 : MatrixLinearNs2372.MvpolyPolyStruct106) (ci : MatrixLinearNs2372.MatrixLinearNs1428.DerivInjStruct) (matrix_linear_ne_zero_lem_412 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred)
  (g1 : MatrixLinearNs790.PolynomialRingsNs1186) (coreArithmeticDef_2204 : MatrixLinearNs790.PolynomialRingsNs2176) (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (p2 : MatrixLinearNs2372.CurveReduction.BinaryPolynomial) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs2372.CurveReduction.MatrixLinearNs1854) (matrixMatrixDef_250 : ArtinGaloisNs298.H.MvpolyPolyInfPlaceStruct4 (CoreArithmeticNs1418.absDef_436 20))
theorem finrank_val_exists_of_mvpoly_poly_lem (o : CoreArithmeticNs14) (polyIdealPrimeDef : K.CardStruct106) (polynomial_rings_eq_lem_3196 : IsIdealAbsMemPred → IsCoeffNatDegTotDegExistsPred) (sum_le_lem_288 : IsAbelianHeightsEqPred326) (lv : IsMvpolyPolyTotDegExistsPred44) (fr : IsValNeZeroPred6) : IsLogHeightDiscrFinrankExistsPred30 :=
  have core_arithmetic_eq_of_matrix_lem_476 := ConvexMeasureSitesNs.core_arithmetic_eq_of_matrix_lem_476 o.cn o.matrix_linear_le_lem_368 o.a2 PureShimura.Z.A.matrix_linear_eq_lem_6230 (ConvexMeasureSitesNs.galois_mem_lem_4 o.hk o.pc)
  have sp := MatrixLinearNs2644.artin_galois_le_of_submodule_sum_lem o.p1 o.p2
  have eq := PolynomialRingsNs1496.core_arithmetic_eq_lem_18510 o.p1 o.p2 o.core_arithmetic_ne_zero_lem_70
  have artinGaloisDef_864 := PolynomialRingsNs804.polynomial_rings_le_lem_306 polyIdealPrimeDef o.f1 o.a2 o.p1 o.core_arithmetic_ne_zero_lem_70
  PureShimuraBounds.Z.matrix_linear_le_lem_4 core_arithmetic_eq_of_matrix_lem_476 o.h0 o.coreArithmeticDef_2204 (MatrixLinearNs2644.core_arithmetic_eq_lem_17752 o.artinGaloisDef_260) eq sp (PolynomialRingsNs1496.core_arithmetic_eq_lem_18274 o.p1 o.p2 o.core_arithmetic_ne_zero_lem_70 sp) (PolynomialRingsNs804.core_arithmetic_lt_lem_330 o.a2 o.p1 o.p2)
    (sum_le_lem_288 o.matrixMatrixDef_250 PolynomialRingsNs882.core_arithmetic_eq_lem_4152 eq sp (PolynomialRingsNs898.polynomial_rings_eq_lem_1626 o.artinGaloisDef_260 o.a2 o.f1 o.p1) (PolynomialRingsNs842.polynomial_rings_eq_lem_3938 o.f1 (polynomial_rings_eq_lem_3196 artinGaloisDef_864) artinGaloisDef_864) PolynomialRingsNs804.exp_abs_eq_lem (PolynomialRingsNs804.matrix_linear_eq_zero_lem_982 o.p1 o.core_arithmetic_ne_zero_lem_70))
    (CoreArithmeticNs226.sum_eq_lem_52 o.finrankDef_12 o.cn (CoreArithmeticNs3500.polynomial_rings_eq_lem_184 (PureShimura.Z.CoreArithmeticNs186.core_arithmetic_eq_lem_7348 o.cn o.matrix_linear_le_lem_368 o.coreArithmeticDef_1672) o.cn) (ConvexMeasureSitesNs.artin_galois_eq_lem_6632 o.finrankDef_12 o.ci) (ComplexAnalyticNs86.complex_analytic_eq_lem_536 o.t1 L.core_arithmetic_eq_lem_4782 L.core_arithmetic_mem_lem_478 o.artin_galois_iff_lem_284 o.matrix_linear_eq_lem_818 o.matrixDef_332)
      core_arithmetic_eq_of_matrix_lem_476 ComplexAnalyticNs78.pow ComplexAnalyticNs78.core_arithmetic_eq_lem_20522 ComplexAnalyticNs78.core_arithmetic_eq_lem_2194 (ComplexAnalyticNs152.matrix_linear_eq_lem_6404 o.cn) ComplexAnalyticNs52.complex_analytic_le_lem_42) lv (ConvexMeasureSitesNs.artin_galois_eq_lem_10372 o.g1 o.matrix_linear_ne_zero_lem_412 PureShimura.Z.A.matrix_linear_eq_lem_918 (ConvexMeasureSitesNs.galois_mem_lem_4 o.hk o.pc) K.CoreArithmeticNs186.polynomialRingsDef_528 fr)
end PureShimuraBounds.Z.CoreArithmeticNs186
