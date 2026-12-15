import Proofs.CoreArithmetic.CoreArithmeticEqPart57
import Proofs.CoreArithmetic.RCoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs518Inj
import Proofs.SchemesCurves.SchemesCurvesNs370MatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs2562MvpolyPolyExists
import Proofs.SchemesCurves.SchemesCurvesNs24DiffDerivEq
import Proofs.ArtinGalois.PolynomialRingsNs526ArtinGaloisIff
import Proofs.CoreArithmetic.PolynomialRingsNs526MatrixEq2266
import Proofs.CoreArithmetic.PolynomialRingsNs526MatrixDetNe
import Proofs.MatrixLinear.PolynomialRingsNs526Exp4
import Proofs.SchemesCurves.SchemesCurvesNs568AbelianHeightsNs16
import Proofs.AbelianHeights.CoreArithmeticNs1658MvpolyPolyDvd
import Proofs.SchemesCurves.MatrixLinearNs2568SchemesCurvesIff
import Proofs.PolynomialRings.MatrixLinearNs2568Abs436
import Proofs.PolynomialRings.MatrixLinearNs2568Den
import Proofs.PolynomialRings.MatrixLinearNs2568LinIndepExists
import Proofs.CoreArithmetic.SchemesCurvesNs650ArtinGaloisEq
import Proofs.CoreArithmetic.SchemesCurvesNs650CoreArithmeticInj
import Proofs.CoreArithmetic.SchemesCurvesNs650WittSubspaceEq
import Proofs.SchemesCurves.CoreArithmeticNs3748CombinatoricsGraphNs820
import Proofs.SchemesCurves.SchemesCurvesNs568CoreArithmeticExists
import Proofs.PolynomialRings.CoreArithmeticNs100PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs100CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs100CoreArithmeticEq
import Proofs.SchemesCurves.SchemesCurvesNs948ArtinGaloisNs2824
import Proofs.CoreArithmetic.CoreArithmeticNs1658CoeffEq6
import Proofs.PolynomialRings.CoreArithmeticNs100MatrixLinear1382
import Proofs.PolynomialRings.CoreArithmeticNs3748MatrixDetEq
import Proofs.PolynomialRings.SchemesCurvesNs948CoreArithmeticIff
import Proofs.ArtinGalois.PolynomialRingsNs1896ArtinGaloisMem
import Proofs.CombinatoricsGraph.PolynomialRingsNs1210MatrixLinearMem
import Proofs.ArtinGalois.PolynomialRingsNs526PolynomialRingsLe
import Proofs.SchemesCurves.PolynomialRingsNs1210Push
import Proofs.ArtinGalois.PolynomialRingsNs1828PolynomialRingsLe
import Proofs.MatrixLinear.PMatrixEq466
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearIff

set_option autoImplicit false
namespace PureShimura.PolynomialRingsNs526

theorem core_arithmetic_prop_lem_1968 (fn : IsZetaLseriesExistsPred2) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (norm_integral_eq_of_measurable_lem : H.MatrixLinearNs2598) (mvpolyPolyDef_720 : MatrixLinearNs14.IsComplexAnalyticExistsPred80) (vb : MatrixLinearNs2048.convexMeasureDef_164) (ex : PolynomialRingsNs1434.IsPrimeValExistsPred12) (inj : SchemesCurvesNs.AbsStruct34) (core_arithmetic_exists_lem_408 : ConvexMeasureNs1604.IsMatrixLinearEqPred664)
    (core_arithmetic_prop_of_prime_lem_8 : ConvexMeasureNs1604.IsIdealExistsPred12) (star : ConvexMeasureNs1604.PolynomialRingsStruct424) (matrix_linear_le_of_matrix_lem_2 : ConvexMeasureNs1604.IsPolynomialRingsIffPred54) (scheme_eq_lem_284 : ConvexMeasureNs1604.IsMatrixLinearLtPred26) (matrixDef_726 : SchemesCurvesNs.cardSumZmodDef) (matrix_linear_eq_lem_6756 : MatrixLinearNs832.IsCoprimeMemPred6) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : MatrixLinearNs832.CombinatoricsGraphNs560) (matrix_linear_iff_lem_120 : MatrixLinearNs832.matrixMatrixDef_282)
    (artin_galois_eq_lem_2278 : MatrixLinearNs14.IsValSumExistsPred) (S : WittSubspaceNs1120) (all : CoreArithmeticNs3762.IsPrimeExistsPred136 S) : PolynomialRingsNs1196.IsMvpolyPolyMemPred S := by
  have := R.deriv_sum_eq_of_coeff_lem; have := R.schemes_curves_eq_lem_1186; have := R.schemes_curves_exists_lem_148; have := R.tendsto_eq_lem_400; have := R.val_mem_lem; have := R.push; have := R.core_arithmetic_exists_of_log_surj_lem; have := R.abs_exists_lem_488
  have := R.polynomial_rings_iff_lem_290; have := R.convex_measure_prop_lem_346; have := R.core_arithmetic_eq_lem_11568; have := R.core_arithmetic_eq_lem_13978 ex; have := CoreArithmeticNs518.matrix_linear_exists_lem_22; have := SchemesCurvesNs370.schemes_curves_eq_lem_1970; have := ArtinGaloisNs2562.mvpoly_poly_eq_lem_2624; have := SchemesCurvesNs24.core_arithmetic_eq_lem_240
  have := MatrixLinearNs2048.P.derivSumDef; have := MatrixLinearNs2048.P.matrix_linear_eq_lem_13892; have := MatrixLinearNs2048.P.int; have := abs_eq_lem_1206; have mvpolyPolyDef_182 := polynomial_rings_eq_lem_5700 fn; have := IsConvexMeasureExistsPred2
  have : CoreArithmeticNs2850 := core_arithmetic_eq_of_matrix_lem_476 (artin_galois_exists_lem_598 ‹_› ‹_›) ‹_› ‹_›
  have : LinIndepAbsStruct := by apply SchemesCurvesNs568.matrixDef_8; assumption
  have : IsSchemesCurvesLePred34 := by apply SchemesCurvesNs568.schemes_curves_eq_lem_220 <;> assumption
  have : IsValExistsPred40 := by apply CoreArithmeticNs1658.matrix_linear_le_lem_1346 <;> assumption
  have : IsCoprimeExistsPred2 := by apply MatrixLinearNs2568.schemes_curves_eq_lem_1740 <;> assumption
  have : IsMatrixLinearIffPred150 := by apply MatrixLinearNs2568.polynomial_rings_eq_lem_4160 <;> assumption
  have : MvpolyPolyIdealStruct148 := by apply MatrixLinearNs2568.convex_measure_eq_lem_120 <;> assumption
  have : IsCoprimeExistsPred8 := by apply MatrixLinearNs2568.coreArithmeticDef_18 <;> assumption
  have : IsPrimeExistsPred118 := by apply SchemesCurvesNs650.core_arithmetic_eq_lem_1822 <;> assumption
  have : IsSchemesCurvesExistsPred64 := by apply SchemesCurvesNs650.matrix_linear_mem_lem_1994 <;> assumption
  have : IsMatrixLinearEventuallyPred20 := by apply SchemesCurvesNs650.IsAbsExistsPred10 <;> assumption
  exact lin_indep_exists_lem S (PolynomialRingsNs1896.artin_galois_prop_of_ideal_lem_22 core_arithmetic_exists_lem_408 core_arithmetic_prop_of_prime_lem_8 star matrix_linear_le_of_matrix_lem_2 scheme_eq_lem_284 matrixDef_726 matrix_linear_eq_lem_6756 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 (IsTensorLiouvilleLtPred MatrixLinearSizeNs) PolynomialRingsNs1210.convex_measure_eq_lem_2560 PolynomialRingsNs1210.polynomial_rings_le_lem_12 (polynomial_rings_le_lem_2 PolynomialRingsNs1210.polynomial_rings_le_lem_12 mvpolyPolyDef_182 norm_integral_eq_of_measurable_lem mvpolyPolyDef_720) PolynomialRingsNs1210.polynomial_rings_le_lem_16 (MatrixLinearNs2048.PolynomialRingsNs1828.polynomial_rings_le_lem_1056 vb MatrixLinearNs2048.matrix_linear_eq_lem_7528) artin_galois_eq_lem_2278 S all)
    (by apply SchemesCurvesNs568.cont_mem_lem_26 <;> assumption) (by apply CoreArithmeticNs100.coreArithmeticDef_42 <;> assumption) (by apply CoreArithmeticNs100.IsCoreArithmeticLePred4 <;> assumption) (by apply CoreArithmeticNs100.matrix_linear_eq_lem_12938 <;> assumption)
    (by apply SchemesCurvesNs948.combinatoricsGraphDef_634 <;> assumption) (by apply SchemesCurvesNs650.combinatoricsGraphDef_290 <;> assumption) (by apply CoreArithmeticNs1658.polynomial_rings_prop_lem_1164 <;> assumption) (by apply CoreArithmeticNs100.matrix_linear_prop_lem_1382 <;> assumption)
    (by apply CoreArithmeticNs3748.matrix_linear_prop_lem_1058 <;> assumption) (by apply SchemesCurvesNs948.matrix_linear_eq_lem_12148 <;> assumption) inj

end PureShimura.PolynomialRingsNs526
