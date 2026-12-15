import Proofs.ArtinGalois.HyperbolicArtinGaloisEq
import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3
import Proofs.SchemesCurves.Log2PolynomialRingsAbs
import Proofs.PolynomialRings.Log2MvpolyPoly1194
import Proofs.MatrixLinear.Log2MvpolyPoly1406Part2
import Proofs.MatrixLinear.Log2ConeMvpolyPolyCard
import Proofs.ConvexMeasure.Log2AbsLe2120
import Proofs.ConvexMeasure.Log2NormLe182
import Proofs.MatrixLinear.Log2MvpolyPolySubmodulePart2
import Proofs.MatrixLinear.Log2MatrixDetEq
import Proofs.ConvexMeasure.Log2ConvexMeasureNePart2
import Proofs.ConvexMeasure.Log2NormLe1186
import Proofs.ConvexMeasure.Log2MvpolyPolyEq
import Proofs.MatrixLinear.Log2SqrtNormPart2
import Proofs.ConvexMeasure.Log2ConvexMeasureLe
import Proofs.CoreArithmetic.Log2CoreArithmeticEq
import Proofs.ConvexMeasure.Log2NormSumLe
import Proofs.ConvexMeasure.Log2NormSumLePart3
import Proofs.ComplexAnalytic.Log2ComplexAnalyticEqPart2
import Proofs.ConvexMeasure.Log2ConvexMeasureNe
import Proofs.MatrixLinear.Log2MatrixLinear574Part2
import Proofs.MatrixLinear.Log2LogExp4
import Proofs.TensorLiouville.Log2ComplexAnalyticEq
import Proofs.ComplexAnalytic.Log2ComplexAnalyticEqPart3
import Proofs.PolynomialRings.Log2MvpolyPolyEq
import Proofs.MatrixLinear.Log2PolynomialRingsLe
import Proofs.ComplexAnalytic.Log2AbsExistsMvpoly
import Proofs.SchemesCurves.Log2SchemesCurvesScheme
import Proofs.SchemesCurves.Log2SchemesCurvesIff
import Proofs.MatrixLinear.Log2MatrixLinearMem
import Proofs.PolynomialRings.MatrixLinearNs1040SumMem1042
import Proofs.MatrixLinear.Log2LinIndep96
import Proofs.PolynomialRings.Log2PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1382PolynomialRingsEqPart2
import Proofs.MatrixLinear.ArtinGaloisNs74MatrixLinearMvpoly
import Proofs.PolynomialRings.Log2AbsExistsPred100
import Proofs.ArtinGalois.Log2PolynomialRingsEq
import Proofs.ArtinGalois.Log2ArtinGaloisInj

namespace Arithmetic2.Hyperbolic.Log2

theorem core_arithmetic_eq_lem_2986 : LangVojtaGenerated := polynomial_rings_eq_lem_2174 WittSubspaceNs904.core_arithmetic_eq_lem_8054

theorem core_arithmetic_eq_lem_13418 : WittSubspaceNs958 := by
  have val_fld_3118 : Hyperbolic.IsMatrixExistsPred148 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_3118
  have val_fld_5170 : Hyperbolic.IsLogNormIntegralMemPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_5170
  have val_fld_860 : Hyperbolic.ConvexMeasureNs814 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_860
  have val_fld_6448 : Hyperbolic.IsConvexMeasureIffPred16 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_6448 val_fld_3118
  have integralDef_14 : Hyperbolic.ConvexMeasureNs608 := Hyperbolic.core_arithmetic_prop_lem_2590.integralDef_14 val_fld_6448
  have val_fld_4580 : Hyperbolic.TensorLiouvilleNs64 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4580
  have val_fld_4772 : Hyperbolic.IsConvexMeasureSubsetPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4772 val_fld_3118 val_fld_4580
  have val_fld_2804 : Hyperbolic.IsConvexMeasureLePred142 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_2804 val_fld_3118
  have val_fld_6638 : Hyperbolic.IsAbsExistsPred316 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_6638 val_fld_3118 val_fld_5170 integralDef_14
  have val_fld_3086 : Hyperbolic.IsConvexMeasureExistsPred154 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_3086 val_fld_3118 val_fld_5170 integralDef_14
  have val_fld_4102 : Hyperbolic.IsExpNormSumLePred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4102
  have val_fld_2626 : Hyperbolic.IsNormSumIntegralEqZeroPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_2626 val_fld_3118 val_fld_4102
  have val_fld_94 : Hyperbolic.IsDiffOnDiffIntegrableExistsPred2 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_94 val_fld_860 integralDef_14
  have val_fld_1768 : Hyperbolic.IsDerivExpNormEventuallyPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_1768 val_fld_3118 val_fld_2626 val_fld_94
  have val_fld_5674 : Hyperbolic.IsDiffOnDiffCompactExistsPred4 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_5674 val_fld_3118 val_fld_1768
  have val_fld_1618 : Hyperbolic.IsDiffOnDiffNormExistsPred4 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_1618 val_fld_3118 val_fld_860 integralDef_14
    val_fld_5674
  have val_fld_5816 : Hyperbolic.IsNormAbsExistsPred18 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_5816 val_fld_3118 val_fld_5170
  have val_fld_1956 : Hyperbolic.CoreArithmeticStruct482 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_1956 val_fld_3118
  have val_fld_4794 : Hyperbolic.IsDiffOnDiffExpExistsPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4794 val_fld_3118 val_fld_860 val_fld_6448 val_fld_1956
    val_fld_1618 val_fld_5816
  have val_fld_4932 : Hyperbolic.IsDisjointEventuallyPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4932
  have val_fld_2304 : Hyperbolic.IsAbsLePred76 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_2304 val_fld_3118 val_fld_860 val_fld_6448
    integralDef_14 val_fld_4772 val_fld_2804 val_fld_6638 val_fld_3086 val_fld_4794 val_fld_4932
  have val_fld_4400 : Hyperbolic.IsConvexMeasureEqPred188 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4400
  have IsMvpolyPolyAbsEventuallyPred : Hyperbolic.LinearRecurrenceNs140 := Hyperbolic.core_arithmetic_prop_lem_2590.IsMvpolyPolyAbsEventuallyPred
  have combinatorics_graph_exists_lem_10 : Hyperbolic.IsDiffOnDiffNormExistsPred2 := Hyperbolic.core_arithmetic_prop_lem_2590.combinatorics_graph_exists_lem_10 val_fld_3118
  have val_fld_5554 : Hyperbolic.IsLogNormExistsPred6 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_5554 val_fld_3118 val_fld_860
    val_fld_6448 val_fld_1618 IsMvpolyPolyAbsEventuallyPred combinatorics_graph_exists_lem_10
  have val_fld_2710 : Hyperbolic.IsMvpolyPolyNatDegExistsPred2 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_2710 val_fld_860
    IsMvpolyPolyAbsEventuallyPred
  have val_fld_3484 : Hyperbolic.IsLogSumEventuallyPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_3484 val_fld_2804 val_fld_2304
    val_fld_4400 IsMvpolyPolyAbsEventuallyPred val_fld_5554
  have pointwise : Hyperbolic.IsDerivTotDegNormExistsPred := Hyperbolic.core_arithmetic_prop_lem_2590.pointwise val_fld_860 IsMvpolyPolyAbsEventuallyPred
  have val_fld_5198 : Hyperbolic.IsMvpolyPolyLinIndepEventuallyPred2 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_5198 val_fld_3484 pointwise
    val_fld_2710
  have val_fld_1432 : Hyperbolic.IsMvpolyPolyCompactIffPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_1432
  have val_fld_58 : Hyperbolic.IsDiffOnDiffIntegrableExistsPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_58
  have val_fld_4970 : Hyperbolic.MatrixLinearStruct330 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4970
  have idempotent : Hyperbolic.IsMatrixExistsPred := Hyperbolic.core_arithmetic_prop_lem_2590.idempotent
  have val_fld_840 : Hyperbolic.IsMatrixLinearExistsPred258 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_840 val_fld_1432 val_fld_4970 idempotent
  have val_fld_2126 : Hyperbolic.IsAnalyticExistsPred2 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_2126
  have val_fld_3686 : Hyperbolic.ComplexAnalyticNs162 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_3686
  have val_fld_6096 : Hyperbolic.IsAnalyticExistsPred4 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_6096 val_fld_5170 val_fld_1432 val_fld_2126
  have val_fld_3784 : Hyperbolic.IsCompactMatrixDerivExistsPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_3784 val_fld_3118 val_fld_1956
  have val_fld_5044 : Hyperbolic.IsAnalyticIntegrableDerivEventuallyPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_5044
  have val_fld_6420 : Hyperbolic.IsAnalyticDerivNormExistsPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_6420 val_fld_3118 val_fld_5170 val_fld_1956
    val_fld_2126
  have val_fld_5756 : Hyperbolic.IsDerivAbsExistsPred2 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_5756 val_fld_3118 val_fld_1956 val_fld_1432
  have extend : Hyperbolic.CoreArithmeticNs144 := Hyperbolic.core_arithmetic_prop_lem_2590.extend
  have val_fld_2572 : Hyperbolic.SchemeStruct42 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_2572
  have val_fld_1758 : Hyperbolic.IdealStruct44 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_1758
  have val_fld_4846 : Hyperbolic.SchemesCurvesStruct32 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4846
  have polynomial_rings_eq_lem_3246 : Hyperbolic.PolynomialRingsShiftNs := Hyperbolic.core_arithmetic_prop_lem_2590.polynomial_rings_eq_lem_3246
  have val_fld_6276 : Hyperbolic.MvpolyPolyIrredStruct2 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_6276
  have val_fld_5348 : Hyperbolic.MvpolyPolyLinIndepStruct2 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_5348 val_fld_6276
  have val_fld_6496 : Hyperbolic.IsTensorLiouvilleExistsPred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_6496
  have val_fld_4980 : Hyperbolic.MvpolyPolyDerivStruct42 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4980
  have val_fld_390 : Hyperbolic.MvpolyPolyNormStruct := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_390 IsMvpolyPolyAbsEventuallyPred
  have val_fld_4508 : Hyperbolic.NormStruct2 := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_4508
  have val_fld_3974 : Hyperbolic.IsMvpolyPolyLinIndepLePred := Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_3974 val_fld_4508
  exact ⟨val_fld_1956, val_fld_1432, val_fld_3118, val_fld_5170, val_fld_4970, idempotent, val_fld_860, val_fld_58, val_fld_3686,
    val_fld_3784, val_fld_6096, val_fld_5044, val_fld_6420, val_fld_840, val_fld_5756, extend, IsMvpolyPolyAbsEventuallyPred, val_fld_1758,
    polynomial_rings_prop_of_abs_lem_12, schemes_curves_eq_lem_520, val_fld_2572, val_fld_4846, polynomial_rings_eq_lem_3246, val_fld_6496, val_fld_4980,
    val_fld_390, val_fld_3974, val_fld_5348, val_fld_5198, core_arithmetic_eq_lem_2986, polynomial_rings_eq_lem_932⟩

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  val_fld_3726 := matrix_linear_eq_lem_5022
  core_arithmetic_eq_lem_17382 := matrix_linear_eq_lem_5370
  val_fld_4122 := convex_measure_eq_lem_6444
  val_fld_3812 := convex_measure_eq_lem_3308
  val_fld_602 := submodule_eq_lem_14
  sum_le_lem_252 := diff_on_diff_eq_lem_30
  val_fld_5892 := polynomial_rings_eq_lem_6256
  regular := convex_measure_eq_lem_1088
  rescale := convex_measure_exists_lem_354
  matrixLinearDef_288 := convex_measure_eq_lem_4044
  val_fld_2342 := convex_measure_eq_lem_4802
  flow := core_arithmetic_eq_lem_20218
  families := convex_measure_eq_lem_5564
  val_fld_992 := convex_measure_eq_lem_7306
  val_fld_432 := complex_analytic_eq_lem_906
  discrNatDegAbsDef := convex_measure_eq_lem_1538
  val_fld_5386 := matrix_linear_eq_lem_12880
  val_fld_3858 := matrix_linear_eq_lem_7428
  val_fld_3130 := tensor_liouville_mem_lem_16
  val_fld_6334 := deriv_ne_zero_lem_32
  coreArithmeticDef_868 := polynomial_rings_eq_lem_756
  val_fld_1106 := matrix_linear_eq_lem_12454
  val_fld_804 := complex_analytic_eq_lem_550
  val_fld_3744 := schemes_curves_eq_lem_128
  val_fld_3556 := schemes_curves_eq_lem_2974
  val_fld_5262 := matrix_linear_eq_lem_7318
  val_fld_280 := mvpoly_poly_sum_exists_lem_8
  val_fld_3244 := polynomial_rings_eq_lem_5608
  val_fld_2254 := matrix_linear_eq_lem_5804
  val_fld_1508 := polynomial_rings_eq_lem_4818
  val_fld_1166 := polynomial_rings_eq_lem_1052
  core_arithmetic_eq_lem_18102 := MatrixLinearNs1574
  val_fld_4938 := polynomial_rings_eq_lem_5196
  core_arithmetic_eq_lem_15680 := artin_galois_eq_lem_142
  core_arithmetic_eq_lem_20930 := abs_eq_lem_1424

theorem core_arithmetic_eq_lem_15680 : MvpolyPolyAbsStruct4 := (core_arithmetic_prop_lem_1368 core_arithmetic_eq_lem_13418 core_arithmetic_prop_lem_2590).1

theorem core_arithmetic_eq_lem_20930 : MvpolyPolyAbsStruct32 := (core_arithmetic_prop_lem_1368 core_arithmetic_eq_lem_13418 core_arithmetic_prop_lem_2590).2

end Arithmetic2.Hyperbolic.Log2
