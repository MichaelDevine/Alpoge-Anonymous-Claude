import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3

open Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

structure WittSubspaceNs1034 : Prop where
  val_fld_3118 : IsMatrixExistsPred148
  val_fld_5170 : IsLogNormIntegralMemPred
  val_fld_860 : ConvexMeasureNs814
  val_fld_6448 : IsCoreArithmeticEqPred494
  integralDef_14 : IsCoreArithmeticEqPred980
  val_fld_4580 : TensorLiouvilleNs64
  val_fld_4772 : CoreArithmeticNs1344
  val_fld_2804 : IsCoreArithmeticEqPred114
  val_fld_6638 : ArtinGaloisNs1178
  val_fld_3086 : ConvexMeasureNs2176
  val_fld_4102 : IsExpNormSumLePred
  val_fld_2626 : IsCoreArithmeticEqPred1546
  val_fld_94 : IsCoreArithmeticEqPred2052
  val_fld_1768 : IsCoreArithmeticEqPred1110
  val_fld_5674 : CoreArithmeticNs1518
  val_fld_1618 : IsCoreArithmeticEqPred884
  val_fld_5816 : IsCoreArithmeticEqPred2342
  val_fld_1956 : IsCoreArithmeticEqPred1814
  val_fld_4794 : ConvexMeasureNs312
  val_fld_4932 : IsDisjointEventuallyPred
  val_fld_2304 : IsCoreArithmeticEqPred2086
  val_fld_4400 : IsConvexMeasureEqPred188
  IsMvpolyPolyAbsEventuallyPred : LinearRecurrenceNs140
  combinatorics_graph_exists_lem_10 : CoreArithmeticNs2414
  val_fld_5554 : IsCoreArithmeticEqPred1734
  val_fld_2710 : PolynomialRingsNs1950
  val_fld_3484 : IsCoreArithmeticEqPred796
  pointwise : IsCoreArithmeticEqPred640
  val_fld_5198 : IsCoreArithmeticEqPred566
  val_fld_1432 : IsMvpolyPolyCompactIffPred
  core_arithmetic_eq_lem_17382 : MatrixLinearNs842
  val_fld_4122 : IsCoreArithmeticEqPred2368
  val_fld_58 : IsDiffOnDiffIntegrableExistsPred
  val_fld_3812 : IsCoreArithmeticEqPred2762
  val_fld_4970 : MatrixLinearStruct330
  idempotent : IsMatrixExistsPred
  val_fld_840 : IsCoreArithmeticEqPred194
  val_fld_5892 : IsCoreArithmeticEqPred2252
  regular : IsMatrixLinearEqPred570
  val_fld_2126 : IsAnalyticExistsPred2
  val_fld_3686 : ComplexAnalyticNs162
  val_fld_6096 : IsCoreArithmeticEqPred1560
  val_fld_5386 : PolynomialRingsNs186
  matrixLinearDef_288 : MatrixLinearNs882
  val_fld_3784 : IsCoreArithmeticEqPred926
  val_fld_4406 : IsCoreArithmeticEqPred558
  artin_galois_eq_lem_7100 : IsCoreArithmeticEqPred2066
  families : ConvexMeasureNs2078
  val_fld_992 : ConvexMeasureNs1092
  val_fld_5044 : IsAnalyticIntegrableDerivEventuallyPred
  val_fld_6420 : ConvexMeasureNs740
  val_fld_432 : IsCoreArithmeticEqPred1988
  discrNatDegAbsDef : IsCoreArithmeticEqPred1468
  val_fld_5756 : IsCoreArithmeticEqPred964
  val_fld_3858 : IsCoreArithmeticEqPred2530
  val_fld_3130 : IsCoreArithmeticEqPred2900
  extend : CoreArithmeticNs144
  val_fld_6334 : IsCoreArithmeticEqPred362
  val_fld_1570 : IsCoreArithmeticEqPred564
  coreArithmeticDef_868 : IsCoreArithmeticEqPred2864
  val_fld_1106 : ConvexMeasureNs968
  val_fld_804 : IsCoreArithmeticEqPred2390
  val_fld_828 : IsPolynomialRingsEqPred266
  val_fld_2572 : SchemeStruct42
  val_fld_1758 : IdealStruct44
  val_fld_3088 : IsCoreArithmeticEqPred232
  val_fld_4630 : IsCoreArithmeticEqPred2228
  val_fld_4846 : SchemesCurvesStruct32
  birational : Birational
  polynomial_rings_eq_lem_3246 : PolynomialRingsShiftNs
  val_fld_6518 : IsCoreArithmeticEqPred2032
  val_fld_312 : SchemesCurvesStruct42
  val_fld_6276 : MvpolyPolyIrredStruct2
  val_fld_5348 : IsCoreArithmeticEqPred40
  val_fld_6496 : IsTensorLiouvilleExistsPred
  val_fld_4980 : MvpolyPolyDerivStruct42
  val_fld_390 : IsCoreArithmeticEqPred1232
  val_fld_4508 : NormStruct2
  val_fld_3974 : IsCoreArithmeticEqPred1406
  val_fld_1508 : IsCoreArithmeticEqPred2296
  val_fld_1166 : IsCoreArithmeticEqPred1836
  core_arithmetic_eq_lem_18102 : AbelianHeightsNs386
  val_fld_4724 : IsCoreArithmeticEqPred108
  core_arithmetic_eq_lem_1232 : IsCoreArithmeticEqPred1122
  core_arithmetic_eq_lem_15680 : IsCoreArithmeticEqPred270

theorem core_arithmetic_prop_lem_1368 (s : WittSubspaceNs1034) (h_step_hyp_38488 : SchemesCurvesStruct152) :
    AbsStruct28 ∧ MvpolyPolyAbsStruct4 := by
  have val_fld_3118 : IsMatrixExistsPred148 := s.val_fld_3118
  have val_fld_5170 : IsLogNormIntegralMemPred := s.val_fld_5170
  have val_fld_860 : ConvexMeasureNs814 := s.val_fld_860
  have val_fld_6448 : IsConvexMeasureIffPred16 := s.val_fld_6448 val_fld_3118
  have integralDef_14 : ConvexMeasureNs608 := s.integralDef_14 val_fld_6448
  have val_fld_4580 : TensorLiouvilleNs64 := s.val_fld_4580
  have val_fld_4772 : IsConvexMeasureSubsetPred := s.val_fld_4772 val_fld_3118 val_fld_4580
  have val_fld_2804 : IsConvexMeasureLePred142 := s.val_fld_2804 val_fld_3118
  have val_fld_6638 : IsAbsExistsPred316 := s.val_fld_6638 val_fld_3118 val_fld_5170 integralDef_14
  have val_fld_3086 : IsConvexMeasureExistsPred154 := s.val_fld_3086 val_fld_3118 val_fld_5170 integralDef_14
  have val_fld_4102 : IsExpNormSumLePred := s.val_fld_4102
  have val_fld_2626 : IsNormSumIntegralEqZeroPred := s.val_fld_2626 val_fld_3118 val_fld_4102
  have val_fld_94 : IsDiffOnDiffIntegrableExistsPred2 := s.val_fld_94 val_fld_860 integralDef_14
  have val_fld_1768 : IsDerivExpNormEventuallyPred := s.val_fld_1768 val_fld_3118 val_fld_2626 val_fld_94
  have val_fld_5674 : IsDiffOnDiffCompactExistsPred4 := s.val_fld_5674 val_fld_3118 val_fld_1768
  have val_fld_1618 : IsDiffOnDiffNormExistsPred4 := s.val_fld_1618 val_fld_3118 val_fld_860 integralDef_14 val_fld_5674
  have val_fld_5816 : IsNormAbsExistsPred18 := s.val_fld_5816 val_fld_3118 val_fld_5170
  have val_fld_1956 : CoreArithmeticStruct482 := s.val_fld_1956 val_fld_3118
  have val_fld_4794 : IsDiffOnDiffExpExistsPred := s.val_fld_4794 val_fld_3118 val_fld_860 val_fld_6448 val_fld_1956 val_fld_1618 val_fld_5816
  have val_fld_4932 : IsDisjointEventuallyPred := s.val_fld_4932
  have val_fld_2304 : IsAbsLePred76 := s.val_fld_2304 val_fld_3118 val_fld_860 val_fld_6448 integralDef_14 val_fld_4772 val_fld_2804
    val_fld_6638 val_fld_3086 val_fld_4794 val_fld_4932
  have val_fld_4400 : IsConvexMeasureEqPred188 := s.val_fld_4400
  have IsMvpolyPolyAbsEventuallyPred : LinearRecurrenceNs140 := s.IsMvpolyPolyAbsEventuallyPred
  have combinatorics_graph_exists_lem_10 : IsDiffOnDiffNormExistsPred2 := s.combinatorics_graph_exists_lem_10 val_fld_3118
  have val_fld_5554 : IsLogNormExistsPred6 := s.val_fld_5554 val_fld_3118 val_fld_860 val_fld_6448 val_fld_1618 IsMvpolyPolyAbsEventuallyPred
    combinatorics_graph_exists_lem_10
  have val_fld_2710 : IsMvpolyPolyNatDegExistsPred2 := s.val_fld_2710 val_fld_860 IsMvpolyPolyAbsEventuallyPred
  have val_fld_3484 : IsLogSumEventuallyPred := s.val_fld_3484 val_fld_2804 val_fld_2304 val_fld_4400 IsMvpolyPolyAbsEventuallyPred
    val_fld_5554
  have pointwise : IsDerivTotDegNormExistsPred := s.pointwise val_fld_860 IsMvpolyPolyAbsEventuallyPred
  have val_fld_5198 : IsMvpolyPolyLinIndepEventuallyPred2 := s.val_fld_5198 val_fld_3484 pointwise val_fld_2710
  have val_fld_1432 : IsMvpolyPolyCompactIffPred := s.val_fld_1432
  have core_arithmetic_eq_lem_17382 : ArtinGaloisNs2006 := s.core_arithmetic_eq_lem_17382 val_fld_3118 val_fld_1956 val_fld_1432
  have val_fld_4122 : IsContMatrixAbsExistsPred2 := s.val_fld_4122 val_fld_3118 val_fld_5170 val_fld_1956 val_fld_1432
  have val_fld_58 : IsDiffOnDiffIntegrableExistsPred := s.val_fld_58
  have val_fld_3812 : IsDerivLogAbsExistsPred := s.val_fld_3812 val_fld_1956 val_fld_4122
  have val_fld_4970 : MatrixLinearStruct330 := s.val_fld_4970
  have idempotent : IsMatrixExistsPred := s.idempotent
  have val_fld_840 : IsMatrixLinearExistsPred258 := s.val_fld_840 val_fld_1432 val_fld_4970 idempotent
  have val_fld_5892 : IsMatrixLinearExistsPred570 := s.val_fld_5892 val_fld_860 val_fld_1956 val_fld_1432 val_fld_4122 val_fld_58 val_fld_3812
    val_fld_840
  have regular : Regular2 := s.regular val_fld_1956 val_fld_58 val_fld_3812
  have val_fld_2126 : IsAnalyticExistsPred2 := s.val_fld_2126
  have val_fld_3686 : ComplexAnalyticNs162 := s.val_fld_3686
  have val_fld_6096 : IsAnalyticExistsPred4 := s.val_fld_6096 val_fld_5170 val_fld_1432 val_fld_2126
  have val_fld_5386 : IsCompactEventuallyPred2 := s.val_fld_5386 val_fld_1956 val_fld_1432 val_fld_4122
  have matrixLinearDef_288 : ArtinGaloisNs2698 := s.matrixLinearDef_288 val_fld_1956 val_fld_1432 val_fld_4122
  have val_fld_3784 : IsCompactMatrixDerivExistsPred := s.val_fld_3784 val_fld_3118 val_fld_1956
  have val_fld_4406 : IsExpSumIntegralExistsPred2 := s.val_fld_4406 val_fld_3118 val_fld_5170 val_fld_1956 val_fld_1432 val_fld_4122 val_fld_3686 matrixLinearDef_288
    val_fld_3784
  have artin_galois_eq_lem_7100 : ComplexAnalyticNs64 := s.artin_galois_eq_lem_7100 val_fld_1432
  have families : IsMatrixLinearExistsPred78 := s.families val_fld_1432 artin_galois_eq_lem_7100
  have val_fld_992 : IsIntegrableEventuallyPred := s.val_fld_992 val_fld_5170 val_fld_1956 val_fld_1432 val_fld_4122
    artin_galois_eq_lem_7100
  have val_fld_5044 : IsAnalyticIntegrableDerivEventuallyPred := s.val_fld_5044
  have val_fld_6420 : IsAnalyticDerivNormExistsPred := s.val_fld_6420 val_fld_3118 val_fld_5170 val_fld_1956 val_fld_2126
  have val_fld_432 : IsMatrixLinearExistsPred30 := s.val_fld_432 val_fld_3118 val_fld_5170 val_fld_1956 val_fld_1432 val_fld_4122
    val_fld_6096 val_fld_4406 families val_fld_992 val_fld_5044 val_fld_6420
  have discrNatDegAbsDef : IsMatrixLinearLePred108 := s.discrNatDegAbsDef val_fld_1956 val_fld_3812 val_fld_840 val_fld_5892 regular val_fld_432
  have val_fld_5756 : IsDerivAbsExistsPred2 := s.val_fld_5756 val_fld_3118 val_fld_1956 val_fld_1432
  have val_fld_3858 : IsComplexAnalyticExistsPred10 := s.val_fld_3858 val_fld_3118 val_fld_1956 val_fld_1432 val_fld_4122 val_fld_5386 val_fld_5756
  have val_fld_3130 : IsComplexAnalyticEventuallyPred := s.val_fld_3130 val_fld_3118 val_fld_1956 val_fld_1432 val_fld_4122 val_fld_5386 val_fld_3858
  have extend : CoreArithmeticNs144 := s.extend
  have val_fld_6334 : IsAnalyticLogNormEventuallyPred := s.val_fld_6334 val_fld_3118 val_fld_1956 val_fld_1432 val_fld_4122 val_fld_5386 val_fld_3130
    extend
  have val_fld_1570 : Brody := s.val_fld_1570 val_fld_3118 val_fld_860 val_fld_1956 val_fld_2126
  have coreArithmeticDef_868 : ConvexMeasureNs698 := s.coreArithmeticDef_868 val_fld_1956 val_fld_1570
  have val_fld_1106 : IsMvpolyPolyNormExistsPred6 := s.val_fld_1106 val_fld_3118 val_fld_5170 val_fld_1956 val_fld_1432
  have val_fld_804 : IsMvpolyPolyLogEventuallyPred2 := s.val_fld_804 val_fld_860 val_fld_1956 IsMvpolyPolyAbsEventuallyPred core_arithmetic_eq_lem_17382 val_fld_5386
    discrNatDegAbsDef val_fld_6334
  have val_fld_828 : IsMvpolyPolyLtPred36 := s.val_fld_828 val_fld_1956 val_fld_1432
  have val_fld_2572 : SchemeStruct42 := s.val_fld_2572
  have val_fld_1758 : IdealStruct44 := s.val_fld_1758
  have val_fld_3088 : IdealSchemeStruct10 := s.val_fld_3088 val_fld_1758
  have val_fld_4630 : SchemesCurvesNs618 := s.val_fld_4630 val_fld_2572 val_fld_3088
  have val_fld_4846 : SchemesCurvesStruct32 := s.val_fld_4846
  have birational : Birational := s.birational
  have polynomial_rings_eq_lem_3246 : PolynomialRingsShiftNs := s.polynomial_rings_eq_lem_3246
  have val_fld_6518 : SchemesCurvesStruct198 := s.val_fld_6518 polynomial_rings_eq_lem_3246
  have val_fld_312 : SchemesCurvesStruct42 := s.val_fld_312
  have val_fld_6276 : MvpolyPolyIrredStruct2 := s.val_fld_6276
  have val_fld_5348 : MvpolyPolyLinIndepStruct2 := s.val_fld_5348 val_fld_6276
  have val_fld_6496 : IsTensorLiouvilleExistsPred := s.val_fld_6496
  have val_fld_4980 : MvpolyPolyDerivStruct42 := s.val_fld_4980
  have val_fld_390 : MvpolyPolyNormStruct := s.val_fld_390 IsMvpolyPolyAbsEventuallyPred
  have val_fld_4508 : NormStruct2 := s.val_fld_4508
  have val_fld_3974 : IsMvpolyPolyLinIndepLePred := s.val_fld_3974 val_fld_4508
  have val_fld_1508 : MvpolyPolyStruct334 := s.val_fld_1508 val_fld_1956 IsMvpolyPolyAbsEventuallyPred val_fld_6496 val_fld_4980
    val_fld_390
  have val_fld_1166 : MvpolyPolyStruct18 := s.val_fld_1166 val_fld_390 val_fld_1106
  have core_arithmetic_eq_lem_18102 : PolynomialRingsNs70 := s.core_arithmetic_eq_lem_18102 val_fld_3974
  have val_fld_4724 : MvpolyPolyStruct270 := s.val_fld_4724 val_fld_6518 val_fld_312
    val_fld_5348 val_fld_1508 val_fld_1166 core_arithmetic_eq_lem_18102 val_fld_804 val_fld_5198
  have core_arithmetic_eq_lem_1232 : AbsStruct28 := s.core_arithmetic_eq_lem_1232 h_step_hyp_38488 val_fld_4630
    val_fld_4846 birational coreArithmeticDef_868 val_fld_4724
  have core_arithmetic_eq_lem_15680 : MvpolyPolyAbsStruct4 := s.core_arithmetic_eq_lem_15680 h_step_hyp_38488 val_fld_4630 val_fld_4846
    birational val_fld_828 val_fld_4724
  exact ⟨core_arithmetic_eq_lem_1232, core_arithmetic_eq_lem_15680⟩

end Arithmetic2.Hyperbolic
