module
public import Proofs.ConvexMeasure.CorollariesNormIntegral
public import Proofs.AbelianHeights.CorollariesMatrixDet74

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_prop_lem_62 (h_step_hyp_62488 : IsHasSumNormSumEqZeroPred) (hDiv : CombinatoricsGraphNs954)
    (h_step_hyp_18612 : IsConvexMeasureEqPred16) : CombinatoricsGraphNs1050 :=
  h_step_hyp_18612 h_step_hyp_62488 hDiv

theorem core_arithmetic_prop_lem_2808 (h_step_hyp_62488 : IsHasSumNormSumEqZeroPred) (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_16146 : IsConvexMeasureEqPred54) :
    CombinatoricsGraphNs310 :=
  h_step_hyp_16146 h_step_hyp_62488 h_step_hyp_50372

theorem core_arithmetic_prop_lem_2934 (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_53372 : NcardAbsStruct2) (h_step_hyp_50808 : IsConvexMeasureEqPred170)
    (h_step_hyp_45806 : IsPolynomialRingsEqPred388) : IsAbsSumLePred :=
  h_step_hyp_45806 h_step_hyp_53372 (h_step_hyp_50808 h_step_hyp_50372)

theorem core_arithmetic_prop_lem_786 (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_62488 : IsHasSumNormSumEqZeroPred) (hDiv : CombinatoricsGraphNs954)
    (h_step_hyp_18612 : IsConvexMeasureEqPred16) (h_step_hyp_16146 : IsConvexMeasureEqPred54) (h_step_hyp_53372 : NcardAbsStruct2) (h_step_hyp_50808 : IsConvexMeasureEqPred170)
    (h_step_hyp_45806 : IsPolynomialRingsEqPred388) (h_step_hyp_15352 : IsConvexMeasureEqPred212) : IsAbelianHeightsExistsPred214 :=
  h_step_hyp_15352 (core_arithmetic_prop_lem_62 h_step_hyp_62488 hDiv h_step_hyp_18612) (core_arithmetic_prop_lem_2808 h_step_hyp_62488 h_step_hyp_50372 h_step_hyp_16146)
    (core_arithmetic_prop_lem_2934 h_step_hyp_50372 h_step_hyp_53372 h_step_hyp_50808 h_step_hyp_45806) hDiv

theorem core_arithmetic_prop_lem_588 (h_step_hyp_39972 : ComplexAnalyticNs44) (h_step_hyp_50372 : IsMeasurableDvdPred)
    (h_step_hyp_62488 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : IsConvexMeasureEqPred54) (h_step_hyp_31194 : IsConvexMeasureEqPred248) (h_step_hyp_20934 : IsConvexMeasureEqPred222)
    (h_step_hyp_32798 : IsDiffOnDiffMeasurableEqZeroPred) (h_step_hyp_28218 : IsMeasurableSumIntegralLePred) (h_step_hyp_41608 : IsConvexMeasureEqPred36) :
    IsAbelianHeightsExistsPred232 :=
  h_step_hyp_41608 h_step_hyp_39972 (h_step_hyp_31194 h_step_hyp_39972) (h_step_hyp_20934 h_step_hyp_39972) h_step_hyp_32798 h_step_hyp_28218 (core_arithmetic_prop_lem_2808 h_step_hyp_62488 h_step_hyp_50372 h_step_hyp_16146)

theorem core_arithmetic_prop_lem_814 (h_step_hyp_39972 : ComplexAnalyticNs44) (h_step_hyp_50372 : IsMeasurableDvdPred)
    (h_step_hyp_62488 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : IsConvexMeasureEqPred54) (h_step_hyp_31194 : IsConvexMeasureEqPred248) (h_step_hyp_20934 : IsConvexMeasureEqPred222)
    (h_step_hyp_32798 : IsDiffOnDiffMeasurableEqZeroPred) (h_step_hyp_28218 : IsMeasurableSumIntegralLePred) (h_step_hyp_41608 : IsConvexMeasureEqPred36)
    (h_step_hyp_56570 : IsConvexMeasureEqPred96) : IsAbelianHeightsNeZeroPred82 :=
  h_step_hyp_56570 h_step_hyp_39972 h_step_hyp_32798 h_step_hyp_28218 (core_arithmetic_prop_lem_2808 h_step_hyp_62488 h_step_hyp_50372 h_step_hyp_16146)
    (core_arithmetic_prop_lem_588 h_step_hyp_39972 h_step_hyp_50372 h_step_hyp_62488 h_step_hyp_16146 h_step_hyp_31194 h_step_hyp_20934 h_step_hyp_32798 h_step_hyp_28218 h_step_hyp_41608)

theorem core_arithmetic_prop_lem_3358 (h_step_hyp_25126 : IsPrimeLePred22) (h_step_hyp_4524 : IsPrimeSumMemPred2)
    (h_step_hyp_23672 : IsConvexMeasureEqPred24) (h_eq_hyp_2986 : IsConvexMeasureEqPred218) (h_step_hyp_43640 : IsConvexMeasureEqPred80) :
    IsAbelianHeightsNeZeroPred66 :=
  h_step_hyp_43640 h_step_hyp_25126 (h_step_hyp_23672 h_step_hyp_4524) (h_eq_hyp_2986 h_step_hyp_4524 (h_step_hyp_23672 h_step_hyp_4524))

theorem core_arithmetic_prop_lem_1798 (h_step_hyp_39972 : ComplexAnalyticNs44) (h_step_hyp_3902 : IsMatrixPrimeExistsPred14) (h_step_hyp_25126 : IsPrimeLePred22)
    (h_step_hyp_59138 : IsConvexMeasureEqPred72) : IsAbelianHeightsExistsPred192 :=
  h_step_hyp_59138 h_step_hyp_39972 h_step_hyp_3902 h_step_hyp_25126

theorem core_arithmetic_prop_lem_2234 (h_step_hyp_57988 : ConvexMeasureNs286) (h_step_hyp_42624 : CombinatoricsGraphNs950)
    (h_step_hyp_16184 : CombinatoricsGraphNs982) (h_step_hyp_60060 : CoreArithmeticNs2992) (h_step_hyp_32934 : MatrixLinearNs178)
    (h_step_hyp_33746 : ComplexAnalyticNs124) : IsInjAbsExistsPred :=
  h_step_hyp_33746 h_step_hyp_57988 h_step_hyp_42624 h_step_hyp_16184 h_step_hyp_60060 h_step_hyp_32934

theorem core_arithmetic_prop_lem_286 (h_step_hyp_33746 : IsInjAbsExistsPred) (h_step_hyp_43230 : CoreArithmeticNs2388) :
    IsCardAbsExistsPred24 :=
  h_step_hyp_43230 h_step_hyp_33746

theorem core_arithmetic_prop_lem_360 (h_computable_hyp_72 : CoreArithmeticNs2024) (h_step_hyp_57946 : MatrixLinearNs1166)
    (h_eq_hyp_8428 : ComplexAnalyticNs118) : IsAbsExistsPred314 :=
  h_eq_hyp_8428 h_computable_hyp_72 h_step_hyp_57946

theorem core_arithmetic_prop_lem_602 (h_step_hyp_33746 : IsInjAbsExistsPred) (h_step_hyp_43230 : CoreArithmeticNs2388)
    (h_computable_hyp_72 : CoreArithmeticNs2024) (h_step_hyp_57946 : MatrixLinearNs1166) (h_eq_hyp_8428 : ComplexAnalyticNs118)
    (h_card_hyp_106 : MatrixLinearNs1624) (h_step_hyp_29782 : AbelianHeightsNs472) (h_step_hyp_44392 : IsHasSumEventuallyPred2) (h_step_hyp_39972 : ComplexAnalyticNs44)
    (h_step_hyp_15686 : AbelianHeightsNs306) : IsAbelianHeightsExistsPred124 :=
  h_step_hyp_15686 (core_arithmetic_prop_lem_286 h_step_hyp_33746 h_step_hyp_43230) (core_arithmetic_prop_lem_360 h_computable_hyp_72 h_step_hyp_57946 h_eq_hyp_8428)
    h_card_hyp_106 h_step_hyp_29782 h_step_hyp_44392 h_step_hyp_39972

theorem core_arithmetic_prop_lem_2628 (h_step_hyp_15686 : IsAbelianHeightsExistsPred124) (h_step_hyp_59138 : IsAbelianHeightsExistsPred192)
    (h_step_hyp_39972 : ComplexAnalyticNs44) (h_step_hyp_42308 : MatrixLinearNs2370) : IsAbelianHeightsExistsPred110 :=
  h_step_hyp_42308 h_step_hyp_15686 h_step_hyp_59138 h_step_hyp_39972

theorem core_arithmetic_prop_lem_742 (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_30316 : LinearRecurrenceNs114)
    (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_42308 : IsAbelianHeightsExistsPred110) (h_step_hyp_41608 : IsAbelianHeightsExistsPred232)
    (h_step_hyp_15352 : IsAbelianHeightsExistsPred214) (h_step_hyp_32798 : IsAbelianHeightsLePred80) (h_eq_hyp_286 : IsAbsExistsPred280)
    (h_step_hyp_5748 : AbelianHeightsNs560) : IsAbelianHeightsExistsPred64 :=
  h_step_hyp_5748 h_mem_hyp_4378 h_step_hyp_30316 h_step_hyp_43640 h_step_hyp_42308 h_step_hyp_41608 h_step_hyp_15352 h_step_hyp_32798 h_eq_hyp_286

theorem core_arithmetic_prop_lem_812 (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_30316 : LinearRecurrenceNs114)
    (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_42308 : IsAbelianHeightsExistsPred110) (h_step_hyp_41608 : IsAbelianHeightsExistsPred232)
    (h_step_hyp_15352 : IsAbelianHeightsExistsPred214) (h_step_hyp_32798 : IsAbelianHeightsLePred80) (h_eq_hyp_286 : IsAbelianHeightsEqPred788)
    (h_step_hyp_5748 : AbelianHeightsNs560) : IsAbelianHeightsEqPred742 :=
  fun habc ↦
    core_arithmetic_prop_lem_742 h_mem_hyp_4378 h_step_hyp_30316 h_step_hyp_43640 h_step_hyp_42308 h_step_hyp_41608 h_step_hyp_15352 h_step_hyp_32798 (h_eq_hyp_286 habc) h_step_hyp_5748

end Corollaries
