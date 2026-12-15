module
public import Proofs.MatrixLinear.CorollariesNormExistsPred26

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_prop_lem_1008 (h_step_hyp_23014 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310) (h_step_hyp_50372 : IsMeasurableDvdPred)
    (h_step_hyp_15352 : IsAbelianHeightsExistsPred214) (h_step_hyp_20848 : IsAbelianHeightsEqPred650) : IsInjNeZeroPred6 :=
  h_step_hyp_20848 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352

theorem core_arithmetic_prop_lem_778 (h_step_hyp_37990 : IsMatrixLinearExistsPred452) (h_step_hyp_23014 : IsHasSumNormSumEqZeroPred)
    (h_step_hyp_16146 : CombinatoricsGraphNs310) (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_15352 : IsAbelianHeightsExistsPred214) (h_step_hyp_20848 : IsAbelianHeightsEqPred650)
    (hInv : IsNormAbsExistsPred12) (h_step_hyp_8452 : IsMatrixLinearEqPred1762) : IsNormAbsExistsPred6 :=
  h_step_hyp_8452 h_step_hyp_37990 (core_arithmetic_prop_lem_1008 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848) hInv

theorem core_arithmetic_prop_lem_3274 (h_step_hyp_37990 : IsMatrixLinearExistsPred452) (hDiv : CombinatoricsGraphNs954)
    (h_step_hyp_46760 : IsMatrixLinearEqPred818) : IsNormExistsPred62 :=
  h_step_hyp_46760 h_step_hyp_37990 hDiv

theorem core_arithmetic_prop_lem_1460 (h_step_hyp_37990 : IsMatrixLinearExistsPred452) (h_step_hyp_23014 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310)
    (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_15352 : IsAbelianHeightsExistsPred214) (h_step_hyp_20848 : IsAbelianHeightsEqPred650) (hInv : IsNormAbsExistsPred12)
    (h_step_hyp_8452 : IsMatrixLinearEqPred1762) (h_step_hyp_38590 : IsDiffNormAbsExistsPred) (hDiv : CombinatoricsGraphNs954)
    (h_step_hyp_46760 : IsMatrixLinearEqPred818) (h_eq_hyp_1094 : IsMatrixLinearEqPred1164) : IsNormExistsPred30 :=
  h_eq_hyp_1094 (core_arithmetic_prop_lem_778 h_step_hyp_37990 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848 hInv h_step_hyp_8452) h_step_hyp_38590
    (core_arithmetic_prop_lem_3274 h_step_hyp_37990 hDiv h_step_hyp_46760)

theorem core_arithmetic_prop_lem_2970 (h_step_hyp_37990 : IsMatrixLinearExistsPred452) (h_step_hyp_39972 : ComplexAnalyticNs44)
    (h_step_hyp_9386 : IsMatrixLinearEqPred1904) : IsPrimeExistsPred28 :=
  h_step_hyp_9386 h_step_hyp_37990 h_step_hyp_39972

theorem core_arithmetic_prop_lem_330 (hMin : IsAbelianHeightsNeZeroPred84) (h_step_hyp_59918 : IsTendstoNeZeroPred) (h_step_hyp_47336 : IsMatrixLinearEqPred276) :
    IsMatrixLinearExistsPred160 :=
  h_step_hyp_47336 hMin h_step_hyp_59918

theorem core_arithmetic_prop_lem_1186 (hMin : IsAbelianHeightsNeZeroPred84) (h_step_hyp_59918 : IsTendstoNeZeroPred)
    (h_step_hyp_47336 : IsMatrixLinearEqPred276) (h_step_hyp_12170 : IsWittSubspaceNeZeroPred16) (h_step_hyp_40504 : IsWittSubspaceExistsPred290)
    (h_step_hyp_53980 : IsMatrixDetSumExistsPred2) (h_step_hyp_4060 : IsMatrixLinearEqPred746) : IsLinIndepExistsPred4 :=
  h_step_hyp_4060 (core_arithmetic_prop_lem_330 hMin h_step_hyp_59918 h_step_hyp_47336) h_step_hyp_12170 h_step_hyp_40504 h_step_hyp_53980

theorem core_arithmetic_prop_lem_2872 (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_30316 : LinearRecurrenceNs114)
    (h_step_hyp_25126 : IsPrimeLePred22) (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_42308 : IsAbelianHeightsExistsPred110) (h_step_hyp_37990 : IsMatrixLinearExistsPred452)
    (h_step_hyp_39972 : ComplexAnalyticNs44) (h_step_hyp_60422 : IsMatrixLinearEqPred1904) (h_step_hyp_23672 : IsPrimeExistsPred100)
    (h_step_hyp_23014 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310) (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_15352 : IsAbelianHeightsExistsPred214)
    (h_step_hyp_20848 : IsAbelianHeightsEqPred650) (hInv : IsNormAbsExistsPred12) (h_step_hyp_8452 : IsMatrixLinearEqPred1762)
    (h_step_hyp_38590 : IsDiffNormAbsExistsPred) (hDiv : CombinatoricsGraphNs954) (h_step_hyp_46760 : IsMatrixLinearEqPred818)
    (h_eq_hyp_1094 : IsMatrixLinearEqPred1164) (h_step_hyp_40972 : IsNormExistsPred98) (h_step_hyp_52294 : IsMatrixLinearEqPred778) :
    IsPadicValPrimeIffPred :=
  h_step_hyp_52294 h_mem_hyp_4378 h_step_hyp_30316 h_step_hyp_25126 h_step_hyp_43640 h_step_hyp_42308 (core_arithmetic_prop_lem_2970 h_step_hyp_37990 h_step_hyp_39972 h_step_hyp_60422) h_step_hyp_23672
    (core_arithmetic_prop_lem_1460 h_step_hyp_37990 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848 hInv h_step_hyp_8452 h_step_hyp_38590 hDiv h_step_hyp_46760 h_eq_hyp_1094) h_step_hyp_40972

theorem core_arithmetic_prop_lem_834 (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_30316 : LinearRecurrenceNs114)
    (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_37990 : IsMatrixLinearExistsPred452) (h_step_hyp_23014 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310)
    (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_15352 : IsAbelianHeightsExistsPred214) (h_step_hyp_20848 : IsAbelianHeightsEqPred650) (hInv : IsNormAbsExistsPred12)
    (h_step_hyp_8452 : IsMatrixLinearEqPred1762) (h_step_hyp_38590 : IsDiffNormAbsExistsPred) (hDiv : CombinatoricsGraphNs954)
    (h_step_hyp_46760 : IsMatrixLinearEqPred818) (h_eq_hyp_1094 : IsMatrixLinearEqPred1164) (h_step_hyp_40972 : IsNormExistsPred98)
    (hMin : IsAbelianHeightsNeZeroPred84) (h_step_hyp_59918 : IsTendstoNeZeroPred) (h_step_hyp_47336 : IsMatrixLinearEqPred276)
    (h_step_hyp_54988 : IsCardExistsPred76) (h_step_hyp_12170 : IsWittSubspaceNeZeroPred16) (h_step_hyp_40504 : IsWittSubspaceExistsPred290)
    (h_step_hyp_53980 : IsMatrixDetSumExistsPred2) (h_step_hyp_4060 : IsMatrixLinearEqPred746) (h_step_hyp_54644 : IsMatrixLinearEqPred156) : IsLinIndepNormExistsPred8 :=
  h_step_hyp_54644 h_mem_hyp_4378 h_step_hyp_30316 h_step_hyp_43640
    (core_arithmetic_prop_lem_1460 h_step_hyp_37990 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848 hInv h_step_hyp_8452 h_step_hyp_38590 hDiv h_step_hyp_46760 h_eq_hyp_1094) h_step_hyp_40972
    (core_arithmetic_prop_lem_330 hMin h_step_hyp_59918 h_step_hyp_47336) h_step_hyp_54988
    (core_arithmetic_prop_lem_1186 hMin h_step_hyp_59918 h_step_hyp_47336 h_step_hyp_12170 h_step_hyp_40504 h_step_hyp_53980 h_step_hyp_4060)

theorem core_arithmetic_prop_lem_3598 (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_30316 : LinearRecurrenceNs114)
    (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_37990 : IsMatrixLinearExistsPred452) (h_step_hyp_23014 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310)
    (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_15352 : IsAbelianHeightsExistsPred214) (h_step_hyp_20848 : IsAbelianHeightsEqPred650) (hInv : IsNormAbsExistsPred12)
    (h_step_hyp_8452 : IsMatrixLinearEqPred1762) (h_step_hyp_38590 : IsDiffNormAbsExistsPred) (hDiv : CombinatoricsGraphNs954)
    (h_step_hyp_46760 : IsMatrixLinearEqPred818) (h_eq_hyp_1094 : IsMatrixLinearEqPred1164) (h_step_hyp_40972 : IsNormExistsPred98)
    (hMin : IsAbelianHeightsNeZeroPred84) (h_step_hyp_59918 : IsTendstoNeZeroPred) (h_step_hyp_47336 : IsMatrixLinearEqPred276)
    (h_step_hyp_54988 : IsCardExistsPred76) (h_step_hyp_12170 : IsWittSubspaceNeZeroPred16) (h_step_hyp_40504 : IsWittSubspaceExistsPred290)
    (h_step_hyp_53980 : IsMatrixDetSumExistsPred2) (h_step_hyp_4060 : IsMatrixLinearEqPred746) (h_step_hyp_54644 : IsMatrixLinearEqPred156)
    (h_step_hyp_5940 : IsAbsNeZeroPred42) (h_step_hyp_20206 : IsMatrixLinearEqPred1660) : IsLinIndepNormExistsPred2 :=
  h_step_hyp_20206
    (core_arithmetic_prop_lem_834 h_mem_hyp_4378 h_step_hyp_30316 h_step_hyp_43640 h_step_hyp_37990 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848 hInv h_step_hyp_8452 h_step_hyp_38590 hDiv
      h_step_hyp_46760 h_eq_hyp_1094 h_step_hyp_40972 hMin h_step_hyp_59918 h_step_hyp_47336 h_step_hyp_54988 h_step_hyp_12170 h_step_hyp_40504 h_step_hyp_53980 h_step_hyp_4060 h_step_hyp_54644)
    h_step_hyp_5940 (core_arithmetic_prop_lem_330 hMin h_step_hyp_59918 h_step_hyp_47336) h_step_hyp_12170 h_step_hyp_40504 h_step_hyp_53980

theorem core_arithmetic_prop_lem_3330 (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_30316 : LinearRecurrenceNs114)
    (h_step_hyp_25126 : IsPrimeLePred22) (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_42308 : IsAbelianHeightsExistsPred110) (h_step_hyp_37990 : IsMatrixLinearExistsPred452)
    (h_step_hyp_39972 : ComplexAnalyticNs44) (h_step_hyp_60422 : IsMatrixLinearEqPred1904) (h_step_hyp_23672 : IsPrimeExistsPred100)
    (h_step_hyp_23014 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310) (h_step_hyp_50372 : IsMeasurableDvdPred) (h_step_hyp_15352 : IsAbelianHeightsExistsPred214)
    (h_step_hyp_20848 : IsAbelianHeightsEqPred650) (hInv : IsNormAbsExistsPred12) (h_step_hyp_8452 : IsMatrixLinearEqPred1762)
    (h_step_hyp_38590 : IsDiffNormAbsExistsPred) (hDiv : CombinatoricsGraphNs954) (h_step_hyp_46760 : IsMatrixLinearEqPred818)
    (h_eq_hyp_1094 : IsMatrixLinearEqPred1164) (h_step_hyp_52294 : IsMatrixLinearEqPred778) (hMin : IsAbelianHeightsNeZeroPred84)
    (h_step_hyp_59918 : IsTendstoNeZeroPred) (h_step_hyp_47336 : IsMatrixLinearEqPred276) (h_step_hyp_12170 : IsWittSubspaceNeZeroPred16) (h_step_hyp_53980 : IsMatrixDetSumExistsPred2)
    (h_step_hyp_4060 : IsMatrixLinearEqPred746) (h_step_hyp_54644 : IsMatrixLinearEqPred156) (h_step_hyp_5940 : IsAbsNeZeroPred42)
    (h_step_hyp_20206 : IsMatrixLinearEqPred1660) (h_step_hyp_40972 : IsAbelianHeightsExistsPred226 → IsNormExistsPred98) (h_step_hyp_40504 : IsAbelianHeightsExistsPred226 → IsWittSubspaceExistsPred290)
    (h_step_hyp_54988 : IsAbelianHeightsExistsPred226 → IsCardExistsPred76) : IsMatrixLinearEqPred1540 := fun habc ↦
  ⟨core_arithmetic_prop_lem_834 h_mem_hyp_4378 h_step_hyp_30316 h_step_hyp_43640 h_step_hyp_37990 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848 hInv h_step_hyp_8452 h_step_hyp_38590 hDiv
      h_step_hyp_46760 h_eq_hyp_1094 (h_step_hyp_40972 habc) hMin h_step_hyp_59918 h_step_hyp_47336 (h_step_hyp_54988 habc) h_step_hyp_12170 (h_step_hyp_40504 habc) h_step_hyp_53980 h_step_hyp_4060 h_step_hyp_54644,
    core_arithmetic_prop_lem_2872 h_mem_hyp_4378 h_step_hyp_30316 h_step_hyp_25126 h_step_hyp_43640 h_step_hyp_42308 h_step_hyp_37990 h_step_hyp_39972 h_step_hyp_60422 h_step_hyp_23672 h_step_hyp_23014 h_step_hyp_16146
      h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848 hInv h_step_hyp_8452 h_step_hyp_38590 hDiv h_step_hyp_46760 h_eq_hyp_1094 (h_step_hyp_40972 habc) h_step_hyp_52294,
    core_arithmetic_prop_lem_3598 h_mem_hyp_4378 h_step_hyp_30316 h_step_hyp_43640 h_step_hyp_37990 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848 hInv h_step_hyp_8452 h_step_hyp_38590
      hDiv h_step_hyp_46760 h_eq_hyp_1094 (h_step_hyp_40972 habc) hMin h_step_hyp_59918 h_step_hyp_47336 (h_step_hyp_54988 habc) h_step_hyp_12170 (h_step_hyp_40504 habc) h_step_hyp_53980 h_step_hyp_4060 h_step_hyp_54644
      h_step_hyp_5940 h_step_hyp_20206,
    core_arithmetic_prop_lem_1186 hMin h_step_hyp_59918 h_step_hyp_47336 h_step_hyp_12170 (h_step_hyp_40504 habc) h_step_hyp_53980 h_step_hyp_4060⟩

theorem core_arithmetic_prop_lem_1412 (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_30316 : LinearRecurrenceNs114)
    (h_step_hyp_37990 : IsMatrixLinearExistsPred452) (h_step_hyp_23014 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310) (h_step_hyp_50372 : IsMeasurableDvdPred)
    (h_step_hyp_15352 : IsAbelianHeightsExistsPred214) (h_step_hyp_20848 : IsAbelianHeightsEqPred650) (hInv : IsNormAbsExistsPred12)
    (h_step_hyp_8452 : IsMatrixLinearEqPred1762) (h_step_hyp_38590 : IsDiffNormAbsExistsPred) (hDiv : CombinatoricsGraphNs954)
    (h_step_hyp_46760 : IsMatrixLinearEqPred818) (h_eq_hyp_1094 : IsMatrixLinearEqPred1164) (h_step_hyp_5940 : IsAbsNeZeroPred42)
    (h_step_hyp_55632 : IsNormNeZeroPred2) (h_step_hyp_17684 : IsMatrixLinearEqPred1824) : IsNormExistsPred26 :=
  h_step_hyp_17684 h_mem_hyp_4378 h_step_hyp_30316
    (core_arithmetic_prop_lem_1460 h_step_hyp_37990 h_step_hyp_23014 h_step_hyp_16146 h_step_hyp_50372 h_step_hyp_15352 h_step_hyp_20848 hInv h_step_hyp_8452 h_step_hyp_38590 hDiv h_step_hyp_46760 h_eq_hyp_1094) h_step_hyp_5940
    h_step_hyp_55632

theorem core_arithmetic_prop_lem_3044 (hMin : IsAbelianHeightsNeZeroPred84) (h_step_hyp_59918 : IsTendstoNeZeroPred)
    (h_step_hyp_47336 : IsMatrixLinearEqPred276) (h_step_hyp_12170 : IsWittSubspaceNeZeroPred16) (h_step_hyp_40504 : IsWittSubspaceExistsPred290)
    (h_step_hyp_53980 : IsMatrixDetSumExistsPred2) (h_step_hyp_20206 : IsMatrixLinearEqPred126) : IsLinIndepSubmoduleExistsPred10 :=
  h_step_hyp_20206 (core_arithmetic_prop_lem_330 hMin h_step_hyp_59918 h_step_hyp_47336) h_step_hyp_12170 h_step_hyp_40504 h_step_hyp_53980

end Corollaries
