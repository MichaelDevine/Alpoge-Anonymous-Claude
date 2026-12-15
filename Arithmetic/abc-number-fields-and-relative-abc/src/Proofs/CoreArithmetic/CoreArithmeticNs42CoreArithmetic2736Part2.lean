import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

namespace Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_prop_lem_2736 (hV : IsConvexMeasureEqPred252) (hW : IsCoreArithmeticEqPred1778)
    (h_step_hyp_60862 : IsCoreArithmeticEqPred1226)
    (h_step_hyp_40384 : IsCoreArithmeticEqPred2176)
    (h_step_hyp_19112 : IsCoreArithmeticEqPred772)
    (h_step_hyp_35382 : IsCoreArithmeticEqPred2026)
    (h_step_hyp_31860 : IsCoreArithmeticEqPred624)
    (h_step_hyp_11042 : IsCoreArithmeticEqPred984)
    (h_step_hyp_9626 : IsCoreArithmeticEqPred1864)
    (h_step_hyp_7602 : IsCoreArithmeticEqPred2936)
    (h_step_hyp_18448 : IsCoreArithmeticEqPred2604)
    (h_step_hyp_196 : IsCoreArithmeticEqPred818)
    (h_step_hyp_62616 : IsCoreArithmeticEqPred252)
    (h_step_hyp_812 : IsCoreArithmeticEqPred824)
    (h_step_hyp_27718 : IsCoreArithmeticEqPred1356)
    (h_step_hyp_57500 : IsCoreArithmeticEqPred42)
    (h_step_hyp_58286 : IsCoreArithmeticEqPred2958)
    (h_step_hyp_52342 : IsCoreArithmeticEqPred2156)
    (h_step_hyp_39988 : IsCoreArithmeticEqPred2192)
    (h_step_hyp_4352 : IsCoreArithmeticEqPred1938)
    (h_step_hyp_43876 : IsCoreArithmeticEqPred400)
    (h_step_hyp_46170 : IsCoreArithmeticEqPred1590)
    (h_step_hyp_46042 : IsCoreArithmeticEqPred2720)
    (h_step_hyp_3192 : IsCoreArithmeticEqPred2514)
    (h_step_hyp_33882 : IsCoreArithmeticEqPred2190)
    (h_step_hyp_17526 : IsCoreArithmeticEqPred2938)
    (h_step_hyp_45580 : IsCoreArithmeticEqPred3008)
    (h_step_hyp_14698 : IsCoreArithmeticEqPred1372)
    (h_step_hyp_5770 : IsCoreArithmeticEqPred1340)
    (h_step_hyp_24712 : IsCoreArithmeticEqPred2770)
    (h_step_hyp_58544 : IsCoreArithmeticEqPred156)
    (h_step_hyp_16716 : IsCoreArithmeticEqPred1458)
    (h_step_hyp_19614 : IsCoreArithmeticEqPred460)
    (h_step_hyp_63096 : IsCoreArithmeticEqPred3046)
    (h_step_hyp_2672 : IsCoreArithmeticEqPred1188) :
    IsCoreArithmeticEqPred1736 := by
  have h_step_hyp_24172 : IsExpSumEqPred := h_step_hyp_60862 hV hW
  have h_step_hyp_262 : IsExpAbsNeZeroPred := h_step_hyp_40384 hV hW
  have h_step_hyp_28334 : IsMatrixSurjSumEqPred := h_step_hyp_19112 hV hW
  have transfer : HeightTransfer := h_step_hyp_35382 hV hW
  have h_step_hyp_36636 : ConvexMeasureNs2066 := h_step_hyp_31860 hV hW
  have core_arithmetic_eq_lem_2994 : IsPrimeZmodMemPred4 := h_step_hyp_11042 hV hW
  have core_arithmetic_eq_lem_22730 : IsAbsSumLePred36 := h_step_hyp_9626 hV hW
  have core_arithmetic_eq_lem_18688 : CoreArithmeticNs1802 := h_step_hyp_7602 hV hW
  have core_arithmetic_eq_lem_12084 : CoreArithmeticNs3760 := h_step_hyp_18448 hV hW h_step_hyp_36636 core_arithmetic_eq_lem_18688
  have h_step_hyp_32654 : CombinatoricsGraphNs660 := h_step_hyp_196 hV hW transfer h_step_hyp_36636 core_arithmetic_eq_lem_18688 core_arithmetic_eq_lem_12084
  have core_arithmetic_eq_lem_20306 : IsCoreArithmeticLePred224 := h_step_hyp_62616 hV hW
  have core_arithmetic_eq_lem_17330 : IsCoreArithmeticEqPred2508 := h_step_hyp_812 hV hW
  have h_step_hyp_46384 : IsCoreArithmeticLePred142 := h_step_hyp_27718 hV hW
  have h_step_hyp_37368 : CoreArithmeticNs1238 := h_step_hyp_57500 hV hW h_step_hyp_46384
  have core_arithmetic_eq_lem_24012 : IsCoreArithmeticEqPred1230 := h_step_hyp_58286 hV hW
  have core_arithmetic_eq_lem_17584 : IsCoreArithmeticLePred216 := h_step_hyp_52342 hV hW
  have core_arithmetic_eq_lem_20866 : IsCoreArithmeticLePred282 := h_step_hyp_39988 hV hW
  have h_step_hyp_43278 : CombinatoricsGraphNs162 := h_step_hyp_4352 hV hW
  have combinatorics_graph_eq_lem_2340 : CombinatoricsGraphNs714 := h_step_hyp_43876 hV hW transfer
  have combinatorics_graph_eq_lem_88 : IsCardAbsExistsPred8 := h_step_hyp_46170 hV hW transfer
  have h_step_hyp_46684 : IsCoreArithmeticEqPred914 := h_step_hyp_46042 hV hW core_arithmetic_eq_lem_17330
  have h_step_hyp_39032 : IsCoreArithmeticEqZeroPred44 := h_step_hyp_3192 hV hW
  have h_step_hyp_30476 : IsExpAbsNeZeroPred6 := h_step_hyp_33882 hV hW
  have h_step_hyp_26504 : IsExpAbsProdNeZeroPred := h_step_hyp_17526 hV hW
  have h_step_hyp_55108 : IsCoreArithmeticEqPred2218 := h_step_hyp_45580 hV hW combinatorics_graph_eq_lem_2340
  have h_step_hyp_8470 : IsCoreArithmeticEqPred430 := h_step_hyp_14698 hV hW
  have h_step_hyp_2020 : IsCardAbsLePred6 := h_step_hyp_5770 hV hW transfer core_arithmetic_eq_lem_2994 combinatorics_graph_eq_lem_88
  have h_step_hyp_43116 : IsCardAbsLePred8 := h_step_hyp_24712 hV hW core_arithmetic_eq_lem_2994
  have h_step_hyp_5300 : IsSumEqPred22 := h_step_hyp_58544 hV hW
  have core_arithmetic_eq_lem_3682 : CoreArithmeticNs794 := h_step_hyp_16716 hV hW
  have h_step_hyp_57520 : CoreArithmeticNs3472 := h_step_hyp_19614 hV hW h_step_hyp_2020 h_step_hyp_43116
  have core_arithmetic_eq_lem_23452 : IsCoreArithmeticEqPred3042 := h_step_hyp_63096 hV hW
  have core_arithmetic_eq_lem_12358 : IsCoreArithmeticLePred218 := h_step_hyp_2672 hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem core_arithmetic_prop_lem_898 (hV : IsConvexMeasureEqPred252) (hW : IsCoreArithmeticEqPred1778) (hR : IsCoreArithmeticEqPred1736) (h_step_hyp_14342 : IsCoreArithmeticEqPred856)
    (h_step_hyp_55520 : IsCoreArithmeticEqPred2582) :
    IsCoreArithmeticEqPred426 :=
  ⟨h_step_hyp_14342 hV hW hR, h_step_hyp_55520 hV hW hR⟩

end Arithmetic2.E.CoreArithmeticNs42
