import Proofs.CoreArithmetic.CoreArithmeticNs48CoreArithmeticEqPart4

namespace Arithmetic2.E.CoreArithmeticNs48
open Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_prop_lem_1252 (hV : IsConvexMeasureEqPred252) (hW : IsCoreArithmeticEqPred1778) (hR : IsCoreArithmeticEqPred1736)
    (h_step_hyp_20560 : IsCoreArithmeticEqPred2278)
    (h_step_hyp_25862 : IsCoreArithmeticEqPred2914)
    (h_step_hyp_54432 : IsCoreArithmeticEqPred590)
    (h_step_hyp_30290 : IsCoreArithmeticEqPred2518)
    (h_step_hyp_43658 : IsCoreArithmeticEqPred2570)
    (h_step_hyp_18492 : IsCoreArithmeticEqPred3018)
    (h_step_hyp_28542 : IsCoreArithmeticEqPred2058)
    (h_step_hyp_40282 : IsCoreArithmeticEqPred1754)
    (h_step_hyp_3986 : IsCoreArithmeticEqPred1184)
    (h_step_hyp_28146 : IsCoreArithmeticEqPred1594)
    (h_step_hyp_3562 : IsCoreArithmeticEqPred2266)
    (h_step_hyp_15670 : IsCoreArithmeticEqPred2340)
    (h_step_hyp_6170 : IsCoreArithmeticEqPred2942)
    (h_step_hyp_3930 : IsCoreArithmeticEqPred1222) : IsCoreArithmeticEqPred2432 := by
  have h_step_hyp_1606 : DisjointStruct8 := h_step_hyp_20560 hV hW
  have h_step_hyp_24116 : CoreArithmeticStruct270 := h_step_hyp_25862 hV hW
  have h_step_hyp_37854 : IsDisjointExistsPred10 := h_step_hyp_54432 hV hW
  have h_step_hyp_758 : IsCardExistsPred28 := h_step_hyp_30290 hV hW hR h_step_hyp_1606 h_step_hyp_24116 h_step_hyp_37854
  have h_step_hyp_17544 : IsCoreArithmeticLePred32 := h_step_hyp_43658 hV hW
  have h_step_hyp_16274 : CoreArithmeticNs3658 := h_step_hyp_18492 hV hW hR h_step_hyp_758
  have h_step_hyp_12914 : DisjointZmodStruct4 := h_step_hyp_28542 hV hW
  have h_step_hyp_12698 : IsCoreArithmeticEqPred1156 := h_step_hyp_40282 hV hW
  have h_step_hyp_26920 : IsPrimeSurjZmodEqPred := h_step_hyp_3986 hV hW hR
  have h_step_hyp_39366 : IsCoreArithmeticEqPred2904 := h_step_hyp_28146 hV hW hR
  have h_step_hyp_55560 : IsCoreArithmeticEqPred1422 := h_step_hyp_3562 hV hW
  have h_step_hyp_55232 : IsCoreArithmeticLePred108 := h_step_hyp_15670 hV hW
  have h_step_hyp_25780 : IsCoreArithmeticLePred270 := h_step_hyp_6170 hV hW
  have h_step_hyp_55746 : IsCoreArithmeticEqPred810 := h_step_hyp_3930 hV hW
  exact ⟨h_step_hyp_1606, h_step_hyp_24116, h_step_hyp_37854, h_step_hyp_758, h_step_hyp_16274, h_step_hyp_17544, h_step_hyp_12914,
      h_step_hyp_12698, h_step_hyp_26920,
    h_step_hyp_39366, h_step_hyp_55560, h_step_hyp_55232, h_step_hyp_25780, h_step_hyp_55746⟩

end Arithmetic2.E.CoreArithmeticNs48
