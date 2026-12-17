import Proofs.General.AuxLemmas1392

namespace aux_sym_5167.E.AuxNs96
open aux_sym_5167.E.aux_sym_96

theorem aux_lem_10625 (hV : auxDef_14202) (hW : auxDef_8241) (hR : auxDef_8072)
    (h_step_18190 : auxDef_10735)
    (h_step_22860 : auxDef_13549)
    (h_step_48199 : auxDef_2853)
    (h_step_26740 : auxDef_11803)
    (h_step_38557 : auxDef_12061)
    (h_step_16343 : auxDef_14021)
    (h_step_25229 : auxDef_9789)
    (h_step_35562 : auxDef_8133)
    (h_step_3499 : auxDef_5584)
    (h_step_24884 : auxDef_7473)
    (h_step_3129 : auxDef_10683)
    (h_step_13836 : auxDef_11042)
    (h_step_5378 : auxDef_13672)
    (h_step_3458 : auxDef_5792) : auxDef_11415 := by
  have h_step_1388 : finsetDef_385 := h_step_18190 hV hW
  have h_step_21365 : distDef_14 := h_step_22860 hV hW
  have h_step_33432 : distFinsetDef_5 := h_step_48199 hV hW
  have h_step_629 : finsetCardDef_14 := h_step_26740 hV hW hR h_step_1388 h_step_21365 h_step_33432
  have h_step_15473 : finsetDef_44 := h_step_38557 hV hW
  have h_step_14335 : AuxNs6281 := h_step_16343 hV hW hR h_step_629
  have h_step_11399 : zmodFinsetDef_26 := h_step_25229 hV hW
  have h_step_11214 : finsetDef_180 := h_step_35562 hV hW
  have h_step_23802 : zmodDef_131 := h_step_3499 hV hW hR
  have h_step_34787 : auxDef_13490 := h_step_24884 hV hW hR
  have h_step_49191 : nnrealDef_98 := h_step_3129 hV hW
  have h_step_48909 : distDef_6 := h_step_13836 hV hW
  have h_step_22789 : auxDef_7800 := h_step_5378 hV hW
  have h_step_49370 : auxDef_3893 := h_step_3458 hV hW
  exact ⟨h_step_1388, h_step_21365, h_step_33432, h_step_629, h_step_14335, h_step_15473, h_step_11399,
      h_step_11214, h_step_23802,
    h_step_34787, h_step_49191, h_step_48909, h_step_22789, h_step_49370⟩

end aux_sym_5167.E.AuxNs96
