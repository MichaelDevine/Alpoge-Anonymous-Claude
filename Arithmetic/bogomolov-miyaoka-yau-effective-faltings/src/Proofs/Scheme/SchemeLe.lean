import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

namespace aux_sym_5167.AuxNs6225.Scheme

theorem aux_lem_324 (h_step_22118 : auxDef_4296) (h_step_48136 : auxDef_13709) (h_step_12948 : auxDef_10599)
    (h_step_1691 : auxDef_5239) (h_step_35043 : AuxNs5838) (h_step_4834 : auxDef_3374) (h_step_35504 : auxDef_6145)
    (h_step_11567 : auxDef_12422) (h_step_18518 : AuxNs6128) (h_step_36580 : auxDef_4377) (h_step_45908 : auxDef_2587)
    (h_step_500 : auxDef_1561) (h_step_10884 : auxDef_11532) (h_step_20173 : auxDef_6092) (h_step_5957 : auxDef_1322)
    (h_step_49220 : auxDef_12654) (h_step_53063 : auxDef_14043) (h_step_29001 : auxDef_13140) (h_step_44303 : auxDef_934)
    (h_step_55997 : auxDef_11016) (h_step_33574 : auxDef_3153) (h_step_45825 : auxDef_13003) (h_step_19491 : auxDef_10111)
    (h_step_50570 : auxDef_13860) (h_step_53998 : auxDef_7836) (h_step_28962 : auxDef_3401) (h_step_46538 : AuxNs5878) :
    AuxStruct70 → AuxNs6291.AuxNs2638 → (∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g) → numberFieldDef_202 → numberFieldFinrankFinsetDef_23 := fun k c sp fb =>
  have h_step_1117 : AuxNs137 := h_step_22118
  have h_step_42196 : derivationRingHomDef := h_step_48136 k
  have h_step_22005 : derivationIdealLocalizationDef := h_step_12948 k
  have h_step_8762 : linIndepAlgHomCardDef := h_step_1691
  have h_step_48623 : auxDef_85 := h_step_35043 k h_step_1117
  have h_step_2658 : AuxNs460 := h_step_4834 h_step_1117 h_step_48623
  have h_step_56056 : AuxNs464 := h_step_35504
  have h_step_14098 : auxDef_128 := h_step_11567
  have h_step_19551 : aux_sym_223 := h_step_18518 h_step_1117 h_step_14098
  have h_step_28111 : aux_sym_2892 := h_step_36580
  have h_step_15768 : schemeRingHomAlgHomDef_6 := h_step_45908 k
  have h_step_53991 : AuxNs4935 := h_step_500 k h_step_1117 h_step_42196 h_step_22005 h_step_28111 h_step_15768
  have h_step_17539 : AuxNs6103 := h_step_10884 k h_step_1117 h_step_8762 h_step_53991
  have h_step_23130 : numberFieldDef_41 := h_step_20173 k h_step_1117
  have h_step_36409 : numberFieldDerivationAlgHomDef := h_step_5957 k
  have h_step_25518 : AuxNs92 := h_step_49220 k
  have h_step_47394 : algHomDef_251 := h_step_53063 c k
  have h_step_51464 : finrankSubmoduleLinIndepDef_3 := h_step_29001 c h_step_25518 h_step_47394
  have h_step_30146 : algHomSubfieldDef := h_step_44303
  have h_step_44889 : algHomFinsetSumDef_8 := h_step_55997 h_step_1117 h_step_14098 h_step_25518 h_step_30146
  have h_step_6522 : placeAlgHomDef := h_step_33574 h_step_1117 h_step_2658 h_step_56056 h_step_19551 h_step_51464 h_step_44889
  have h_step_5265 : integralPolyTraceDef_2 := h_step_45825 k
  have h_step_29556 : ringHomAlgHomComplexDef_3 := h_step_19491 c k h_step_5265
  have h_step_27799 : mvpolyFinrankAlgHomDef_2 := h_step_50570 h_step_25518
  have h_step_11859 : numberFieldDef_99 := h_step_53998 k
  have h_step_33455 : AuxStruct14 := h_step_28962 c k
  h_step_46538 k h_step_17539 h_step_23130 h_step_36409 h_step_25518 h_step_51464 h_step_6522 h_step_29556 h_step_27799 h_step_11859 h_step_33455 sp fb

end aux_sym_5167.AuxNs6225.Scheme
