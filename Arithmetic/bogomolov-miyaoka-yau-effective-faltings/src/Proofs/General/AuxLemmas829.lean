import Proofs.IntermediateField.IntermediateFieldValuationSubmodule5

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291

set_option linter.unusedVariables false

theorem aux_lem_324 (h_step_10174 : auxDef_13454) (h_step_39792 : auxDef_10415) (h_step_32215 : auxDef_3311) (h_step_54891 : auxDef_4391)
    (h_step_6291 : auxDef_4497) (h_step_52260 : auxDef_2088) (h_step_5802 : auxDef_1940) (h_step_49494 : AuxNs6565) (h_step_42875 : auxDef_563)
    (h_step_11229 : auxDef_12166) (h_step_51950 : AuxNs3760) (h_step_47586 : auxDef_8783) (h_step_25838 : AuxNs2262) (h_step_27187 : auxDef_10226)
    (h_step_5485 : auxDef_8437) (h_step_41498 : auxDef_8495) (h_step_29027 : auxDef_11919) (h_step_34248 : auxDef_6851) (h_step_8661 : auxDef_12469) (h_step_37301 : auxDef_9323)
    (h_step_16022 : auxDef_2213) (h_step_23435 : auxDef_4669) (h_step_45779 : auxDef_593) (h_step_3534 : auxDef_11626) (h_step_6370 : auxDef_4688)
    (h_step_40141 : auxDef_5198) (h_step_26499 : auxDef_5805) (h_step_6471 : auxDef_9759) (h_step_32847 : AuxNs1440) (h_step_16695 : auxDef_3489)
    (h_step_19460 : auxDef_10538) (h_step_33250 : auxDef_5283) (h_step_46213 : auxDef_3399) (h_step_30690 : auxDef_6938) (h_step_29745 : auxDef_7535)
    (h_step_19438 : auxDef_5468) (h_step_47019 : auxDef_2783) (h_step_55301 : auxDef_4838) (h_step_44120 : auxDef_5757) (h_step_48409 : auxDef_13522) (h_step_13161 : auxDef_2252)
    (h_step_51286 : auxDef_9192) (h_step_12986 : auxDef_3936) (h_step_479 : auxDef_10816) (h_step_22316 : auxDef_1047) (h_step_14141 : auxDef_4372) (h_step_19975 : auxDef_544)
    (h_step_292 : auxDef_896) (h_step_13557 : auxDef_1311) :
    ValuationNormNnrealStruct → AuxNs2638 → AuxNs6813.valuationAlgHomNnrealDef_20 → Dual := fun h_step_31758 h_step_54036 h_step_22927 =>
  have h_step_38587 : auxDef_10038 := h_step_10174
  have h_step_23903 : AuxNs166 := h_step_39792
  have h_step_41421 : AuxNs392 := h_step_54891
  have h_step_9926 : AuxNs188 := h_step_6291
  have h_step_20742 : finsetDef_302 := h_step_52260 h_step_31758
  have h_step_1627 : Lift := h_step_51950
  have h_step_27480 : AuxNs5180 := h_step_47586
  have h_step_26791 : AuxNs4592 := h_step_27187
  have h_step_42538 : AuxNs2684 := h_step_8661
  have h_step_14681 : sumDef_166 := h_step_37301
  have h_step_22120 : finrankLogNnrealDef := h_step_6370 h_step_31758 h_step_54036
  have h_step_3043 : galoisIntermediateFieldDef := h_step_40141
  have h_step_29217 : subgroupDef_59 := h_step_26499
  have h_step_41982 : AuxNs3403 := h_step_6471
  have h_step_33960 : AuxNs28 := h_step_46213
  have h_step_8152 : auxDef_9559 := h_step_47019
  have h_step_41332 : auxDef_2210 := h_step_55301
  have h_step_38724 : auxDef_41 := h_step_44120
  have h_step_31286 : auxDef_4827 := h_step_13161
  have h_step_3907 : auxDef_5269 := h_step_12986
  have h_step_18587 : nnrealDef_79 := h_step_32215 h_step_22927 h_step_23903
  have h_step_20377 : AuxNs5498 := h_step_5802 h_step_23903
  have h_step_34057 : AuxNs1824 := h_step_25838 h_step_27480
  have h_step_6869 : AuxNs466 := h_step_5485 h_step_1627
  have h_step_4357 : auxDef_180 := h_step_34248 h_step_1627
  have h_step_40555 : AuxNs1402 := h_step_16022 h_step_9926 h_step_42538 h_step_14681
  have h_step_1130 : AuxNs1889 := h_step_23435 h_step_22927 h_step_38587
  have h_step_16937 : algHomDef_9 := h_step_45779 h_step_27480
  have h_step_32696 : AuxNs73 := h_step_32847 h_step_3043 h_step_29217 h_step_41982
  have h_step_43310 : aux_sym_142 := h_step_30690 h_step_38587
  have h_step_43136 : AuxNs117 := h_step_29745 h_step_38587
  have h_step_524 : AuxNs5324 := h_step_48409 h_step_41421 h_step_8152 h_step_41332 h_step_38724
  have h_step_34898 : auxDef_51 := h_step_51286 h_step_31286
  have h_step_9576 : AuxNs4960 := h_step_479 h_step_3907
  have h_step_43337 : AuxNs57 := h_step_49494 h_step_20377
  have h_step_30759 : auxDef_5227 := h_step_11229 h_step_18587
  have h_step_44579 : aux_sym_311 := h_step_41498 h_step_27480 h_step_26791 h_step_6869
  have h_step_24363 : valuationAlgHomNnrealDef_13 := h_step_3534 h_step_1130 h_step_16937
  have h_step_53450 : auxDef_5211 := h_step_16695 h_step_22120 h_step_32696
  have h_step_49075 : auxDef_4963 := h_step_19438 h_step_38587 h_step_18587 h_step_41421 h_step_33960 h_step_43310 h_step_43136
  have h_step_9035 : AuxNs411 := h_step_22316 h_step_9576
  have h_step_37363 : auxDef_12210 := h_step_42875 h_step_43337
  have h_step_28809 : Indep := h_step_29027 h_step_34057 h_step_26791 h_step_44579
  have h_step_31033 : AuxNs450 := h_step_14141 h_step_9035
  have h_step_52741 : aux_decl_852 := h_step_19460 h_step_28809 h_step_24363 h_step_53450
  have h_step_4038 : AuxNs273 := h_step_33250 h_step_37363 h_step_30759 h_step_1627 h_step_28809 h_step_4357 h_step_40555 h_step_52741
  have h_step_32358 : AuxNs5669 := h_step_19975 h_step_41421 h_step_9926 h_step_20742 h_step_4038 h_step_49075 h_step_524 h_step_34898
  have h_step_17903 : AuxNs29 := h_step_292 h_step_38587 h_step_41421 h_step_9926 h_step_20742 h_step_34057 h_step_31033 h_step_32358
  have h_step_39256 : Dual := h_step_13557 h_step_38587 h_step_17903
  h_step_39256

end aux_sym_5167.AuxNs727.AuxNs266
