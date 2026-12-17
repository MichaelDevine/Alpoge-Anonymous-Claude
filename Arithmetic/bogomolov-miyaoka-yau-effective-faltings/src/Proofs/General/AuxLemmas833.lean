import Proofs.Derivation.DerivationMatrixDet29

namespace aux_sym_5167.AuxNs6291.AuxNs3879

theorem aux_lem_324 (h_step_36093 : auxDef_13141) (h_step_23745 : auxDef_11707) (h_step_3344 : auxDef_7196) (h_step_50875 : auxDef_5284)
    (h_step_1669 : auxDef_12329) (h_step_15674 : AuxNs6039) (h_step_28285 : auxDef_13391) (h_step_47738 : auxDef_3025) (h_step_23589 : auxDef_6017)
    (h_step_16885 : auxDef_9649) (h_step_795 : auxDef_4986) (h_step_51059 : auxDef_4922) (h_step_18107 : auxDef_9512) (h_step_44215 : auxDef_3038)
    (h_step_46691 : auxDef_9079) (h_step_34854 : auxDef_5592) (h_step_40465 : auxDef_10375) (h_step_16667 : auxDef_7599)
    (h_step_54912 : auxDef_10623) (h_step_1583 : auxDef_1878) (h_step_4143 : auxDef_13066) (h_step_39555 : auxDef_8260) (h_step_12042 : auxDef_8649)
    (h_step_41223 : auxDef_9354) (h_step_24544 : auxDef_8009) (h_step_46678 : auxDef_11248) (h_step_39977 : auxDef_2413)
    (h_step_7579 : auxDef_4096) (h_step_1210 : auxDef_8668) (h_step_38253 : auxDef_7916) (h_step_41842 : auxDef_8544) (h_step_13411 : auxDef_2641)
    (h_step_38523 : auxDef_9351) (h_step_22875 : auxDef_1329) (h_step_37126 : auxDef_11927) (h_step_12761 : auxDef_7691) (h_step_15404 : auxDef_4084)
    (h_step_7846 : auxDef_3645) (h_step_22408 : auxDef_3960) (h_step_46185 : auxDef_1849) (h_step_3250 : auxDef_5940)
    (h_step_25910 : auxDef_6155) (h_step_23654 : auxDef_11540) (h_step_18462 : auxDef_9946) (h_step_48509 : auxDef_783) (h_step_1240 : auxDef_13622)
    (h_step_21781 : auxDef_4673) (h_step_16045 : auxDef_9515) (h_step_37081 : auxDef_13385) (h_step_53167 : auxDef_14272) (h_step_42791 : AuxNs6715)
    (h_step_24698 : auxDef_7397) (h_step_40786 : auxDef_13238) (h_step_44219 : AuxNs2456) (h_step_22293 : auxDef_9069) (c : AuxNs2638)
    (a : ValuationNormNnrealStruct) (m : AuxNs5595) (aux_sym_7635 : auxDef_107) (aux_sym_4725 : auxDef_483) (aux_sym_5959 : AuxNs5246) (aux_sym_6145 : submoduleLinIndepDef_2)
    (aux_sym_8537 : auxDef_126) (aux_sym_9517 : auxDef_10442) (aux_sym_8646 : AuxNs6662) (aux_sym_8364 : auxDef_13941) (aux_sym_3762 : AuxNs80) (aux_sym_9909 : AuxNs215) : AuxNs20 :=
  have h_step_28297 : finrankSubmoduleLinIndepDef_2 := h_step_36093
  have h_step_34703 : submoduleLinearMapDef_16 := h_step_23745 h_step_28297
  have h_step_53715 : submoduleISupSumDef := h_step_3344
  have h_step_25059 : finrankSubmoduleZmodDef := h_step_50875 h_step_28297
  have h_step_4198 : AuxNs338 := h_step_1669 h_step_28297 h_step_53715 h_step_25059
  have h_step_49069 : AuxNs1888 := h_step_15674 h_step_28297 h_step_4198
  have h_step_12897 : AuxNs96 := h_step_28285
  have h_step_16963 : finsetCardSumDef_23 := h_step_47738
  have h_step_14499 : AuxNs339 := h_step_23589 c
  have h_step_27157 : AuxStruct247 := h_step_16885 c h_step_14499
  have h_step_7477 : auxDef_70 := h_step_795 c h_step_27157
  have h_step_24376 : algHomFinsetSumDef_3 := h_step_51059 c h_step_27157
  have h_step_11562 : AuxNs177 := h_step_18107 h_step_27157 h_step_24376
  have h_step_14211 : auxDef_10500 := h_step_44215 h_step_27157 h_step_24376
  have h_step_1221 : auxDef_3942 := h_step_46691 h_step_27157 h_step_11562 h_step_14211
  have h_step_26668 : auxDef_143 := h_step_34854 h_step_27157 h_step_11562 h_step_14211
  have h_step_19730 : finrankSubmoduleLinIndepDef := h_step_40465 c
  have h_step_10360 : finrankDef_30 := h_step_16667 c h_step_14499 h_step_27157
  have h_step_19584 : auxDef_9791 := h_step_54912 c h_step_14499 h_step_27157 h_step_24376 h_step_19730 h_step_10360
  have h_step_5867 : AuxNs6177 := h_step_1583 h_step_28297 h_step_12897 h_step_1221 h_step_10360 h_step_19584
  have h_step_51949 : AuxNs6470 := h_step_4143 c h_step_19730 h_step_10360
  have h_step_48567 : AuxNs1114 := h_step_39555 c h_step_28297 h_step_27157 h_step_19730 h_step_10360
  have h_step_29676 : AuxNs364 := h_step_12042 h_step_16963 h_step_27157 h_step_7477 h_step_26668 h_step_51949 h_step_48567
  have h_step_3803 : aux_sym_956 := h_step_41223 c h_step_27157
  have h_step_37053 : auxDef_6197 := h_step_24544 c
  have h_step_29753 : auxDef_1432 := h_step_46678 c m.skel h_step_27157
  have h_step_54609 : auxDef_7215 := h_step_39977 c m.skel h_step_14499 h_step_29753
  have aux_sym_9491 : aux_sym_5890 := h_step_7579 c m.skel h_step_3803 h_step_37053
  have h_step_19929 : AuxNs5072 := h_step_1210 m.skel h_step_28297 h_step_34703 h_step_4198 h_step_49069 h_step_10360 h_step_5867 h_step_29753 h_step_54609
    aux_sym_9491
  have h_step_46088 : auxDef_13079 := h_step_38253 m.skel h_step_27157 h_step_3803 h_step_29753
  have h_step_48546 : AuxNs1833 := h_step_41842 m.skel h_step_27157 h_step_7477 h_step_1221 h_step_29753 h_step_46088
  have h_step_38401 : auxDef_4667 := h_step_13411 m.skel h_step_27157 h_step_29676 h_step_29753 h_step_19929 h_step_46088 h_step_48546
  have h_step_14640 : auxDef_104 := h_step_38523 m.skel
  have h_step_54133 : sumDef_238 := h_step_22875 m.skel
  have h_step_26015 : AuxNs94 := h_step_37126 m.skel h_step_29753 h_step_19929 h_step_48546 h_step_38401 h_step_14640 h_step_54133
  have h_step_47302 : auxDef_12746 := h_step_12761 c m
  have h_step_35658 : algHomDef_226 := h_step_15404 a
  have h_step_29183 : AuxNs428 := h_step_7846 c m
  have h_step_36212 : algHomDef_220 := h_step_22408 c m h_step_27157
  have h_step_6949 : algHomDef_116 := h_step_46185 c m aux_sym_5959
  have aux_sym_9319 : auxDef_10955 := h_step_3250 a m aux_sym_5959 h_step_6949
  have h_step_9406 : algHomDef_58 := h_step_25910 m aux_sym_7635 h_step_35658 h_step_36212
  have h_step_1835 : cardSumDef_11 := h_step_23654 h_step_28297 h_step_35658 h_step_6949 aux_sym_9319
  have h_step_54822 : cardSumDef_6 := h_step_18462 a m aux_sym_4725 aux_sym_8364 h_step_54609 h_step_19929 h_step_26015 h_step_47302 h_step_35658 h_step_29183 h_step_9406 h_step_1835
  have h_step_25194 : auxDef_2763 := h_step_48509 c a aux_sym_6145
  have h_step_42689 : AuxNs319 := h_step_1240 a aux_sym_6145
  have h_step_39073 : auxDef_852 := h_step_21781 c a
  have aux_sym_2619 : AuxNs5398 := h_step_16045 c
  have h_step_5068 : derivationAlgHomDef_28 := h_step_37081 c a aux_sym_2619
  have h_step_25213 : AuxNs1001 := h_step_53167 a aux_sym_8537 aux_sym_9517 aux_sym_8646 h_step_5068
  have h_step_41631 : aux_sym_1891 := h_step_42791 c aux_sym_8537 aux_sym_2619
  have h_step_9439 : AuxNs5165 := h_step_24698 a aux_sym_2619 h_step_5068 h_step_25213 h_step_41631
  have h_step_26004 : auxDef_11984 := h_step_40786 a h_step_54822 h_step_25194 h_step_42689 h_step_5068 h_step_25213 h_step_9439
  have h_step_34276 : auxDef_277 := h_step_44219 a
  h_step_22293 a aux_sym_6145 aux_sym_8364 aux_sym_3762 aux_sym_9909 h_step_39073 h_step_25213 h_step_41631 h_step_26004 h_step_34276

end aux_sym_5167.AuxNs6291.AuxNs3879
