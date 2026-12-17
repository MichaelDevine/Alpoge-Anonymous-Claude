module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_8593 (h_step_20385 : complexNormExpDef_2) (h_step_14236 : AuxNs2166) (h_step_44589 : measurableComplexDef)
    (h_step_13558 : auxDef_9873) (h_step_18444 : auxDef_7639) : complexDef_505 :=
  h_step_18444 h_step_20385 h_step_14236 h_step_44589 h_step_13558

theorem aux_lem_6538 (h_step_33546 : complexDef_469) (h_step_20385 : complexNormExpDef_2)
    (h_step_14236 : AuxNs2166) (h_step_44589 : measurableComplexDef) (h_step_13558 : auxDef_9873) (h_step_18444 : auxDef_7639)
    (hInv : complexNormExpDef_16) (h_step_7441 : auxDef_12571) : complexNormExpDef_8 :=
  h_step_7441 h_step_33546 (aux_lem_8593 h_step_20385 h_step_14236 h_step_44589 h_step_13558 h_step_18444) hInv

theorem aux_lem_27898 (h_step_33546 : complexDef_469) (hDiv : AuxNs6130)
    (h_step_41315 : auxDef_6002) : complexNormDef_23 :=
  h_step_41315 h_step_33546 hDiv

theorem aux_lem_12275 (h_step_33546 : complexDef_469) (h_step_20385 : complexNormExpDef_2) (h_step_14236 : AuxNs2166)
    (h_step_44589 : measurableComplexDef) (h_step_13558 : auxDef_9873) (h_step_18444 : auxDef_7639) (hInv : complexNormExpDef_16)
    (h_step_7441 : auxDef_12571) (h_step_34067 : complexDerivNormDef_20) (hDiv : AuxNs6130)
    (h_step_41315 : auxDef_6002) (h_step_6354 : auxDef_8408) : complexDerivNormDef_3 :=
  h_step_6354 (aux_lem_6538 h_step_33546 h_step_20385 h_step_14236 h_step_44589 h_step_13558 h_step_18444 hInv h_step_7441) h_step_34067
    (aux_lem_27898 h_step_33546 hDiv h_step_41315)

theorem aux_lem_25331 (h_step_33546 : complexDef_469) (h_step_35275 : AuxNs1700)
    (h_step_8240 : auxDef_13437) : weierstrassPrimeComplexDef_2 :=
  h_step_8240 h_step_33546 h_step_35275

theorem aux_lem_2472 (hMin : weierstrassDef_67) (h_step_53029 : tendstoNhdsFilterDef_2) (h_step_41842 : auxDef_2238) :
    weierstrassComplexLogDef_3 :=
  h_step_41842 hMin h_step_53029

theorem aux_lem_10162 (hMin : weierstrassDef_67) (h_step_53029 : tendstoNhdsFilterDef_2)
    (h_step_41842 : auxDef_2238) (h_step_10732 : auxDef_3177) (h_step_35765 : auxDef_12976)
    (h_step_47775 : matrixDetSumDef) (h_step_3579 : auxDef_5591) : weierstrassLinIndepComplexDef :=
  h_step_3579 (aux_lem_2472 hMin h_step_53029 h_step_41842) h_step_10732 h_step_35765 h_step_47775

theorem aux_lem_24673 (h_step_56114 : AuxNs1978) (h_step_26759 : AuxNs4869)
    (h_step_22239 : weierstrassPrimeDef_13) (h_step_38537 : weierstrassDef_51) (h_step_37329 : weierstrassComplexLogDef_5) (h_step_33546 : complexDef_469)
    (h_step_35275 : AuxNs1700) (h_step_53477 : auxDef_13437) (h_step_20964 : primeLogDef_2)
    (h_step_20385 : complexNormExpDef_2) (h_step_14236 : AuxNs2166) (h_step_44589 : measurableComplexDef) (h_step_13558 : auxDef_9873)
    (h_step_18444 : auxDef_7639) (hInv : complexNormExpDef_16) (h_step_7441 : auxDef_12571)
    (h_step_34067 : complexDerivNormDef_20) (hDiv : AuxNs6130) (h_step_41315 : auxDef_6002)
    (h_step_6354 : auxDef_8408) (h_step_36192 : weierstrassComplexNormDef_8) (h_step_46287 : auxDef_5798) :
    weierstrassPrimeComplexDef :=
  h_step_46287 h_step_56114 h_step_26759 h_step_22239 h_step_38537 h_step_37329 (aux_lem_25331 h_step_33546 h_step_35275 h_step_53477) h_step_20964
    (aux_lem_12275 h_step_33546 h_step_20385 h_step_14236 h_step_44589 h_step_13558 h_step_18444 hInv h_step_7441 h_step_34067 hDiv h_step_41315 h_step_6354) h_step_36192

theorem aux_lem_7126 (h_step_56114 : AuxNs1978) (h_step_26759 : AuxNs4869)
    (h_step_38537 : weierstrassDef_51) (h_step_33546 : complexDef_469) (h_step_20385 : complexNormExpDef_2) (h_step_14236 : AuxNs2166)
    (h_step_44589 : measurableComplexDef) (h_step_13558 : auxDef_9873) (h_step_18444 : auxDef_7639) (hInv : complexNormExpDef_16)
    (h_step_7441 : auxDef_12571) (h_step_34067 : complexDerivNormDef_20) (hDiv : AuxNs6130)
    (h_step_41315 : auxDef_6002) (h_step_6354 : auxDef_8408) (h_step_36192 : weierstrassComplexNormDef_8)
    (hMin : weierstrassDef_67) (h_step_53029 : tendstoNhdsFilterDef_2) (h_step_41842 : auxDef_2238)
    (h_step_48679 : finsetCardDef_36) (h_step_10732 : auxDef_3177) (h_step_35765 : auxDef_12976)
    (h_step_47775 : matrixDetSumDef) (h_step_3579 : auxDef_5591) (h_step_48398 : auxDef_1347) : weierstrassLinIndepComplexDef_5 :=
  h_step_48398 h_step_56114 h_step_26759 h_step_38537
    (aux_lem_12275 h_step_33546 h_step_20385 h_step_14236 h_step_44589 h_step_13558 h_step_18444 hInv h_step_7441 h_step_34067 hDiv h_step_41315 h_step_6354) h_step_36192
    (aux_lem_2472 hMin h_step_53029 h_step_41842) h_step_48679
    (aux_lem_10162 hMin h_step_53029 h_step_41842 h_step_10732 h_step_35765 h_step_47775 h_step_3579)

theorem aux_lem_30503 (h_step_56114 : AuxNs1978) (h_step_26759 : AuxNs4869)
    (h_step_38537 : weierstrassDef_51) (h_step_33546 : complexDef_469) (h_step_20385 : complexNormExpDef_2) (h_step_14236 : AuxNs2166)
    (h_step_44589 : measurableComplexDef) (h_step_13558 : auxDef_9873) (h_step_18444 : auxDef_7639) (hInv : complexNormExpDef_16)
    (h_step_7441 : auxDef_12571) (h_step_34067 : complexDerivNormDef_20) (hDiv : AuxNs6130)
    (h_step_41315 : auxDef_6002) (h_step_6354 : auxDef_8408) (h_step_36192 : weierstrassComplexNormDef_8)
    (hMin : weierstrassDef_67) (h_step_53029 : tendstoNhdsFilterDef_2) (h_step_41842 : auxDef_2238)
    (h_step_48679 : finsetCardDef_36) (h_step_10732 : auxDef_3177) (h_step_35765 : auxDef_12976)
    (h_step_47775 : matrixDetSumDef) (h_step_3579 : auxDef_5591) (h_step_48398 : auxDef_1347)
    (h_step_5197 : weierstrassDef_37) (h_step_17875 : auxDef_11850) : weierstrassSubmoduleLinIndepDef :=
  h_step_17875
    (aux_lem_7126 h_step_56114 h_step_26759 h_step_38537 h_step_33546 h_step_20385 h_step_14236 h_step_44589 h_step_13558 h_step_18444 hInv h_step_7441 h_step_34067 hDiv
      h_step_41315 h_step_6354 h_step_36192 hMin h_step_53029 h_step_41842 h_step_48679 h_step_10732 h_step_35765 h_step_47775 h_step_3579 h_step_48398)
    h_step_5197 (aux_lem_2472 hMin h_step_53029 h_step_41842) h_step_10732 h_step_35765 h_step_47775

theorem aux_lem_28466 (h_step_56114 : AuxNs1978) (h_step_26759 : AuxNs4869)
    (h_step_22239 : weierstrassPrimeDef_13) (h_step_38537 : weierstrassDef_51) (h_step_37329 : weierstrassComplexLogDef_5) (h_step_33546 : complexDef_469)
    (h_step_35275 : AuxNs1700) (h_step_53477 : auxDef_13437) (h_step_20964 : primeLogDef_2)
    (h_step_20385 : complexNormExpDef_2) (h_step_14236 : AuxNs2166) (h_step_44589 : measurableComplexDef) (h_step_13558 : auxDef_9873)
    (h_step_18444 : auxDef_7639) (hInv : complexNormExpDef_16) (h_step_7441 : auxDef_12571)
    (h_step_34067 : complexDerivNormDef_20) (hDiv : AuxNs6130) (h_step_41315 : auxDef_6002)
    (h_step_6354 : auxDef_8408) (h_step_46287 : auxDef_5798) (hMin : weierstrassDef_67)
    (h_step_53029 : tendstoNhdsFilterDef_2) (h_step_41842 : auxDef_2238) (h_step_10732 : auxDef_3177) (h_step_47775 : matrixDetSumDef)
    (h_step_3579 : auxDef_5591) (h_step_48398 : auxDef_1347) (h_step_5197 : weierstrassDef_37)
    (h_step_17875 : auxDef_11850) (h_step_36192 : aux_decl_844 → weierstrassComplexNormDef_8) (h_step_35765 : aux_decl_844 → auxDef_12976)
    (h_step_48679 : aux_decl_844 → finsetCardDef_36) : auxDef_10935 := fun habc ↦
  ⟨aux_lem_7126 h_step_56114 h_step_26759 h_step_38537 h_step_33546 h_step_20385 h_step_14236 h_step_44589 h_step_13558 h_step_18444 hInv h_step_7441 h_step_34067 hDiv
      h_step_41315 h_step_6354 (h_step_36192 habc) hMin h_step_53029 h_step_41842 (h_step_48679 habc) h_step_10732 (h_step_35765 habc) h_step_47775 h_step_3579 h_step_48398,
    aux_lem_24673 h_step_56114 h_step_26759 h_step_22239 h_step_38537 h_step_37329 h_step_33546 h_step_35275 h_step_53477 h_step_20964 h_step_20385 h_step_14236
      h_step_44589 h_step_13558 h_step_18444 hInv h_step_7441 h_step_34067 hDiv h_step_41315 h_step_6354 (h_step_36192 habc) h_step_46287,
    aux_lem_30503 h_step_56114 h_step_26759 h_step_38537 h_step_33546 h_step_20385 h_step_14236 h_step_44589 h_step_13558 h_step_18444 hInv h_step_7441 h_step_34067
      hDiv h_step_41315 h_step_6354 (h_step_36192 habc) hMin h_step_53029 h_step_41842 (h_step_48679 habc) h_step_10732 (h_step_35765 habc) h_step_47775 h_step_3579 h_step_48398
      h_step_5197 h_step_17875,
    aux_lem_10162 hMin h_step_53029 h_step_41842 h_step_10732 (h_step_35765 habc) h_step_47775 h_step_3579⟩

theorem aux_lem_11943 (h_step_56114 : AuxNs1978) (h_step_26759 : AuxNs4869)
    (h_step_33546 : complexDef_469) (h_step_20385 : complexNormExpDef_2) (h_step_14236 : AuxNs2166) (h_step_44589 : measurableComplexDef)
    (h_step_13558 : auxDef_9873) (h_step_18444 : auxDef_7639) (hInv : complexNormExpDef_16)
    (h_step_7441 : auxDef_12571) (h_step_34067 : complexDerivNormDef_20) (hDiv : AuxNs6130)
    (h_step_41315 : auxDef_6002) (h_step_6354 : auxDef_8408) (h_step_5197 : weierstrassDef_37)
    (h_step_49260 : weierstrassComplexNormDef_2) (h_step_15592 : auxDef_12888) : weierstrassComplexDerivDef_2 :=
  h_step_15592 h_step_56114 h_step_26759
    (aux_lem_12275 h_step_33546 h_step_20385 h_step_14236 h_step_44589 h_step_13558 h_step_18444 hInv h_step_7441 h_step_34067 hDiv h_step_41315 h_step_6354) h_step_5197
    h_step_49260

theorem aux_lem_25971 (hMin : weierstrassDef_67) (h_step_53029 : tendstoNhdsFilterDef_2)
    (h_step_41842 : auxDef_2238) (h_step_10732 : auxDef_3177) (h_step_35765 : auxDef_12976)
    (h_step_47775 : matrixDetSumDef) (h_step_17875 : auxDef_1067) : weierstrassSubmoduleLinIndepDef_3 :=
  h_step_17875 (aux_lem_2472 hMin h_step_53029 h_step_41842) h_step_10732 h_step_35765 h_step_47775

end AuxNs3019
