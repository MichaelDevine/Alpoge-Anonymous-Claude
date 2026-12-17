import Proofs.IntermediateField.IntermediateFieldValuationMatrix4

namespace aux_sym_5167.AuxNs6225.Inter

theorem aux_lem_324
    (aux_sym_9695 : auxDef_14060) (aux_sym_9107 : auxDef_8582) (aux_sym_2380 : auxDef_1464) (aux_sym_10474 : auxDef_6575) (aux_sym_2233 : auxDef_4520)
    (aux_sym_6725 : auxDef_5064) (aux_sym_6120 : auxDef_2478) (aux_sym_7028 : auxDef_3180) (aux_sym_8624 : auxDef_3454) (aux_sym_3784 : auxDef_4407)
    (aux_sym_10682 : auxDef_4669) (aux_sym_6419 : auxDef_5194) (aux_sym_9882 : auxDef_11919) (aux_sym_746 : auxDef_733) (aux_sym_10688 : auxDef_13507)
    (aux_sym_9423 : auxDef_9646) (aux_sym_9109 : auxDef_9046) (aux_sym_3126 : auxDef_2368) (aux_sym_7627 : auxDef_10374) (aux_sym_2082 : auxDef_13560)
    (aux_sym_1702 : auxDef_4385) (aux_sym_9601 : auxDef_871) (aux_sym_1267 : auxDef_891) (aux_sym_10841 : auxDef_2450) :
    AuxStruct41 → AuxStruct222 → linearMapDef_73 := by
  intro k l
  have aux_sym_10797 : AuxStruct302 := aux_sym_9695 k
  have h_step_20206 : finsetDef_434 := aux_sym_9107 k l aux_sym_10797
  have h_step_1533 : auxDef_4656 := aux_sym_2380 k l h_step_20206
  have h_step_31026 : auxDef_12124 := aux_sym_10474 k l aux_sym_10797 h_step_20206 h_step_1533
  have aux_sym_6968 : aux_sym_183 := aux_sym_2233 k l h_step_20206 h_step_1533 h_step_31026
  have h_step_28853 : AuxNs323 := aux_sym_6725 k
  have h_step_14873 : AuxNs3766 := aux_sym_6120 k l h_step_28853
  have h_step_3698 : AuxNs5641 := aux_sym_7028 k l aux_sym_10797 h_step_20206 h_step_1533 h_step_14873
  have h_step_37676 : AuxNs305 := aux_sym_8624 k aux_sym_10797 aux_sym_6968 h_step_3698
  have h_step_53140 : AuxNs1492 := aux_sym_3784
  have h_step_23435 : AuxNs1889 := aux_sym_10682 k l aux_sym_10797 h_step_20206
  have h_step_13343 : AuxNs143 := aux_sym_6419 k aux_sym_10797 h_step_53140 h_step_23435
  have h_step_29027 : Indep := aux_sym_9882 k aux_sym_10797 h_step_31026 aux_sym_6968 h_step_37676 h_step_53140 h_step_23435
  have h_step_1913 : finsetFinsuppSumDef_2 := aux_sym_746 k aux_sym_10797 h_step_31026 aux_sym_6968
  have h_step_7212 : aux_sym_116 := aux_sym_10688 k aux_sym_10797 h_step_31026 aux_sym_6968 h_step_23435 h_step_13343 h_step_29027 h_step_1913
  have h_step_23015 : ringHomDef_119 := aux_sym_9423
  have h_step_27599 : AuxNs289 := aux_sym_9109 k aux_sym_10797 h_step_23015
  have h_step_1903 : AuxNs404 := aux_sym_3126 k
  have h_step_33253 : AuxNs9 := aux_sym_7627 aux_sym_10797 h_step_53140 h_step_23435 h_step_29027 h_step_27599 h_step_1903
  have h_step_16074 : prodDef_35 := aux_sym_2082
  have h_step_46445 : auxDef_9018 := aux_sym_1702 h_step_53140 h_step_23435 h_step_29027 h_step_1903
  have h_step_1459 : finrankAlgHomDef_6 := aux_sym_9601 k l aux_sym_10797 h_step_53140 h_step_23435
  have h_step_49117 : algHomDef_99 := aux_sym_1267 k l aux_sym_10797 h_step_37676 h_step_53140 h_step_23435 h_step_23015 h_step_27599 h_step_1903 h_step_16074 h_step_46445 h_step_1459
  have h_step_38974 : AuxNs5183 := aux_sym_10841 k aux_sym_10797 aux_sym_6968 h_step_53140 h_step_23435 h_step_7212 h_step_1903 h_step_46445 h_step_1459 h_step_49117
  intro L Ω K _ _ _ _ _ t x ht hx
  choose r hr using h_step_33253 L Ω K t x ht hx
  refine ⟨Finsupp.linearCombination ℚ fun T' => Finsupp.linearCombination ℚ (r T'), h_step_38974 L Ω K t x ht hx _ ?_⟩
  intro T' T
  simpa using hr T' T

end aux_sym_5167.AuxNs6225.Inter
