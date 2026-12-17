import Proofs.General.AuxLemmas296

namespace aux_sym_5167.E.aux_sym_96

theorem aux_lem_23365 (hV : auxDef_14202) (hW : auxDef_8241)
    (h_step_53851 : auxDef_5820)
    (h_step_35646 : auxDef_10297)
    (h_step_16904 : auxDef_3746)
    (h_step_31192 : auxDef_9644)
    (h_step_28101 : auxDef_2993)
    (h_step_9703 : auxDef_4644)
    (h_step_8462 : auxDef_8726)
    (h_step_6670 : auxDef_13643)
    (h_step_16307 : auxDef_12173)
    (h_step_151 : auxDef_3905)
    (h_step_55434 : auxDef_1358)
    (h_step_672 : auxDef_3925)
    (h_step_24505 : auxDef_6383)
    (h_step_50892 : auxDef_383)
    (h_step_51579 : auxDef_13740)
    (h_step_46326 : auxDef_10236)
    (h_step_35288 : auxDef_10353)
    (h_step_3823 : auxDef_9170)
    (h_step_38764 : auxDef_1950)
    (h_step_40750 : auxDef_7470)
    (h_step_40643 : auxDef_12601)
    (h_step_2757 : auxDef_11791)
    (h_step_29854 : auxDef_10342)
    (h_step_15459 : auxDef_13667)
    (h_step_40235 : auxDef_13970)
    (h_step_12949 : auxDef_6444)
    (h_step_5058 : auxDef_6315)
    (h_step_21872 : auxDef_12806)
    (h_step_51825 : auxDef_866)
    (h_step_14725 : auxDef_6901)
    (h_step_17370 : auxDef_2215)
    (h_step_55877 : auxDef_14134)
    (h_step_2304 : auxDef_5606) :
    auxDef_8072 := by
  have h_step_21415 : expSumDef := h_step_53851 hV hW
  have h_step_207 : expDef_3 := h_step_35646 hV hW
  have h_step_25046 : matrixZmodSumDef_4 := h_step_16904 hV hW
  have transfer : AuxNs228 := h_step_31192 hV hW
  have h_step_32335 : AuxNs6418 := h_step_28101 hV hW
  have aux_sym_1452 : zmodDistNnrealDef_2 := h_step_9703 hV hW
  have aux_sym_9755 : nnrealSumDef_15 := h_step_8462 hV hW
  have aux_sym_8057 : AuxNs3095 := h_step_6670 hV hW
  have aux_sym_5332 : AuxNs6491 := h_step_16307 hV hW h_step_32335 aux_sym_8057
  have h_step_28775 : AuxNs4164 := h_step_151 hV hW transfer h_step_32335 aux_sym_8057 aux_sym_5332
  have aux_sym_8747 : auxDef_6257 := h_step_55434 hV hW
  have aux_sym_7457 : auxDef_11776 := h_step_672 hV hW
  have h_step_40970 : distDef_8 := h_step_24505 hV hW
  have h_step_32992 : AuxNs2205 := h_step_50892 hV hW h_step_40970
  have aux_sym_10275 : auxDef_5861 := h_step_51579 hV hW
  have aux_sym_7574 : distDef_13 := h_step_46326 hV hW
  have aux_sym_8955 : distDef_16 := h_step_35288 hV hW
  have h_step_38212 : AuxNs1242 := h_step_3823 hV hW
  have aux_sym_4402 : AuxNs4508 := h_step_38764 hV hW transfer
  have aux_sym_467 : distCardDef_2 := h_step_40750 hV hW transfer
  have h_step_41260 : nnrealDef_62 := h_step_40643 hV hW aux_sym_7457
  have h_step_34497 : nnrealDef_201 := h_step_2757 hV hW
  have h_step_26891 : expNnrealDef_9 := h_step_29854 hV hW
  have h_step_23438 : expNnrealProdDef := h_step_15459 hV hW
  have h_step_48785 : nnrealDef_169 := h_step_40235 hV hW aux_sym_4402
  have h_step_7457 : nnrealDef_25 := h_step_12949 hV hW
  have h_step_1746 : distNnrealCardDef_2 := h_step_5058 hV hW transfer aux_sym_1452 aux_sym_467
  have h_step_38073 : nnrealCardDef := h_step_21872 hV hW aux_sym_1452
  have h_step_4658 : nnrealSumDef_6 := h_step_51825 hV hW
  have aux_sym_1739 : AuxNs1485 := h_step_14725 hV hW
  have h_step_50905 : AuxNs5945 := h_step_17370 hV hW h_step_1746 h_step_38073
  have aux_sym_10050 : auxDef_14129 := h_step_55877 hV hW
  have aux_sym_5445 : nnrealDef_90 := h_step_2304 hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem aux_lem_7711 (hV : auxDef_14202) (hW : auxDef_8241) (hR : auxDef_8072) (h_step_12640 : auxDef_4030)
    (h_step_49160 : auxDef_12096) :
    auxDef_2066 :=
  ⟨h_step_12640 hV hW hR, h_step_49160 hV hW hR⟩

end aux_sym_5167.E.aux_sym_96
