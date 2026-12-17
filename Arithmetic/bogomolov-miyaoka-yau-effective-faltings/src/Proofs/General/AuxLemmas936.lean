import Proofs.Valuation.ValuationMatrixDet5

namespace aux_sym_5167.AuxNs6225.Loc

open AuxNs6291

theorem aux_lem_324 (h1 : AuxNs6268) (h2 : AuxNs2237) (h3 : AuxNs5393) (h4 : auxDef_6889) (h5 : AuxNs6117) (aux_sym_10106 : auxDef_4051)
    (h7 : auxDef_10439) (h_step_21241 : auxDef_2147) (h_step_256 : auxDef_7768) (h_step_42554 : auxDef_1940) (h_step_11541 : auxDef_8784) (h12 : auxDef_12967)
    (h13 : auxDef_1206) (h_step_24143 : AuxNs3826) (h_step_8262 : AuxNs3514) (h_step_17156 : auxDef_6191) (h_step_16774 : auxDef_8881) (h_step_36220 : auxDef_5864)
    (h_step_9170 : auxDef_5769) (h_step_41701 : auxDef_7886) (h21 : auxDef_13594) (h_step_11716 : auxDef_8544) (h23 : auxDef_10539)
    (h_step_43846 : auxDef_3710) (h_step_24191 : auxDef_2041) (h_step_27729 : auxDef_9388) (h_step_19903 : auxDef_10074) (h_step_45654 : AuxNs5051) (h_step_47760 : auxDef_4407)
    (h_step_38790 : auxDef_12706) (h31 : auxDef_9737) (h32 : auxDef_8127) (h_step_32283 : auxDef_8581) (aux_sym_4030 : auxDef_11819) (h_step_18467 : auxDef_1471)
    (h_step_48463 : auxDef_792) (h_step_7205 : AuxNs3518) (h_step_53984 : auxDef_4836) (h_step_41027 : auxDef_11896) (h_step_31637 : auxDef_3791)
    (h_step_22870 : AuxNs1395) (h42 : auxDef_2195) (h_step_53731 : auxDef_10020) :
    AuxNs210 → aux_sym_141 := fun T =>
  have h_step_55026 : valuationMatrixDetDef := h1
  have aux_sym_9457 : AuxNs226 := h2 T.val.pole h_step_55026
  have h_step_14146 : valuationSubmoduleLinearMapDef_2 := h3 T.aux_sym_6199.fld_761
  have h_step_854 : valuationMatrixDetDef_5 := h4
  have h_step_5160 : valuationMatrixDetDef_3 := h5 T.aux_sym_6199.fld_761 h_step_14146 h_step_854
  have avoid : auxDef_8943 := aux_sym_10106
  have aux_sym_10588 : AuxNs4600 := h7 T
  have ideal : AuxNs58 := h_step_21241 T
  have mean : AuxNs4953 := h_step_256 T ideal
  have aux_sym_3186 : AuxNs5498 := h_step_42554 T ideal
  have aux_sym_1508 : aux_sym_1806 := h_step_11541 T ideal
  have h_step_30243 : auxDef_8954 := h12 T
  have h_step_17962 : auxDef_4240 := h13 T aux_sym_10588 ideal aux_sym_1508 h_step_30243
  have h_step_44358 : finsetDef_447 := h_step_24143 T
  have h_step_11999 : auxDef_9311 := h_step_8262 T
  have h_step_32389 : auxDef_2127 := h_step_17156 T h_step_44358 h_step_11999
  have aux_sym_10879 : AuxNs4599 := h_step_16774 T h_step_44358 h_step_11999 h_step_32389
  have exact : AuxNs124 := h_step_36220 T aux_sym_10588 ideal mean aux_sym_10879
  have h_step_8577 : auxDef_3324 := h_step_9170 T
  have h_step_24256 : auxDef_13754 := h_step_41701 T.loc.skel
  have h_step_2812 : finsetDef_326 := h21 T h_step_24256
  have short : AuxNs1833 := h_step_11716 T h_step_8577 h_step_2812
  have h_step_26899 : algHomFinsetDef_7 := h23 T ideal mean
  have h_step_454 : finsetDef_60 := h_step_43846 T
  have h_step_44901 : algHomFinsetDef_2 := h_step_24191 T aux_sym_10588 h_step_26899 h_step_454
  have h_step_31178 : auxDef_1427 := h_step_27729 T aux_sym_10588 ideal
  have aux_sym_6634 : auxDef_6577 := h_step_19903 T aux_sym_10588 ideal aux_sym_3186 h_step_31178
  have combine : finsetDef_43 := h_step_45654 T avoid aux_sym_10588 ideal h_step_17962 aux_sym_10879
  have pick : AuxNs1492 := h_step_47760 T aux_sym_10588 h_step_17962 combine
  have solve : auxDef_46 := h_step_38790 T aux_sym_10588 ideal aux_sym_6634
  have aux_sym_6721 : algHomDef_75 := h31 T aux_sym_10588 ideal
  have span : Span := h32 T aux_sym_10588 ideal pick solve aux_sym_6721
  have h_step_9868 : auxDef_2690 := h_step_32283 T aux_sym_10588 ideal mean exact
  have choose : auxDef_204 := aux_sym_4030 T aux_sym_10588 ideal mean aux_sym_10879 h_step_44901
  have aux_sym_10807 : AuxNs5885 := h_step_18467 T aux_sym_10588 short span h_step_9868 choose
  have aux_sym_6019 : auxDef_3221 := h_step_48463 T h_step_14146 aux_sym_10588 mean
  have length : sumDef := h_step_7205 T h_step_55026 aux_sym_10588 mean
  have h_step_15490 : auxDef_9735 := h_step_53984 T
  have h_step_25943 : linearMapExpFinsetDef := h_step_41027 T aux_sym_9457 h_step_5160 aux_sym_6019 h_step_15490
  have scale : AuxStruct286 := h_step_31637 T h_step_15490
  have colon : auxDef_110 := h_step_22870
  have h_step_37481 : linearMapDef_51 := h42 T aux_sym_10879 h_step_15490 h_step_25943
  have h_step_33121 : linearMapDef_30 := h_step_53731 T aux_sym_10588 aux_sym_10807 length h_step_25943 scale colon
  ⟨T.val.aux_sym_5589, h_step_15490, h_step_37481, h_step_33121⟩

end aux_sym_5167.AuxNs6225.Loc
