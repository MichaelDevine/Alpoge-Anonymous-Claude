import Proofs.IntermediateField.IntermediateFieldValuationPoly30

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open AuxNs6291

theorem aux_lem_324 (h1 : auxDef_4262) (h2 : auxDef_1753) (h3 : auxDef_1920) (h4 : auxDef_8127) (h5 : auxDef_12224) (aux_sym_10106 : auxDef_7568)
    (h7 : auxDef_5689) (h_step_21241 : auxDef_7290) (h_step_256 : auxDef_9716) (h_step_42554 : auxDef_9052) (h_step_11541 : auxDef_14046) (h12 : auxDef_14075)
    (h13 : auxDef_12963) (h_step_24143 : auxDef_10767) (h_step_8262 : auxDef_1979) (h_step_17156 : auxDef_13412) (h_step_16774 : auxDef_1221) (h_step_36220 : auxDef_6448)
    (h_step_9170 : auxDef_2929) (h_step_41701 : auxDef_5242) (h21 : auxDef_4231) (h_step_11716 : auxDef_5945) (h23 : AuxNs2592) :
    ValuationNormNnrealStruct → AuxNs6813.valuationAlgHomNnrealDef_20 → Val.AuxNs263 → AuxNs9.AuxNs1230 → AuxNs727.Dual → AuxNs263 := fun a e v p d =>
  have aux_sym_1445 : AuxNs5479 := h1
  have h_step_22094 : auxDef_3405 := h2 aux_sym_1445
  have h_step_38532 : sumDef_73 := h3 aux_sym_1445
  have h_step_23680 : Span := h4 aux_sym_1445
  have h_step_34377 : aux_decl_1014 := h5
  have h_step_7074 : eventuallyFinsetDef := aux_sym_10106
  have h_step_9715 : aux_decl_504 := h7 h_step_7074
  have h_step_816 : aux_decl_838 := h_step_21241 h_step_7074 h_step_9715
  have h_step_27991 : matrixDef_182 := h_step_256 h_step_34377 h_step_9715
  have h_step_23549 : valuationAlgHomNnrealDef_11 := h_step_42554 e v.aux_sym_8326 v.poly
  have h_step_40133 : valuationAlgHomNnrealDef_12 := h_step_11541
  have h_step_9953 : Integral := h12 h_step_23549 h_step_40133
  have bound' : AuxNs203 := h13
  have compare' : AuxNs303 := h_step_24143 h_step_7074 h_step_9953 bound'
  have h_step_39352 : aux_sym_335 := h_step_8262
  have h_step_36536 : AuxNs1028 := h_step_17156 p h_step_7074 compare'
  have h_step_22384 : auxDef_8351 := h_step_16774 p h_step_39352 h_step_36536
  have h_step_32852 : auxDef_5085 := h_step_36220 a h_step_7074
  have sections' : auxDef_208 := h_step_9170 a d h_step_7074 h_step_32852
  have h_step_20558 : finrankEventuallyLogDef := h_step_41701 p
  have aux_sym_870 : AuxNs228 := h21 a h_step_36536 h_step_32852 sections' h_step_20558
  have h_step_20130 : polyFinrankLogDef := h_step_11716 p
  have h_step_7759 : auxDef_132 := h23 p h_step_7074 h_step_22384 h_step_20130
  ⟨aux_sym_1445, h_step_22094, h_step_38532, h_step_23680, h_step_34377, h_step_9715, h_step_816, h_step_27991, h_step_22384, h_step_32852, h_step_20558, aux_sym_870, h_step_7759⟩

end aux_sym_5167.AuxNs6225.aux_sym_170
