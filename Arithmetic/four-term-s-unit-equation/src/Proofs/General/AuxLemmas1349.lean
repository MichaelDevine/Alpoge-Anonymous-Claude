import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

namespace aux_sym_5167.aux_sym_4461
open aux_sym_5167.AuxNs899

def auxDef_13680 : Prop := Choice → auxDef_11888 → auxDef_12683 → auxDef_2509 → auxDef_8920 → AuxNs29 → auxDef_251 → auxDef_9579 → AuxNs23

theorem aux_lem_26931 (r : AuxNs297) (c : auxDef_3769) (t : auxDef_6589) (h1 : AuxStruct28 auxDef_8660) (h2 : AuxStruct28 auxDef_11537) (h3 : auxDef_11888)
    (h4 : auxDef_12683) (h5 : auxDef_2509) (aux_sym_10106 : AuxStruct28 auxDef_9999) (h7 : AuxStruct28 auxDef_5840) (h_step_21241 : AuxStruct28 auxDef_1867) (h_step_256 : AuxStruct28 auxDef_14044)
    (h_step_42554 : AuxStruct28 AuxNs29) (h_step_8262 : auxDef_251) (h_step_11541 : AuxStruct28 auxDef_9579) (h_step_24143 : AuxStruct28 AuxStruct13) (g1 : auxDef_11732) (g2 : auxDef_9979)
    (aux_sym_8244 : auxDef_13680) (aux_sym_10718 : AuxNs1902) (aux_sym_4651 : auxDef_789) : aux_sym_141 :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  aux_sym_4651 aux_sym_10718 (g2 c t h3 h4 h5 e (aux_sym_10106 r c t) (h7 r c t) (h_step_21241 r c t) (h_step_256 r c t))
    (aux_sym_8244 c h3 h4 h5 e (h_step_42554 r c t) h_step_8262 (h_step_11541 r c t)) (h_step_24143 r c t)

end aux_sym_5167.aux_sym_4461
