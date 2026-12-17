import Proofs.Valuation.ValuationMatrixDet

namespace aux_sym_5167.AuxNs6291.AuxNs6143

theorem aux_lem_324 (h1 : auxDef_3126) (h2 : auxDef_4614) (h3 : auxDef_5622) (h4 : auxDef_3645) (h5 : auxDef_10226) (aux_sym_10106 : auxDef_2981)
    (h7 : auxDef_6800) (h_step_21241 : auxDef_12671) (h_step_256 : auxDef_7848) (h_step_42554 : auxDef_11298) (h_step_11541 : auxDef_1850) (h12 : auxDef_869)
    (h13 : AuxNs4548) (h_step_24143 : auxDef_12754) (h_step_8262 : auxDef_2865) (h_step_17156 : auxDef_1279) (h_step_16774 : auxDef_732) (h_step_36220 : auxDef_3941)
    (h_step_9170 : auxDef_13435) (h_step_41701 : auxDef_603) (h21 : auxDef_4470) (G : aux_decl_563) (K : AuxNs3464) :
    aux_decl_748 ∧ (auxDef_4424 → submoduleLinIndepDef_2) :=
  have ev := h1 G.aux_sym_5632
  have aux_sym_8265 := h2 G.aux_sym_5632 K.skel ev
  have rr := h3 G.aux_sym_5632 K.skel aux_sym_8265
  have re := h4 G K
  have aux_sym_8744 := h7 G K
  have cn := h_step_21241 G K aux_sym_8744
  have aux_sym_6762 := h_step_42554 G K re cn (h_step_256 G K aux_sym_8744) rr
  have mv := h12 G.aux_sym_5632
  ⟨⟨aux_sym_6762.1, rr, aux_sym_6762.2, h_step_11541 G K aux_sym_8744 cn, ev, aux_sym_8265, re, aux_sym_10106 G K aux_sym_8265 re (h5 G K), aux_sym_8744, cn, mv⟩, fun N =>
    have nu := h_step_16774 G K N cn
    have hb := h_step_9170 G mv (h13 G.fld_761) nu h_step_36220
    h21 G mv (h13 G.fld_761) (h_step_17156 G K N cn (h_step_24143 G.aux_sym_5632) (h_step_8262 G K.gaussSum)) nu h_step_36220 hb (h_step_41701 G mv nu hb)⟩

end aux_sym_5167.AuxNs6291.AuxNs6143
