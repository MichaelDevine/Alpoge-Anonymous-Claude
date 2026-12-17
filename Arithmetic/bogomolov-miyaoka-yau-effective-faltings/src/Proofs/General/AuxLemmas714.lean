import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs

namespace aux_sym_5167.AuxNs6291.aux_sym_141

theorem aux_lem_324 (h1 : auxDef_1400) (h2 : auxDef_4736) (h3 : auxDef_4852) (h4 : auxDef_10534) (h5 : auxDef_11362) (aux_sym_10106 : auxDef_11395)
    (h7 : auxDef_8969) (h_step_21241 : AuxNs2592) (h_step_256 : AuxNs3209) (h_step_42554 : auxDef_7710) (h_step_11541 : auxDef_10416) (h12 : auxDef_5997) (h13 : AuxNs3760)
    (h_step_24143 : auxDef_12652) (h_step_8262 : auxDef_12469) (h_step_17156 : auxDef_4752) (h_step_16774 : auxDef_7387) (h_step_36220 : auxDef_1685) (h_step_9170 : auxDef_13572)
    (h_step_41701 : auxDef_5283) (h21 : auxDef_4740) (h_step_11716 : auxDef_3031) (G : aux_decl_563) : AuxNs3464 :=
  have sk := h2 G.aux_sym_5632 (h1 G.aux_sym_5632)
  have aux_sym_9042 := h4 G
  have aux_sym_3555 := h5 G aux_sym_9042
  have co := h7 G
  have cl := h_step_21241 G co
  have un := h_step_256 G aux_sym_9042 co cl
  have fa := h_step_42554 G aux_sym_9042 co cl un
  have la := h_step_11541 G h3 aux_sym_9042 co fa
  have va := h12 G co la
  have ge := h_step_9170 G sk co cl aux_sym_3555.1 aux_sym_3555.2
  have de := h_step_41701 G sk aux_sym_9042 ge.1 ge.2
  ⟨sk, h3, aux_sym_3555.2, co, fa, h_step_24143 G co la va, h_step_8262 G co cl fa, h_step_16774 G co fa va (h_step_17156 G co fa), h_step_36220 G co cl fa, de,
    h21 G sk aux_sym_9042 (aux_sym_10106 G aux_sym_9042) va (h13 G co cl fa) de, h_step_11716 G.aux_sym_5632, ge.2, aux_sym_9042, aux_sym_3555.1, cl, un, ge.1⟩

end aux_sym_5167.AuxNs6291.aux_sym_141
