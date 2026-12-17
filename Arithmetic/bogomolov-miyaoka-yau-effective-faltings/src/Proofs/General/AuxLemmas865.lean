import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6

namespace aux_sym_5167.AuxNs6291.AuxNs2339

theorem aux_lem_324 (h1 : AuxNs5005) (h2 : auxDef_2761) (h3 : auxDef_13674) (h4 : auxDef_403) (h5 : auxDef_11531) (aux_sym_10106 : AuxNs3396)
    (h7 : auxDef_10825) (h_step_21241 : auxDef_10875) (h_step_256 : auxDef_8219) (h_step_42554 : auxDef_6875) (h_step_11541 : auxDef_4528) (h12 : auxDef_7026)
    (h13 : auxDef_11571) (h_step_24143 : auxDef_13319) (h_step_8262 : auxDef_1859) (h_step_17156 : auxDef_9157) (h_step_16774 : auxDef_9627) (h_step_36220 : auxDef_2376)
    (h_step_9170 : auxDef_3597) (h_step_41701 : auxDef_2465) (h21 : auxDef_12088) (h_step_11716 : auxDef_11280) (h23 : auxDef_1907) (h_step_43846 : auxDef_13622)
    (h_step_24191 : auxDef_5124) (h_step_27729 : auxDef_8566) (h_step_19903 : auxDef_2797) (h_step_45654 : auxDef_9069) (h_step_47760 : auxDef_11367) (h_step_38790 : auxDef_6325)
    (h31 : AuxNs6145) (h32 : auxDef_12409) (h_step_32283 : auxDef_3443) (aux_sym_4030 : auxDef_3209) (h_step_18467 : auxDef_9405) (h_step_48463 : auxDef_13124)
    (h_step_7205 : auxDef_2160) (G : aux_decl_563) (K : AuxNs3464) (W : aux_decl_748) :
    AuxNs5595 ∧ auxDef_8276 ∧ (auxDef_107 → auxDef_4424 → auxDef_483) :=
  have aux_sym_3644 := h1 G K W
  have ac := h5 G K (h2 G K) (h4 G K aux_sym_3644 (h3 G K W))
  have aux_sym_3 := h7 G K aux_sym_3644
  have ins := h_step_17156 (h_step_21241 G K (aux_sym_10106 G.aux_sym_5632) aux_sym_3) h12 aux_sym_4030 (h13 G K aux_sym_3 (h_step_11541 G K (h_step_42554 G K))) (h_step_24143 G K (h_step_256 G K aux_sym_3))
    (h_step_8262 G K)
  have re := h_step_16774 K.skel
  have st := h_step_36220 G K
  have ta := h_step_9170 G K W
  have aux_sym_8177 := h_step_43846 G K (h_step_11716 G K ta (h21 G K W st (h_step_41701 G K ta))) (h23 K.skel) (h_step_48463 G K st (h_step_18467 G K))
  have ha := h_step_24191 G K
  have aux_sym_4960 := h_step_27729 G K ac aux_sym_3 ha
  have aux_sym_6589 := h_step_19903 ins ha aux_sym_4960
  ⟨⟨K.skel, K.gaussSum, K.vertex, K.coord, K.factor, K.split, K.inside, K.middle, K.aux_sym_766, K.degree, K.fill,
    K.move, ac, K.fld_450, W.aux_sym_1139, W.chains⟩, h_step_32283 G K W (h32 G K aux_sym_3 ins re aux_sym_8177),
    fun c n => h31 K n re aux_sym_6589 (h_step_47760 K c aux_sym_8177 aux_sym_4960) (h_step_38790 K c re aux_sym_8177 aux_sym_4960 aux_sym_6589 (h_step_45654 K.skel) (h_step_7205 K.skel))⟩

end aux_sym_5167.AuxNs6291.AuxNs2339
