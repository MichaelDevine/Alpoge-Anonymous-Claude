import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102

namespace aux_sym_5167.AuxNs6225.AuxNs96

open AuxNs6291

theorem aux_lem_324 (h1 : auxDef_7993) (h2 : AuxNs2438) (h3 : auxDef_11919) (h4 : auxDef_13424) (h5 : auxDef_12225) (aux_sym_10106 : auxDef_5283)
    (h7 : auxDef_360) (h_step_21241 : auxDef_10075) (h_step_256 : auxDef_6494) (h_step_42554 : auxDef_928) (h_step_11541 : auxDef_11395) (h12 : auxDef_11298) (h13 : auxDef_4310)
    (h_step_24143 : auxDef_2391) (h_step_8262 : AuxNs6039) (h_step_17156 : auxDef_12551) (h_step_16774 : auxDef_8092) (h_step_36220 : auxDef_9046) :
    AuxNs2638 → AuxNs6813.algHomDef_105 → Val.AuxNs263 → AuxNs263 := fun c d v =>
  have deriv' : derivationDef_3 := h1 c
  have h_step_26087 : AuxNs100 := h2 c deriv'
  have indep' : Indep := h3 c deriv' h_step_26087
  have h_step_7775 : eventuallyDef_19 := h4 c
  have h_step_17016 : AuxNs1695 := h5
  have aux_sym_6594 : AuxNs273 := aux_sym_10106 c h_step_26087 indep' h_step_7775 h_step_17016
  have h_step_28316 : eventuallyDef_2 := h7 c h_step_7775 aux_sym_6594
  have aux_sym_9854 : AuxNs2209 := h_step_21241 c h_step_7775 h_step_28316
  have h_step_12976 : AuxNs2701 := h_step_256 c d
  have canon' : AuxNs171 := h_step_42554 c deriv' h_step_17016 h_step_12976
  have dim' : AuxNs6677 := h_step_11541 c
  have h_step_28288 : AuxNs5246 := h12 c indep' canon' dim'
  have h_step_2676 : eventuallyDef_17 := h13 c canon'
  have h_step_25828 : auxDef_5037 := h_step_24143 c
  have h_step_22738 : AuxNs1888 := h_step_8262 v.aux_sym_6901 v.traceForm h_step_28288 h_step_2676 h_step_25828
  have product' : AuxNs468 := h_step_17156
  have exists' : Exists := h_step_16774 c product'
  have aux_sym_2684 : AuxNs289 := h_step_36220 c
  ⟨deriv', h_step_26087, aux_sym_6594, aux_sym_9854, canon', dim', h_step_28288, h_step_2676, h_step_25828, h_step_22738, exists', aux_sym_2684⟩

end aux_sym_5167.AuxNs6225.AuxNs96
