module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation75

@[expose] public section

namespace AuxNs3019.AuxNs6255
open aux_sym_5167.V.aux_sym_7037

theorem aux_lem_20497 : auxDef_13734 := by
  intro h_step_5138 hWr h_step_393 h_step_21670 h_step_46407 h_step_33811 h_step_13235 h_step_41075 h_step_38945 aux_sym_5794 h_step_53547 G G' h_step_51950 h_step_10557
  have hG : aux_sym_8606 G := h_step_51950.1
  have aux_sym_7114 : aux_sym_8606 G^[3] := (h_step_38945 G hG).2.1 2
  have hMod := h_step_33811 h_step_38945 (h_step_393 h_step_5138 hWr) h_step_21670 G^[3] aux_sym_7114 (h_step_46407 h_step_38945 G hG)
  rw [← Function.iterate_mul] at hMod
  exact h_step_41075 h_step_38945 aux_sym_5794 h_step_53547 G G' h_step_51950 h_step_10557 hMod (h_step_13235 h_step_38945 aux_sym_5794 G hG)

end AuxNs3019.AuxNs6255
