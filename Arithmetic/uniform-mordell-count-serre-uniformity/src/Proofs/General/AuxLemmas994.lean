module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly65

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420

theorem aux_lem_17228 : auxDef_5164 := by
  intro h_step_53000 h_step_22293 F K _ _ _ hK t ht Z
  have h_step_31441 : AuxNs3019.AuxNs6255.aux_decl_252 F K = aux_decl_802 F K := rfl
  rw [h_step_31441]
  exact h_step_22293 F K (h_step_53000 F K hK) t _ ht le_rfl Z

end aux_sym_5167.aux_sym_9420
