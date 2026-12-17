module
public import Proofs.NumberField.NumberFieldMvpolyMatrix25

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_21812 : auxDef_6929 := by
  intro h_step_47261 g
  refine ⟨2, two_pos, fun M hM aux_sym_2643 τ hτ h_step_49823 => ?_⟩
  obtain ⟨c', -, hc'⟩ :=
    h_step_47261 g 2 M τ (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) le_rfl hM aux_sym_2643 hτ
  exact hc' (congrFun h_step_49823 c')

end aux_sym_5167.aux_sym_6953
