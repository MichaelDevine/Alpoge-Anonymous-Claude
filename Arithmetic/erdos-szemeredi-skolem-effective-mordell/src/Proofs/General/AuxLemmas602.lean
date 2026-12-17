module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_10229 : intermediateFieldNumberFieldIdealDef_2 := by
  intro g L K _ _ _ _ m w ℓ h
  unfold AuxNs1953.intermediateFieldNumberFieldIdealDef
  refine le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun w' => le_iInf fun hinj => le_iInf fun hadj =>
    le_iInf fun h_step_25307 => ?_
  obtain ⟨O, h1, h2, h3⟩ := h L' K' w' hinj hadj h_step_25307
  refine le_iSup_of_le O (le_iSup_of_le h1 (le_iSup_of_le h2 ?_))
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h3 t ht)

end aux_sym_5167.aux_sym_6953
