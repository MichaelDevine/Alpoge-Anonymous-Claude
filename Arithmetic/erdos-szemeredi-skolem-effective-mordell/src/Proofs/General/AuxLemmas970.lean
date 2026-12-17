module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix18
public import Proofs.NumberField.NumberFieldPolyMatrixLe7
public import Proofs.NumberField.NumberFieldDerivationMvpoly48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255

private theorem aux_lem_8165 : auxDef_1164 := by
  intro h_step_1346 h_step_25498 h_step_55588 hV _ G G' h_step_51950 h_step_10557 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  obtain ⟨S, hcard, h_step_54327, hint⟩ :=
    h_step_25498 hV (h_step_1346 hV) G G' h_step_51950 h_step_10557 F K 𝓑 P₀ y g H q hS hPl hN
  refine ⟨S, hcard, h_step_54327, fun w L hw h_step_24194 hL e he D β hD => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hint w hw h_step_24194
  exact h_step_55588 F K 𝓑 y H q P z w L hPl hN hE hw hL h1 h2 h3 h4 e he D β hD

theorem aux_lem_9782 : auxDef_577 :=
  aux_lem_8165 aux_lem_8035 aux_lem_29464
    aux_lem_7218

end AuxNs3019.AuxNs6255
