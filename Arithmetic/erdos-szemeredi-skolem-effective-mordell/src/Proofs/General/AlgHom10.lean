module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace3
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly5

noncomputable section

namespace aux_sym_5167.aux_sym_6953

public theorem aux_lem_31305 :
    auxDef_4931 := by
  intro hE hH L' K' _ _ _ _ δ l hl F O h_step_14422 hfin hδ h_step_52099 h_step_40851 D hDF aux_sym_5417 x hx
  obtain ⟨K₁, _, _, _, _, O₁, D₁, F₁, h_step_26234, h_step_41229, h_step_8302, h_step_20414, h_step_31306, h_step_16270, h_step_9923, h_step_48964⟩ :=
    hE L' K' F O h_step_14422 hfin D hDF aux_sym_5417
  have hmem : ∀ z : K', algebraMap K' K₁ z ∈ O₁ ↔ z ∈ O := by
    intro z; rw [← h_step_26234]; exact Iff.rfl
  have hcast : algebraMap K' K₁ (l : K') = (l : K₁) := map_natCast _ _
  have hl₁ : (l : K₁) ∈ O₁ := hcast ▸ (hmem _).2 h_step_52099
  have hl₁' : (l : K₁)⁻¹ ∉ O₁ := by
    rw [← hcast, ← map_inv₀, hmem]; exact h_step_40851
  have hx₁ : algebraMap K' K₁ x ≠ 0 := (map_ne_zero _).2 hx
  have h := hH L' K₁ δ l hl F₁ O₁ h_step_8302 h_step_20414 h_step_31306 (h_step_16270.trans hδ) hl₁ hl₁' D₁ h_step_9923 h_step_48964
    (algebraMap K' K₁ x) hx₁
  rwa [h_step_41229, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at h

end aux_sym_5167.aux_sym_6953
