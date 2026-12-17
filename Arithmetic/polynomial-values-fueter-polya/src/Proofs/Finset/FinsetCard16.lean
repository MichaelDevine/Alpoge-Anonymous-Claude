import Proofs.General.AuxLemmas296

namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs1242
open aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_lem_7873 : auxDef_9170 := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_step_55255 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at h_step_55255
    obtain ⟨hs, hc⟩ := hM P hP h_step_55255.2
    exact hT P hP h_step_55255.1 _ (hH _ Z E p Y (Φ P) hE hs hc)

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs1242
