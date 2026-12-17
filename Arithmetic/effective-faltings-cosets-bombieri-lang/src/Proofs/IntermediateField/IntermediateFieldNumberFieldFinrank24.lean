module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace18

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open Module

namespace AuxNs5061

theorem aux_lem_17095 {F : Type} [Field F] {δ : ℕ} {f : AuxNs2124 F δ} {B B' : ℕ} (h : f.auxDef_2468 B)
    (hB : B ≤ B') : f.auxDef_2468 B' :=
  le_trans h (by exact_mod_cast hB)

theorem finrank_le_of_intermediate_field_number_field_lem_2 {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) :
    finrank ℚ E ≤ finrank ℚ F := by
  rw [← Module.finrank_mul_finrank ℚ E F]
  exact Nat.le_mul_of_pos_right _ Module.finrank_pos

end AuxNs5061

open AuxNs5061 in
theorem aux_lem_12396 : AuxNs5061 := by
  intro h_step_15261 hMin h_step_20703 h_step_50180 h_step_22293 h_step_23609 H δ hδ d
  classical
  let aux_sym_5701 : ℕ → ℕ := fun d' => Classical.choose (H δ hδ d')
  refine ⟨max (2 * δ + 2) ((Finset.range (d + 1)).sup aux_sym_5701), ?_⟩
  intro F _ _ hF f
  by_cases hf : f.auxDef_2468 (2 * δ + 2)
  · exact aux_lem_17095 hf (le_max_left _ _)
  have hf2 : ¬ f.auxDef_2468 2 := fun h => hf (aux_lem_17095 h (by omega))
  obtain ⟨g, M, hfg, hg⟩ := hMin F δ f hf2
  rw [← h_step_15261 F δ f g M _ hfg]
  have hg2 : ¬ g.auxDef_2468 (2 * δ + 2) := fun h => hf ((h_step_15261 F δ f g M _ hfg).1 h)
  set E := IntermediateField.adjoin ℚ {t : F | g.auxDef_7416 ![t, 1]}
  have hsub : ∀ t : F, g.auxDef_7416 ![t, 1] → t ∈ E := fun t ht => IntermediateField.subset_adjoin ℚ _ ht
  obtain ⟨c, hc, h_step_34580⟩ := h_step_20703 F E.toSubfield δ g hsub hg2
  obtain ⟨h, hh⟩ := h_step_50180 F E δ g c hc h_step_34580
  have hnorm : h.AuxNs285 := h_step_23609 F δ g c h hg hc hh
  have : NumberField E := NumberField.of_intermediateField E
  have h_step_9963 : finrank ℚ E ≤ d := hF ▸ finrank_le_of_intermediate_field_number_field_lem_2 E
  have h_step_40890 : h.auxDef_2468 (aux_sym_5701 (finrank ℚ E)) :=
    Classical.choose_spec (H δ hδ (finrank ℚ E)) E rfl h hnorm
  refine aux_lem_17095 (h_step_22293 F E δ g h c hc hh hsub _ h_step_40890) ?_
  exact le_trans (Finset.le_sup (f := aux_sym_5701) (Finset.mem_range.2 (by omega))) (le_max_right _ _)

end aux_sym_5167.AuxNs1607
