module
public import Proofs.Computability.Computable88
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank24

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607.AuxNs3439

open aux_sym_5167.AuxNs1607 aux_sym_5167.AuxNs1607.AuxNs5061 Module

namespace AuxNs4760

theorem aux_le_lem_4482 (B : ℕ → ℕ → ℕ) (δ d : ℕ) :
    2 * δ + 2 ≤ auxDef_13755 B δ d := by
  unfold auxDef_13755
  omega

theorem aux_le_lem_8978 (B : ℕ → ℕ → ℕ) {δ d d' : ℕ} (hd : d' ≤ d) :
    B δ d' ≤ auxDef_13755 B δ d := by
  unfold auxDef_13755
  have : B δ d' ≤ ∑ d'' ∈ Finset.range (d + 1), B δ d'' :=
    Finset.single_le_sum (f := fun d'' => B δ d'') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

end AuxNs4760

open AuxNs4760 in
theorem aux_lem_27884 : AuxNs4760 := by
  intro h_step_15261 hMin h_step_20703 h_step_50180 h_step_22293 h_step_23609 B H δ hδ d F _ _ hF f
  classical
  by_cases hf : f.auxDef_2468 (2 * δ + 2)
  · exact aux_lem_17095 hf (aux_le_lem_4482 B δ d)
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
  have h_step_40890 : h.auxDef_2468 (B δ (finrank ℚ E)) := H δ hδ (finrank ℚ E) E rfl h hnorm
  exact aux_lem_17095 (h_step_22293 F E δ g h c hc hh hsub _ h_step_40890) (aux_le_lem_8978 B h_step_9963)

end aux_sym_5167.AuxNs1607.AuxNs3439
