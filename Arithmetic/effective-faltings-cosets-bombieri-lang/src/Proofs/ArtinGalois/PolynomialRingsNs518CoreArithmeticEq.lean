module
public import Proofs.WittSubspace.PolynomialRingsNs518WittSubspaceNs1066

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open Module

namespace ArtinGaloisNs2312

theorem core_arithmetic_eq_lem_13210 {F : Type} [Field F] {δ : ℕ} {f : AbelianHeightsNs180 F δ} {B B' : ℕ} (h : f.IsNcardAbsLePred4 B)
    (hB : B ≤ B') : f.IsNcardAbsLePred4 B' :=
  le_trans h (by exact_mod_cast hB)

theorem finrank_le_lem_174 {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) :
    finrank ℚ E ≤ finrank ℚ F := by
  rw [← Module.finrank_mul_finrank ℚ E F]
  exact Nat.le_mul_of_pos_right _ Module.finrank_pos

end ArtinGaloisNs2312

open ArtinGaloisNs2312 in
theorem core_arithmetic_eq_lem_9586 : ArtinGaloisNs2312 := by
  intro h_step_hyp_17296 hMin h_step_hyp_23388 h_step_hyp_56674 h_eq_hyp_3940 h_step_hyp_26684 H δ hδ d
  classical
  let AbelianHeightsNs314 : ℕ → ℕ := fun d' => Classical.choose (H δ hδ d')
  refine ⟨max (2 * δ + 2) ((Finset.range (d + 1)).sup AbelianHeightsNs314), ?_⟩
  intro F _ _ hF f
  by_cases hf : f.IsNcardAbsLePred4 (2 * δ + 2)
  · exact core_arithmetic_eq_lem_13210 hf (le_max_left _ _)
  have hf2 : ¬ f.IsNcardAbsLePred4 2 := fun h => hf (core_arithmetic_eq_lem_13210 h (by omega))
  obtain ⟨g, M, hfg, hg⟩ := hMin F δ f hf2
  rw [← h_step_hyp_17296 F δ f g M _ hfg]
  have hg2 : ¬ g.IsNcardAbsLePred4 (2 * δ + 2) := fun h => hf ((h_step_hyp_17296 F δ f g M _ hfg).1 h)
  set E := IntermediateField.adjoin ℚ {t : F | g.IsAbelianHeightsExistsPred148 ![t, 1]}
  have hsub : ∀ t : F, g.IsAbelianHeightsExistsPred148 ![t, 1] → t ∈ E := fun t ht => IntermediateField.subset_adjoin ℚ _ ht
  obtain ⟨c, hc, h_step_hyp_39136⟩ := h_step_hyp_23388 F E.toSubfield δ g hsub hg2
  obtain ⟨h, hh⟩ := h_step_hyp_56674 F E δ g c hc h_step_hyp_39136
  have hnorm : h.PolynomialRingsNs74 := h_step_hyp_26684 F δ g c h hg hc hh
  have : NumberField E := NumberField.of_intermediateField E
  have h_finrank_lt_hyp_2 : finrank ℚ E ≤ d := hF ▸ finrank_le_lem_174 E
  have h_card_hyp_132 : h.IsNcardAbsLePred4 (AbelianHeightsNs314 (finrank ℚ E)) :=
    Classical.choose_spec (H δ hδ (finrank ℚ E)) E rfl h hnorm
  refine core_arithmetic_eq_lem_13210 (h_eq_hyp_3940 F E δ g h c hc hh hsub _ h_card_hyp_132) ?_
  exact le_trans (Finset.le_sup (f := AbelianHeightsNs314) (Finset.mem_range.2 (by omega))) (le_max_right _ _)

end Arithmetic2.PolynomialRingsNs518
