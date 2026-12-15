module
public import Proofs.CoreArithmetic.ExplicitInequalitiesArtinGaloisNs2184
public import Proofs.ArtinGalois.PolynomialRingsNs518CoreArithmeticEq

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

open Arithmetic2.PolynomialRingsNs518 Arithmetic2.PolynomialRingsNs518.ArtinGaloisNs2312 Module

namespace ArtinGaloisNs2184

theorem artin_galois_le_lem_1552 (B : ℕ → ℕ → ℕ) (δ d : ℕ) :
    2 * δ + 2 ≤ sumDef_624 B δ d := by
  unfold sumDef_624
  omega

theorem artin_galois_le_lem_3150 (B : ℕ → ℕ → ℕ) {δ d d' : ℕ} (hd : d' ≤ d) :
    B δ d' ≤ sumDef_624 B δ d := by
  unfold sumDef_624
  have : B δ d' ≤ ∑ d'' ∈ Finset.range (d + 1), B δ d'' :=
    Finset.single_le_sum (f := fun d'' => B δ d'') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

end ArtinGaloisNs2184

open ArtinGaloisNs2184 in
theorem artin_galois_eq_lem_8824 : ArtinGaloisNs2184 := by
  intro h_step_hyp_17296 hMin h_step_hyp_23388 h_step_hyp_56674 h_eq_hyp_3940 h_step_hyp_26684 B H δ hδ d F _ _ hF f
  classical
  by_cases hf : f.IsNcardAbsLePred4 (2 * δ + 2)
  · exact core_arithmetic_eq_lem_13210 hf (artin_galois_le_lem_1552 B δ d)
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
  have h_card_hyp_132 : h.IsNcardAbsLePred4 (B δ (finrank ℚ E)) := H δ hδ (finrank ℚ E) E rfl h hnorm
  exact core_arithmetic_eq_lem_13210 (h_eq_hyp_3940 F E δ g h c hc hh hsub _ h_card_hyp_132) (artin_galois_le_lem_3150 B h_finrank_lt_hyp_2)

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
