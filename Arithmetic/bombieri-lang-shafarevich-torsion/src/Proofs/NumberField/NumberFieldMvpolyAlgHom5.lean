import Proofs.NumberField.NumberFieldPlaceMvpoly33

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_4157 (ht)
open Fintype (card)

theorem aux_lem_13194 : auxDef_9220 := by
  intro hS F γ σ ι κ _ _ _ _ _ _ _ s r n M 𝒮 ρ c Y hι hY hW h_step_2799
  obtain ⟨E, _, _, _, y, aux_sym_8921, h_step_43670, hy⟩ := hS γ ι κ F M M Y c hι hY h_step_2799
  obtain ⟨z, q, t₀, h_step_41793, hw, hz, hq⟩ := hW E (algebraMap F E ∘ c) y hy
  classical
  refine ⟨E, inferInstance, inferInstance, inferInstance, Finset.univ.image y, z, q, t₀, h_step_41793, hw, aux_sym_8921,
    Finset.card_image_le.trans (by simpa using hι), ?_, ?_, ?_⟩
  · simpa using h_step_43670
  · intro b k
    obtain ⟨l, hl⟩ := hz b k
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hl⟩
  · intro b I l k α
    simpa using hq b I l k α

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
