import Proofs.WittSubspace.PolynomialRingsNs1542WittSubspaceEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open AbcStatement (ht)
open Fintype (card)

theorem polynomial_rings_eq_lem_2932 : IsMvpolyPolyExistsPred202 := by
  intro hS F γ σ ι κ _ _ _ _ _ _ _ s r n M 𝒮 ρ c Y hι hY hW h_exists_hyp_20
  obtain ⟨E, _, _, _, y, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622, hy⟩ := hS γ ι κ F M M Y c hι hY h_exists_hyp_20
  obtain ⟨z, q, t₀, h_step_hyp_47282, hw, hz, hq⟩ := hW E (algebraMap F E ∘ c) y hy
  classical
  refine ⟨E, inferInstance, inferInstance, inferInstance, Finset.univ.image y, z, q, t₀, h_step_hyp_47282, hw, IsPolyCoeffNatDegLePred6,
    Finset.card_image_le.trans (by simpa using hι), ?_, ?_, ?_⟩
  · simpa using h_eq_hyp_7622
  · intro b k
    obtain ⟨l, hl⟩ := hz b k
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hl⟩
  · intro b I l k α
    simpa using hq b I l k α

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
