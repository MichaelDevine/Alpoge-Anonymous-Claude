module
public import Proofs.ArtinGalois.PolynomialRingsNs74PolynomialRingsNs1412

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

theorem core_arithmetic_prop_lem_892 (h_step_hyp_49996 : PolynomialRingsNs1412) (hroots : MvpolyPolyStruct306) (h_mem_hyp_2074 : IsArtinGaloisEqPred1702)
    (htan : IsArtinGaloisEqPred1314) (hint : IsArtinGaloisEqPred1616) : IsPolynomialRingsEqPred894 := by
  intro place core_arithmetic_eq_lem_14346 ext a G G' core_arithmetic_exists_lem_630 IsPolyCoeffNatDegLePred6 γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, mvpoly_poly_submodule_exists_lem_6⟩ := h_mem_hyp_2074 core_arithmetic_eq_lem_14346 h_step_hyp_49996 γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place core_arithmetic_eq_lem_14346 ext h_step_hyp_49996 hroots a G G' core_arithmetic_exists_lem_630 IsPolyCoeffNatDegLePred6 γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, mvpoly_poly_submodule_exists_lem_6, ?_⟩
  intro S' _ _ t' h_step_hyp_49074 _ h_step_hyp_34394 b
  exact ⟨htan core_arithmetic_eq_lem_14346 ext h_step_hyp_49996 hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' h_step_hyp_49074 h_step_hyp_34394,
    fun I y hI core_arithmetic_eq_lem_15176 l => (hq b).2 S' t' h_step_hyp_49074 h_step_hyp_34394 I y hI core_arithmetic_eq_lem_15176 l⟩

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
