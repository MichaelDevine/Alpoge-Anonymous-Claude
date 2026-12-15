module
public import Proofs.ArtinGalois.LogCotangentArtinGaloisEqPart3
public import Proofs.ArtinGalois.LogCotangentCoreArithmeticNs230

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

theorem polynomial_rings_eq_lem_2408 : IsArtinGaloisEqPred66 := by
  intro hD h_eq_hyp_8192
  refine artin_galois_eq_lem_10242 _ ?_ h_eq_hyp_8192
  intro k _ _ r ι ρ hρ ω G hS h_step_hyp_9172 hΛ E K _ _ _ _ _ _ _ o ξ hIn hadj Γ hΓ h_cont_eq_hyp
  haveI : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  obtain ⟨F, hF, h_mem_hyp_4018⟩ := artin_galois_eq_lem_6666 k r ι ρ hρ ω G E Γ hΓ
  refine hD k r ι ρ hρ ω G hS h_step_hyp_9172 hΛ E K o ξ hIn hadj F hF fun q hq => ?_
  obtain ⟨γ, hγ, x, hx, hxq, hx'⟩ := h_cont_eq_hyp q hq
  have hxo : x o = 1 := by
    have := hx' (X o - 1) (by simp [hIn.2.1])
    simpa [sub_eq_zero] using this
  exact ⟨x, h_mem_hyp_4018 γ hγ x o hx hxo, hxq, hx'⟩

end Corollaries.LogCotangent
