module

public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10

@[expose] public section

namespace Corollaries.AbelianHeightsNs378

open Module Polynomial IntermediateField
open Corollaries.Curves Corollaries.WittSubspaceNs402

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma card_sum_eq_lem_48 (𝓑 : CombinatoricsGraphNs10 k K) :
    ∑ l, 𝓑.d l = Fintype.card 𝓑.WittSubspaceNs16 + 𝓑.m := by
  have h : ∀ i : Fin 𝓑.m, 𝓑.d i.succ = (𝓑.d i.succ - 1) + 1 := fun i =>
    (Nat.sub_add_cancel (𝓑.d_pos _ (Fin.succ_ne_zero i))).symm
  rw [Fintype.card_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fintype.card_fin, 𝓑.d_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp

private lemma prod_eq_of_mvpoly_poly_lem_40 (t : K) (p : k[X]) :
    IsIntegral (Algebra.adjoin k {t}) (aeval t p) :=
  isIntegral_algebraMap (x := (⟨aeval t p, aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))

theorem combinatorics_graph_eq_lem_2772 : IsArtinGaloisEqPred1464 := by
  classical
  intro hsmooth h_step_hyp_44314 hdisc h_step_hyp_3848 k K _ _ _ _ t A hK ht hA h_sum_eq_zero_hyp
  obtain ⟨𝓑, rfl, h_finite_hyp_156⟩ := hsmooth k K hK t ht
  obtain ⟨hω, Δ, hΔ, IsPolyCoeffNatDegLePred6, hc⟩ := hdisc k K 𝓑
  have h_step_hyp_43076 := (h_step_hyp_44314 k K 𝓑).2.2.2.1 h_finite_hyp_156
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ c ∈ A, Δ.eval c = 0 := by
    intro c hc'
    obtain ⟨O, y, hO, hy, h_step_hyp_46168⟩ := h_sum_eq_zero_hyp c hc'
    refine h_step_hyp_3848 k K 𝓑.t Δ ht hfin (fun s hs => ?_) c O y hO hy h_step_hyp_46168
    obtain ⟨c, hsum⟩ := hc s fun l => hs _ (hω l)
    rw [hsum]
    exact IsIntegral.sum _ fun l _ => (prod_eq_of_mvpoly_poly_lem_40 _ _).mul (hω l)
  have hcard : A.card ≤ Δ.natDegree := by
    refine (Finset.card_le_card fun c hc' => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Δ))
    exact Multiset.mem_toFinset.2 ((mem_roots hΔ).2 (witt_subspace_prop_of_mvpoly_poly_lem_138 c hc'))
  rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at hA
  have := card_sum_eq_lem_48 𝓑
  omega

end Corollaries.AbelianHeightsNs378
