module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7

@[expose] public section

namespace AuxNs3019.AuxNs4487

open Module Polynomial IntermediateField
open AuxNs3019.AuxNs6255 AuxNs3019.AuxNs2440

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma card_sum_eq_lem_25 (𝓑 : AuxNs143 k K) :
    ∑ l, 𝓑.d l = Fintype.card 𝓑.AuxNs73 + 𝓑.m := by
  have h : ∀ i : Fin 𝓑.m, 𝓑.d i.succ = (𝓑.d i.succ - 1) + 1 := fun i =>
    (Nat.sub_add_cancel (𝓑.d_pos _ (Fin.succ_ne_zero i))).symm
  rw [Fintype.card_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fintype.card_fin, 𝓑.d_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp

private lemma aeval_lem_55 (t : K) (p : k[X]) :
    IsIntegral (Algebra.adjoin k {t}) (aeval t p) :=
  isIntegral_algebraMap (x := (⟨aeval t p, aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))

theorem aux_lem_15127 : auxDef_9558 := by
  classical
  intro hsmooth h_step_39156 hdisc h_step_3386 k K _ _ _ _ t A hK ht hA h_step_5122
  obtain ⟨𝓑, rfl, h_step_37615⟩ := hsmooth k K hK t ht
  obtain ⟨hω, Δ, hΔ, aux_sym_8921, hc⟩ := hdisc k K 𝓑
  have h_step_38034 := (h_step_39156 k K 𝓑).2.2.2.1 h_step_37615
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have aux_sym_5102 : ∀ c ∈ A, Δ.eval c = 0 := by
    intro c hc'
    obtain ⟨O, y, hO, hy, h_step_40749⟩ := h_step_5122 c hc'
    refine h_step_3386 k K 𝓑.t Δ ht hfin (fun s hs => ?_) c O y hO hy h_step_40749
    obtain ⟨c, hsum⟩ := hc s fun l => hs _ (hω l)
    rw [hsum]
    exact IsIntegral.sum _ fun l _ => (aeval_lem_55 _ _).mul (hω l)
  have hcard : A.card ≤ Δ.natDegree := by
    refine (Finset.card_le_card fun c hc' => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Δ))
    exact Multiset.mem_toFinset.2 ((mem_roots hΔ).2 (aux_sym_5102 c hc'))
  rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at hA
  have := card_sum_eq_lem_25 𝓑
  omega

end AuxNs3019.AuxNs4487
