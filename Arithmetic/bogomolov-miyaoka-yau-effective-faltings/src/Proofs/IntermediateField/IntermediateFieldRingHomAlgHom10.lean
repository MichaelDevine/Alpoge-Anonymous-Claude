import Proofs.IntermediateField.IntermediateFieldMvpolyIdealEq7
import Proofs.Finsupp.FinsuppMod

namespace aux_sym_5167.AuxNs6291

open scoped Classical

theorem aux_lem_24054 (ad : ValuationNormNnrealStruct) : auxDef_6194 := by
  intro L Ω F _ _ _ _ _ _ t ht X
  obtain ⟨S, hx, hS⟩ := AuxNs4657.IntermediateFieldMvpolyNs63.finset_eq_lem_161 Ω F X.x
  obtain ⟨s, hs⟩ := AuxNs4657.IntermediateFieldMvpolyNs63.ring_hom_alg_hom_eq_of_intermediate_field_lem Ω F S hS
  have lv := (ad.mean L Ω t ht).level ⟨⊥, inferInstance⟩
  obtain ⟨N, -, hN, -⟩ := lv s
  choose j aux_sym_7167 aux_sym_4350 using fun γ : Ω ≃ₐ[N.1] Ω => hs γ.toRingEquiv fun c hc => γ.commutes ⟨c, hN c hc⟩
  have fin : ∀ f : F, ∃ u : Finset Ω, ∀ a a' : F ≃+* F, (∀ z ∈ S, a z = a' z) →
      (∀ c ∈ u, a (algebraMap Ω F c) = a' (algebraMap Ω F c)) → a f = a' f := fun f => by
    induction (hS ▸ IntermediateField.mem_top : f ∈ _) using IntermediateField.adjoin_induction with
    | mem z hz => exact ⟨∅, fun _ _ h _ => h z hz⟩
    | algebraMap c => exact ⟨{c}, fun _ _ _ h => h c (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, aux_sym_6589⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_add, map_add, hu a a' h fun c hc => h' c (by simp [hc]), aux_sym_6589 a a' h fun c hc => h' c (by simp [hc])]⟩
    | inv x _ hx => exact hx.imp fun u hu a a' h h' => by rw [map_inv₀, map_inv₀, hu a a' h h']
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, aux_sym_6589⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_mul, map_mul, hu a a' h fun c hc => h' c (by simp [hc]), aux_sym_6589 a a' h fun c hc => h' c (by simp [hc])]⟩
  choose u hu using fin
  refine ⟨⟨N, X, MonoidHom.mk' j fun γ γ' => RingEquiv.ext fun f => hu f _ _ (fun z hz => ?_) fun c _ => ?_, aux_sym_7167,
    fun γ => aux_sym_4350 γ _ hx, fun f => ?_⟩, rfl⟩
  · rw [RingAut.mul_apply, aux_sym_4350 _ z hz, aux_sym_4350 _ z hz, aux_sym_4350 _ z hz]
  · rw [RingAut.mul_apply, aux_sym_7167, aux_sym_7167, aux_sym_7167]
    rfl
  · obtain ⟨N', -, h, -⟩ := lv (u f)
    exact ⟨N', fun γ hγ => hu f (j γ) 1 (aux_sym_4350 γ) fun c hc => (aux_sym_7167 γ c).trans (congrArg _ (hγ c (h c hc)))⟩

theorem aux_lem_23546 (h : auxDef_6194) (s : auxDef_483) (c : auxDef_107) : auxDef_4161 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b
  obtain ⟨C, rfl⟩ := h L Ω F t ht X
  obtain ⟨S, M, hM, hB, -⟩ := s L Ω F t ht hg C b
  exact ⟨S, M, hM, hB, c L Ω F t ht hg C.X b S M hM⟩

end aux_sym_5167.AuxNs6291
