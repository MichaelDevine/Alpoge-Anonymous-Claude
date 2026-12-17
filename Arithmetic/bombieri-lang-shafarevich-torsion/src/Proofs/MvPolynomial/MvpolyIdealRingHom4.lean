import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Derivation.DerivationMvpolyMatrixEqZero

set_option autoImplicit false
open MvPolynomial aux_sym_4033

namespace aux_sym_7646.B
open DerivationMvpolyNs16

theorem aux_lem_25935 : AlgHomStruct → auxDef_10515 := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω aux_sym_10261 _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z _ pa _
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.aux_sym_7306 k L).2.2 E).2 p τ δ aux_sym_10261.basis aux_sym_10261.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have aux_sym_6713 : ∀ j, aeval z (G' j) = 0 := fun j => (pa.aux_sym_7162.2 _ _ (pa.aux_sym_425.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → aux_sym_123 N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, hβ⟩ := pa.cover L (algebraMap E L) z ⟨pa.aux_sym_7162.1, on _ G' aux_sym_6713⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.aux_sym_7162.1
  obtain ⟨h0, -, hω⟩ := pa.val β fun e => hβ (by rw [e, eval₂_zero])
  obtain ⟨T, aux_sym_3610, hT⟩ := mvpoly_ring_hom_eq_zero_lem_2 (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, aux_sym_3610, fun A _ _ _ G₁ P₁ _ _ h_step_34083 _ _ _ h_step_37178 aux_sym_2418 _ φ => ?_⟩
  subst h_step_37178 aux_sym_2418
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, h_step_34083 h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [AuxNs4935.aux_sym_10091, AuxNs4935.aux_sym_283, aux_sym_10091, aeval_def, eval₂_map] at aux_sym_6713 h0 hω hw
  have z0 := on _ G₁ aux_sym_6713
  have aux_sym_5822 : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := DerivationMvpolyNs16.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (aux_decl_49 _ (D (.inr u)) (aux_sym_5822 u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((matrix_det_eq_of_derivation_lem_22 P₁ β _ (fun u => D (.inr u)) aux_sym_5822 z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end aux_sym_7646.B
