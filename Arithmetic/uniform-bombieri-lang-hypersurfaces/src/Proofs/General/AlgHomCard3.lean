import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly114
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq11

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs993.V
open AuxNs5946 (aux_sym_7787)
open aux_sym_9017
theorem aux_sym_2134 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) : AuxNs2186.V.auxDef_4428 := by
  intro wp F _ _ Q aux_sym_5389 hQ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_4243 aux_sym_3431 gt
  obtain ⟨σ, _, s, hs⟩ := aux_sym_9017.AuxNs6253.aux_exists_lem_105 aux_sym_5389
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra aux_sym_7787 Ω := ((algebraMap F Ω).comp (algebraMap aux_sym_7787 F)).toAlgebra
  letI : Algebra aux_sym_7787 R := ((algebraMap F R).comp (algebraMap aux_sym_7787 F)).toAlgebra
  haveI : IsScalarTower aux_sym_7787 F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower aux_sym_7787 Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, l, r, ψ, bi, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (AuxNs15.trans aux_sym_5389 h_step_24963) (alg_hom_lem_93 hs tb) aux_sym_4243 aux_sym_3431 gt
  have aux_sym_5078 : Fintype.card σ ≤ Q := by
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hQ
    exact_mod_cast hQ
  refine ⟨m, m0, l, r, ψ, bi, h1, fun Λ _ _ => (h2 Λ).imp fun a h => ⟨h.1, fun L _ _ _ _ ι aux_sym_9569 D' f' O o => ?_⟩⟩
  letI : Algebra aux_sym_7787 L := ((algebraMap F L).comp (algebraMap aux_sym_7787 F)).toAlgebra
  haveI : IsScalarTower aux_sym_7787 F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower aux_sym_7787 Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have g := h.2 L ι aux_sym_9569
  have aux_sym_3795 : IsTranscendenceBasis aux_sym_7787 (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (alg_hom_lem_93 hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := aux_sym_7649 aux_sym_7787 L (AuxNs15.trans aux_sym_5389 f'.fg) _ _ aux_sym_3795
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have aux_sym_3994 : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel aux_sym_7787 F L _ _ _ D₁ D' e f₁ (by rw [aux_sym_3994]; exact f') ?_).2 O o _ _ _).1 ((g D₁ f₁ O o.aux_decl_44).mono ((pow_le_pow_left' (aux_sym_2116 (aux_le_lem_338 _ _) fun i => ?_) _).trans
    (pow_le_pow_right' (aux_le_lem_338 _ _) (Nat.mul_le_mul_right _ (by rw [Fintype.card_sum]; omega)))))
  swap
  · show O.valuation (algebraMap Ω L (Sum.elim (algebraMap F Ω ∘ s) t ((Fintype.equivFin _).symm i))) ≤ _
    rcases (Fintype.equivFin (σ ⊕ τ)).symm i with j | j
    · exact ((O.valuation_le_one_iff _).2 (IsScalarTower.algebraMap_apply F Ω L (s j) ▸ o.2 _)).trans (aux_le_lem_338 _ _)
    · simpa using aux_le_lem_7029 (algebraMap Ω L ∘ AuxNs2186.V.aux_sym_262 t) O (Fintype.equivFin τ j)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end AuxNs2186.AuxNs993.V
