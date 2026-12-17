import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs1789
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_6538 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) : aux_sym_9017.auxDef_13447 := by
  intro wp F _ _ aux_sym_5389 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_4243 aux_sym_3431 gt
  obtain ⟨σ, _, s, hs⟩ := aux_sym_9017.AuxNs6253.aux_exists_lem_105 aux_sym_5389
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra aux_sym_7787 Ω := ((algebraMap F Ω).comp (algebraMap aux_sym_7787 F)).toAlgebra
  letI : Algebra aux_sym_7787 R := ((algebraMap F R).comp (algebraMap aux_sym_7787 F)).toAlgebra
  haveI : IsScalarTower aux_sym_7787 F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower aux_sym_7787 Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (AuxNs15.trans aux_sym_5389 h_step_24963) (alg_hom_lem_93 hs tb) aux_sym_4243 aux_sym_3431 gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun n L _ _ _ _ ι aux_sym_9569 => ?_⟩
  letI : Algebra aux_sym_7787 L := ((algebraMap F L).comp (algebraMap aux_sym_7787 F)).toAlgebra
  haveI : IsScalarTower aux_sym_7787 F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower aux_sym_7787 Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  obtain ⟨a, g, ne⟩ := h2 n L ι aux_sym_9569
  refine ⟨a, fun D' f' O o => ?_, ne⟩
  have aux_sym_3795 : IsTranscendenceBasis aux_sym_7787 (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (alg_hom_lem_93 hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ (Fin n × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := aux_sym_7649 aux_sym_7787 L (AuxNs15.trans aux_sym_5389 f'.fg) _ _ aux_sym_3795
  let e : τ ⊕ Fin n × κ ↪ (σ ⊕ τ) ⊕ Fin n × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have aux_sym_3994 : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel aux_sym_7787 F L _ _ _ D₁ D' e f₁ (by rw [aux_sym_3994]; exact f') ?_).2 O o _ _ _).1 (g D₁ f₁ O o.aux_decl_44)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end aux_sym_9017.AuxNs1789
