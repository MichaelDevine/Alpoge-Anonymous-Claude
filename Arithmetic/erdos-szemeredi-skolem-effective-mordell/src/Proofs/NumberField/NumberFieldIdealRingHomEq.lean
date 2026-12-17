module
public import Proofs.Scheme.SchemeIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

open NumberField TensorProduct

theorem number_field_ring_hom_eq_lem_6 {L L₁ L₂ : Type} [Field L] [NumberField L] [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂] (a₁ : L →+* L₁) (a₂ : L →+* L₂) :
    ∃ (L₃ : Type) (_ : Field L₃) (_ : NumberField L₃) (b₁ : L₁ →+* L₃) (b₂ : L₂ →+* L₃),
      b₁.comp a₁ = b₂.comp a₂ := by
  letI : Algebra L L₁ := a₁.toAlgebra
  letI : Algebra L L₂ := a₂.toAlgebra
  haveI : Nontrivial (L₁ ⊗[L] L₂) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left L L₁ L₂
      (algebraMap L L₂).injective
  obtain ⟨𝔪, h_step_53203⟩ := Ideal.exists_maximal (L₁ ⊗[L] L₂)
  letI : Field (L₁ ⊗[L] L₂ ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  haveI : Module.Finite L (L₁ ⊗[L] L₂ ⧸ 𝔪) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ L 𝔪).toLinearMap Ideal.Quotient.mk_surjective
  haveI : NumberField (L₁ ⊗[L] L₂ ⧸ 𝔪) := NumberField.of_module_finite L _
  refine ⟨L₁ ⊗[L] L₂ ⧸ 𝔪, inferInstance, inferInstance,
    (Ideal.Quotient.mk 𝔪).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk 𝔪).comp (Algebra.TensorProduct.includeRight : L₂ →ₐ[L] L₁ ⊗[L] L₂).toRingHom, ?_⟩
  ext x
  have h₁ := (Algebra.TensorProduct.includeLeft : L₁ →ₐ[L] L₁ ⊗[L] L₂).commutes x
  have h₂ := (Algebra.TensorProduct.includeRight : L₂ →ₐ[L] L₁ ⊗[L] L₂).commutes x
  exact congrArg (Ideal.Quotient.mk 𝔪) (h₁.trans h₂.symm)

theorem AuxNs50.aux_decl_400 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {P Q : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop}
    (hP : AuxNs50 L K P) (hQ : AuxNs50 L K Q) :
    AuxNs50 L K fun L' K' _ _ _ _ _ => P L' K' ∧ Q L' K' := by
  obtain ⟨L₁, _, _, a₁, hP⟩ := hP
  obtain ⟨L₂, _, _, a₂, hQ⟩ := hQ
  obtain ⟨L₃, _, _, b₁, b₂, hb⟩ := number_field_ring_hom_eq_lem_6 a₁ a₂
  refine ⟨L₃, inferInstance, inferInstance, b₁.comp a₁, fun L' K' _ _ _ _ _ c hc => ⟨?_, ?_⟩⟩
  · exact hP L' K' (c.comp b₁) (by rwa [RingHom.comp_assoc])
  · exact hQ L' K' (c.comp b₂) (by rwa [RingHom.comp_assoc, ← hb])

end aux_sym_5167.aux_sym_6953.AuxNs4886
