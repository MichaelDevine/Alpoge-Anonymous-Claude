module

public import Proofs.IntermediateField.IntermediateFieldTraceSubmodule3

@[expose] public section

namespace aux_sym_10207.AuxNs4469

variable {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M] [Algebra M₀ M]

theorem galois_alg_hom_eq_of_intermediate_field_lem (K : IntermediateField ℚ M₀) :
    intermediateFieldAlgHomSubgroupDef_2 K M = (K.map (algebraMap M₀ M).toRatAlgHom).fixingSubgroup := by
  ext σ
  change (∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x) ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

theorem eq_of_intermediate_field_lem_21 (K₁ K₂ : IntermediateField ℚ M₀) :
    intermediateFieldAlgHomSubgroupDef_2 (K₁ ⊔ K₂) M = intermediateFieldAlgHomSubgroupDef_2 K₁ M ⊓ intermediateFieldAlgHomSubgroupDef_2 K₂ M := by
  simp only [galois_alg_hom_eq_of_intermediate_field_lem, IntermediateField.map_sup,
    IntermediateField.fixingSubgroup_sup]

theorem eq_of_galois_intermediate_field_lem_2 [IsGalois ℚ M] (K₁ K₂ : IntermediateField ℚ M₀) :
    intermediateFieldAlgHomSubgroupDef_2 (K₁ ⊓ K₂) M = intermediateFieldAlgHomSubgroupDef_2 K₁ M ⊔ intermediateFieldAlgHomSubgroupDef_2 K₂ M := by
  have aux_sym_5060 : (K₁ ⊓ K₂).map (algebraMap M₀ M).toRatAlgHom =
      K₁.map (algebraMap M₀ M).toRatAlgHom ⊓ K₂.map (algebraMap M₀ M).toRatAlgHom := by
    apply SetLike.coe_injective
    simp only [IntermediateField.coe_map, IntermediateField.coe_inf]
    exact Set.image_inter (algebraMap M₀ M).toRatAlgHom.toRingHom.injective
  rw [galois_alg_hom_eq_of_intermediate_field_lem, galois_alg_hom_eq_of_intermediate_field_lem,
    galois_alg_hom_eq_of_intermediate_field_lem, aux_sym_5060]
  exact congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := M)).map_inf _ _)

end aux_sym_10207.AuxNs4469
