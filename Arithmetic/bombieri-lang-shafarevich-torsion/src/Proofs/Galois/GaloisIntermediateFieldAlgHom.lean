module
public import Proofs.Galois.GaloisIntermediateFieldNumberField7

noncomputable section

namespace aux_sym_5167.aux_sym_6953

private theorem intermediate_field_lem_57 {K L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (h : K ≤ L) (hs : AuxNs6022 K L) : Normal K (IntermediateField.extendScalars h) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 fun σ x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hx
  exact hs (σ.restrictScalars ℚ) (fun k ↦ σ.commutes k) y hy

private def intermediateFieldAlgHomDef_13 {K L : IntermediateField ℚ (AlgebraicClosure ℚ)} (h : K ≤ L) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IntermediateField.extendScalars h ≃ₐ[K] L :=
  letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { toFun := fun x ↦ ⟨x.1, x.2⟩
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

public theorem aux_lem_9377 : galoisIntermediateFieldDef_3 := by
  intro K L _ h hs
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := intermediate_field_lem_57 h hs
  have : IsGalois K (IntermediateField.extendScalars h) := IsGalois.mk
  exact IsGalois.of_algEquiv (intermediateFieldAlgHomDef_13 h)

end aux_sym_5167.aux_sym_6953
