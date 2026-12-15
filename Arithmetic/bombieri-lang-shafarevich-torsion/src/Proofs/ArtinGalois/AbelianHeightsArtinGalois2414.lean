module
public import Proofs.ArtinGalois.AbelianHeightsIdealNormIdealPart3

noncomputable section

namespace Arithmetic2.AbelianHeights

private theorem artin_galois_prop_lem_2414 {K L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (h : K ≤ L) (hs : MatrixLinearNs2562 K L) : Normal K (IntermediateField.extendScalars h) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 fun σ x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hx
  exact hs (σ.restrictScalars ℚ) (fun k ↦ σ.commutes k) y hy

private def artinGaloisDef_1060 {K L : IntermediateField ℚ (AlgebraicClosure ℚ)} (h : K ≤ L) :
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

public theorem artin_galois_eq_lem_2872 : IsArtinGaloisLePred162 := by
  intro K L _ h hs
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := artin_galois_prop_lem_2414 h hs
  have : IsGalois K (IntermediateField.extendScalars h) := IsGalois.mk
  exact IsGalois.of_algEquiv (artinGaloisDef_1060 h)

end Arithmetic2.AbelianHeights
