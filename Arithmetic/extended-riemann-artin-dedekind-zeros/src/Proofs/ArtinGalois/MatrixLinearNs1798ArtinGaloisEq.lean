module

public import Proofs.ArtinGalois.MatrixLinearNs1798Rep

@[expose] public section

namespace ArtinDedekindLSeries.MatrixLinearNs1798

variable {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M] [Algebra M₀ M]

theorem artin_galois_eq_lem_8550 (K : IntermediateField ℚ M₀) :
    artinGaloisDef_1488 K M = (K.map (algebraMap M₀ M).toRatAlgHom).fixingSubgroup := by
  ext σ
  change (∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x) ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

theorem artin_galois_eq_lem_6058 (K₁ K₂ : IntermediateField ℚ M₀) :
    artinGaloisDef_1488 (K₁ ⊔ K₂) M = artinGaloisDef_1488 K₁ M ⊓ artinGaloisDef_1488 K₂ M := by
  simp only [artin_galois_eq_lem_8550, IntermediateField.map_sup,
    IntermediateField.fixingSubgroup_sup]

theorem artin_galois_eq_of_galois_lem_12 [IsGalois ℚ M] (K₁ K₂ : IntermediateField ℚ M₀) :
    artinGaloisDef_1488 (K₁ ⊓ K₂) M = artinGaloisDef_1488 K₁ M ⊔ artinGaloisDef_1488 K₂ M := by
  have mvpoly_poly_coeff_eq_lem_106 : (K₁ ⊓ K₂).map (algebraMap M₀ M).toRatAlgHom =
      K₁.map (algebraMap M₀ M).toRatAlgHom ⊓ K₂.map (algebraMap M₀ M).toRatAlgHom := by
    apply SetLike.coe_injective
    simp only [IntermediateField.coe_map, IntermediateField.coe_inf]
    exact Set.image_inter (algebraMap M₀ M).toRatAlgHom.toRingHom.injective
  rw [artin_galois_eq_lem_8550, artin_galois_eq_lem_8550,
    artin_galois_eq_lem_8550, mvpoly_poly_coeff_eq_lem_106]
  exact congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := M)).map_inf _ _)

end ArtinDedekindLSeries.MatrixLinearNs1798
