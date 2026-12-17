module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField10

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs791

open scoped Classical

namespace AuxNs4658

variable {W : WeierstrassCurve aux_sym_335} {σ : aux_sym_335 ≃ₐ[ℚ] aux_sym_335}

theorem eq_of_ring_hom_lem_49 (hW : W.map (σ : aux_sym_335 →+* aux_sym_335) = W) (x y : aux_sym_335) :
    W.toAffine.negY (σ x) (σ y) = σ (W.toAffine.negY x y) := by
  have h := WeierstrassCurve.Affine.map_negY (W' := W.toAffine) (σ : aux_sym_335 →+* aux_sym_335) x y
  rw [show W.toAffine.map (σ : aux_sym_335 →+* aux_sym_335) = W.toAffine from hW] at h
  exact h

theorem eq_of_ring_hom_lem_218 (hW : W.map (σ : aux_sym_335 →+* aux_sym_335) = W) (x₁ x₂ y₁ y₂ : aux_sym_335) :
    W.toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  have h := WeierstrassCurve.Affine.map_slope (W := W.toAffine) (σ : aux_sym_335 →+* aux_sym_335) x₁ x₂ y₁ y₂
  rw [show W.toAffine.map (σ : aux_sym_335 →+* aux_sym_335) = W.toAffine from hW] at h
  exact h

theorem eq_of_ring_hom_lem_384 (hW : W.map (σ : aux_sym_335 →+* aux_sym_335) = W) (x₁ x₂ ℓ : aux_sym_335) :
    W.toAffine.addX (σ x₁) (σ x₂) (σ ℓ) = σ (W.toAffine.addX x₁ x₂ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addX (W' := W.toAffine) (σ : aux_sym_335 →+* aux_sym_335) x₁ x₂ ℓ
  rw [show W.toAffine.map (σ : aux_sym_335 →+* aux_sym_335) = W.toAffine from hW] at h
  exact h

theorem eq_of_ring_hom_lem_175 (hW : W.map (σ : aux_sym_335 →+* aux_sym_335) = W) (x₁ x₂ y₁ ℓ : aux_sym_335) :
    W.toAffine.addY (σ x₁) (σ x₂) (σ y₁) (σ ℓ) = σ (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addY (W' := W.toAffine) (σ : aux_sym_335 →+* aux_sym_335) x₁ y₁ x₂ ℓ
  rw [show W.toAffine.map (σ : aux_sym_335 →+* aux_sym_335) = W.toAffine from hW] at h
  exact h

end AuxNs4658

open AuxNs4658 WeierstrassCurve.Affine in
theorem aux_lem_18491 : AuxNs4658 := by
  intro W σ hW P Q P' Q' hP hQ
  rcases hP with ⟨rfl, rfl⟩ | ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  · simpa only [zero_add] using hQ
  rcases hQ with ⟨rfl, rfl⟩ | ⟨x₂, y₂, h₂, h₂', rfl, rfl⟩
  · simp only [add_zero]
    exact Or.inr ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · refine Or.inl ⟨Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq (by rw [hxy.1]) ?_⟩
    rw [hxy.2, eq_of_ring_hom_lem_49 hW]
  · have hxy' : ¬(σ x₁ = σ x₂ ∧ σ y₁ = W.toAffine.negY (σ x₂) (σ y₂)) := by
      rintro ⟨hx, hy⟩
      rw [eq_of_ring_hom_lem_49 hW] at hy
      exact hxy ⟨σ.injective hx, σ.injective hy⟩
    have hN : W.toAffine.Nonsingular (σ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))
        (σ (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) := by
      rw [← eq_of_ring_hom_lem_384 hW, ← eq_of_ring_hom_lem_175 hW, ← eq_of_ring_hom_lem_218 hW]
      exact nonsingular_add h₁' h₂' hxy'
    refine Or.inr ⟨_, _, _, hN, Point.add_some hxy, ?_⟩
    rw [Point.add_some hxy']
    simp only [Point.some.injEq]
    rw [eq_of_ring_hom_lem_218 hW, eq_of_ring_hom_lem_384 hW, eq_of_ring_hom_lem_175 hW]
    exact ⟨rfl, rfl⟩

end AuxNs3019.AuxNs6114.AuxNs791
