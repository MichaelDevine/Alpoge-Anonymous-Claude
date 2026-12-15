module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

open scoped Classical

namespace AbelianHeightsNs404

variable {W : WeierstrassCurve Algebraic2} {σ : Algebraic2 ≃ₐ[ℚ] Algebraic2}

theorem abelian_heights_eq_lem_294 (hW : W.map (σ : Algebraic2 →+* Algebraic2) = W) (x y : Algebraic2) :
    W.toAffine.negY (σ x) (σ y) = σ (W.toAffine.negY x y) := by
  have h := WeierstrassCurve.Affine.map_negY (W' := W.toAffine) (σ : Algebraic2 →+* Algebraic2) x y
  rw [show W.toAffine.map (σ : Algebraic2 →+* Algebraic2) = W.toAffine from hW] at h
  exact h

theorem abelian_heights_eq_lem_1524 (hW : W.map (σ : Algebraic2 →+* Algebraic2) = W) (x₁ x₂ y₁ y₂ : Algebraic2) :
    W.toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  have h := WeierstrassCurve.Affine.map_slope (W := W.toAffine) (σ : Algebraic2 →+* Algebraic2) x₁ x₂ y₁ y₂
  rw [show W.toAffine.map (σ : Algebraic2 →+* Algebraic2) = W.toAffine from hW] at h
  exact h

theorem abelian_heights_eq_lem_2750 (hW : W.map (σ : Algebraic2 →+* Algebraic2) = W) (x₁ x₂ ℓ : Algebraic2) :
    W.toAffine.addX (σ x₁) (σ x₂) (σ ℓ) = σ (W.toAffine.addX x₁ x₂ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addX (W' := W.toAffine) (σ : Algebraic2 →+* Algebraic2) x₁ x₂ ℓ
  rw [show W.toAffine.map (σ : Algebraic2 →+* Algebraic2) = W.toAffine from hW] at h
  exact h

theorem abelian_heights_eq_lem_1176 (hW : W.map (σ : Algebraic2 →+* Algebraic2) = W) (x₁ x₂ y₁ ℓ : Algebraic2) :
    W.toAffine.addY (σ x₁) (σ x₂) (σ y₁) (σ ℓ) = σ (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addY (W' := W.toAffine) (σ : Algebraic2 →+* Algebraic2) x₁ y₁ x₂ ℓ
  rw [show W.toAffine.map (σ : Algebraic2 →+* Algebraic2) = W.toAffine from hW] at h
  exact h

end AbelianHeightsNs404

open AbelianHeightsNs404 WeierstrassCurve.Affine in
theorem abs_eq_lem_840 : AbelianHeightsNs404 := by
  intro W σ hW P Q P' Q' hP hQ
  rcases hP with ⟨rfl, rfl⟩ | ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  · simpa only [zero_add] using hQ
  rcases hQ with ⟨rfl, rfl⟩ | ⟨x₂, y₂, h₂, h₂', rfl, rfl⟩
  · simp only [add_zero]
    exact Or.inr ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · refine Or.inl ⟨Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq (by rw [hxy.1]) ?_⟩
    rw [hxy.2, abelian_heights_eq_lem_294 hW]
  · have hxy' : ¬(σ x₁ = σ x₂ ∧ σ y₁ = W.toAffine.negY (σ x₂) (σ y₂)) := by
      rintro ⟨hx, hy⟩
      rw [abelian_heights_eq_lem_294 hW] at hy
      exact hxy ⟨σ.injective hx, σ.injective hy⟩
    have hN : W.toAffine.Nonsingular (σ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))
        (σ (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) := by
      rw [← abelian_heights_eq_lem_2750 hW, ← abelian_heights_eq_lem_1176 hW, ← abelian_heights_eq_lem_1524 hW]
      exact nonsingular_add h₁' h₂' hxy'
    refine Or.inr ⟨_, _, _, hN, Point.add_some hxy, ?_⟩
    rw [Point.add_some hxy']
    simp only [Point.some.injEq]
    rw [abelian_heights_eq_lem_1524 hW, abelian_heights_eq_lem_2750 hW, abelian_heights_eq_lem_1176 hW]
    exact ⟨rfl, rfl⟩

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
