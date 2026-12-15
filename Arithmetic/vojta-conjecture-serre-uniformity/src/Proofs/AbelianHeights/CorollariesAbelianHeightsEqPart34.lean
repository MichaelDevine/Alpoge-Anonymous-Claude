module
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K}

theorem abelian_heights_eq_lem_1642 (P Q : W.toAffine.Point) :
    schemesCurvesDef_512 f (P + Q) = schemesCurvesDef_512 f P + schemesCurvesDef_512 f Q := by
  rcases P, Q with ⟨_ | ⟨x₁, y₁, h₁⟩, _ | ⟨x₂, y₂, h₂⟩⟩
  any_goals rfl
  have hneg : (W.map f).toAffine.negY (f x₂) (f y₂) = f (W.toAffine.negY x₂ y₂) :=
    map_negY f x₂ y₂
  simp only [schemesCurvesDef_512]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.left hxy.right,
      Point.add_of_Y_eq (congr_arg f hxy.left) (by rw [hneg, hxy.right])]
  · have hxy' : ¬(f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) := fun h ↦
      hxy ⟨f.injective h.1, f.injective (h.2.trans hneg)⟩
    rw [Point.add_some hxy, Point.add_some hxy']
    simp only [← map_addX, ← map_addY, ← map_slope]

omit [DecidableEq K] [DecidableEq K'] in
theorem inj_abs_eq_lem_24 : Function.Injective (schemesCurvesDef_512 f (W := W)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals cases h
  · rfl
  · obtain ⟨hx, hy⟩ := Point.some.inj h
    simp only [Point.some.injEq]
    exact ⟨f.injective hx, f.injective hy⟩

noncomputable def abelianHeightsDef_570 : W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun := schemesCurvesDef_512 f
  map_zero' := rfl
  map_add' := abelian_heights_eq_lem_1642 f

end Corollaries
