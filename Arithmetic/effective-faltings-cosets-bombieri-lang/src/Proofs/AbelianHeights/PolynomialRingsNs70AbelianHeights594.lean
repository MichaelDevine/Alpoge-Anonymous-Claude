import Proofs.AbelianHeights.PolynomialRingsNs70MvpolyPoly92

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
open NumberField Height WittSubspaceNs424

namespace AbelianHeightsNs456

def abelianHeightsDef_594 (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = true} ≃ κ where
  toFun l := l.1.getLeft l.2
  invFun k := ⟨.inl k, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv k := rfl

def abelianHeightsDef_202 (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = false} ≃ τ where
  toFun l := l.1.getRight (by simpa using l.2)
  invFun t := ⟨.inr t, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv t := rfl

end AbelianHeightsNs456

open AbelianHeightsNs456 in
theorem log_height_abs_eq_lem_2 : AbelianHeightsNs456 := by
  intro κ τ F _ _ _ _ c z Λ
  refine ⟨?_, ?_, ?_⟩
  · rw [logHeightDef, ← logHeight_comp_equiv (abelianHeightsDef_594 κ τ) c]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => rfl
    | inr t => simp at h
  · rw [logHeightDef, ← logHeight_comp_equiv (abelianHeightsDef_202 κ τ) z]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => simp at h
    | inr t => rfl
  · unfold Arithmetic2.AbelianHeightsStateNs.IsMvpolyPolyFinPlaceExistsPred2
    refine finsum_congr fun w => ?_
    congr 1
    apply propext
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, l', hl', hw⟩
      cases l' with
      | inl k => simp at hl'
      | inr t' => exact ⟨t, ht, t', rfl, hw⟩
    · rintro ⟨t, ht, t', -, hw⟩
      exact ⟨.inr t, ⟨t, ht, rfl⟩, .inr t', rfl, hw⟩
