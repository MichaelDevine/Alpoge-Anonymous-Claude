module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem abelian_heights_eq_lem_1184 {K : Type} [Field K] {E : WeierstrassCurve K}
    {P Q : E.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep ?_
  rcases P with _ | ⟨hP'⟩
  · exact absurd WeierstrassCurve.Affine.Point.zero_def.symm hP
  rcases Q with _ | ⟨hQ'⟩
  · exact absurd WeierstrassCurve.Affine.Point.zero_def.symm hQ
  simp only [WeierstrassCurve.Affine.Point.xRep_some] at h ⊢
  simpa using h

theorem abelian_heights_eq_of_zmod_lem_22 {p : ℕ} {A : Type*} [AddCommGroup A]
    (f g : (Fin 2 → ZMod p) →+ A) (h : ∀ v, f v = g v ∨ f v = -g v) :
    f = g ∨ f = -g := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨h1, h2⟩ := not_or.mp coeff_ne_zero_of_val_lem
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := DFunLike.ne_iff.mp h1
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp h2
  rw [AddMonoidHom.neg_apply] at hw
  have hv' : f v = -g v := (h v).resolve_left core_arithmetic_eq_lem_15176
  have hw' : f w = g w := (h w).resolve_right hw
  rcases h (v + w) with h3 | h3
  · rw [map_add, map_add, hv', hw'] at h3
    exact core_arithmetic_eq_lem_15176 (hv'.trans (add_right_cancel h3))
  · rw [map_add, map_add, hv', hw', neg_add] at h3
    exact hw (hw'.trans (add_left_cancel h3))

end Corollaries.ConvexMeasureNs62
