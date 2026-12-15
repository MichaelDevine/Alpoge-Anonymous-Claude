module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart34

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

noncomputable def IsAbelianHeightsExistsPred162 (h : W.map f = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst h
  exact abelianHeightsDef_570 f

theorem abelian_heights_eq_lem_148 (h : W.map f = W') {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h' : W'.toAffine.Nonsingular (f x) (f y), IsAbelianHeightsExistsPred162 f h (.some x y hxy) = .some _ _ h' := by
  subst h
  exact ⟨_, rfl⟩

theorem inj_eq_lem_336 (h : W.map f = W') : Function.Injective (IsAbelianHeightsExistsPred162 f h) := by
  subst h
  exact inj_abs_eq_lem_24 f

end Corollaries
