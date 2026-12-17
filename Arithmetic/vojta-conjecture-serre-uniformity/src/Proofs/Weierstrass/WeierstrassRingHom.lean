module
public import Proofs.Weierstrass.WeierstrassRingHomEq

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

noncomputable def auxDef_8265 (h : W.map f = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst h
  exact auxDef_9259 f

theorem aux_eq_lem_948 (h : W.map f = W') {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h' : W'.toAffine.Nonsingular (f x) (f y), auxDef_8265 f h (.some x y hxy) = .some _ _ h' := by
  subst h
  exact ⟨_, rfl⟩

theorem aux_injective_lem_246 (h : W.map f = W') : Function.Injective (auxDef_8265 f h) := by
  subst h
  exact aux_injective_lem_267 f

end AuxNs3019
