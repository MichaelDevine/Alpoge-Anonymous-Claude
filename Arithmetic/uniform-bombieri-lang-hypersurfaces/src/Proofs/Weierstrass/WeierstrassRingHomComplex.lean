module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank10
public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

open scoped Classical in
noncomputable def aux_sym_8733 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (aux_sym_2585 W L z) (weierstrassComplexDef_13 W L z) then
    .some _ _ h.2
  else 0

noncomputable def auxDef_7842 {K K' : Type} [Field K] [Field K'] (f : K →+* K')
    {W : WeierstrassCurve K} : W.toAffine.Point → (W.map f).toAffine.Point
  | 0 => 0
  | .some x y h => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).2 h)

end AuxNs3019
