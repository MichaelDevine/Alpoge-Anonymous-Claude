module
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.NumberTheory.EllipticDivisibilitySequence

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve Polynomial
open scoped Classical

def auxDef_6011 : Prop :=
  ∀ (R : Type) [CommRing R] (b c d : R), IsEllipticSequence (normEDS b c d)

def weierstrassEvalDef_3 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (x y : K) (h : W.toAffine.Nonsingular x y)
    (n : ℤ), (n • Affine.Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0) ∧
      ((W.ΨSq n).eval x ≠ 0 →
        (n • Affine.Point.some x y h).xRep 0 = (W.Φ n).eval x / (W.ΨSq n).eval x)

def auxDef_6651 : Prop := auxDef_6011 → weierstrassEvalDef_3

end AuxNs3019
