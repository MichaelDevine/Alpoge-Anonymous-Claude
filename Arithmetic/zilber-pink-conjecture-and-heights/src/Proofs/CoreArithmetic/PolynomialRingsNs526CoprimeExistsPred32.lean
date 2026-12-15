import Proofs.SchemesCurves.PolynomialRingsNs526AlgebraicNumbers

set_option autoImplicit false
namespace PureShimura.PolynomialRingsNs526
def IsCoprimeExistsPred32 : Prop := ConvexMeasureStruct96 fun p V {_ R} _ _ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), LinearRecurrenceNatNs8 p ι → ∃ (q : ℕ) (ω : R'), q.Coprime p ∧ ω ^ q = 1 ∧
  ∀ x x' : R' →+* V, x' ω = x ω → ∀ a, IsAlgebraic ℤ a → x' a = x a
end PureShimura.PolynomialRingsNs526
