import Proofs.Derivation.DerivationMvpolyPoly71

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2206
def ringHomCoprimeDef_4 : Prop := auxDef_8334 fun p V {_ R} _ _ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), aux_sym_7783 p ι → ∃ (q : ℕ) (ω : R'), q.Coprime p ∧ ω ^ q = 1 ∧
  ∀ x x' : R' →+* V, x' ω = x ω → ∀ a, IsAlgebraic ℤ a → x' a = x a
end aux_sym_6671.aux_sym_2206
