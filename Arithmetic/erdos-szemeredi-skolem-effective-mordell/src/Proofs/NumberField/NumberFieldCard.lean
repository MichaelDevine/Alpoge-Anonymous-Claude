import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs372

open NumberField IsDedekindDomain AuxNs1944 Height

def auxDef_264 : Prop :=
  ∀ (K : AuxStruct297) (A : AuxNs4256 K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := AuxStruct92 A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := AuxStruct92 A) n).ker = n ^ (2 * dim A)

end AuxNs372
