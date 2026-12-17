import Proofs.MvPolynomial.MvpolyAlgHomAeval4
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero2

namespace AuxNs4536

namespace AuxNs5287

open MvPolynomial

variable {k : Type} [Field k] {r n : ℕ}

def AuxNs434 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) {E : Type} [Field E] [Algebra k E] (y : Fin (r + 1) → E) :
    Prop :=
  y ≠ 0 ∧ ∀ i, aeval y (ρ i) = 0

def mvpolyAevalDef_109 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) {E : Type} [Field E]
    [Algebra k E] (y : Fin (r + 1) → E) : Prop :=
  AuxNs434 ρ y ∧ ∀ p ∈ S, aeval y p = 0

def mvpolyAevalDef_12 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) (E : Type)
    [Field E] [Algebra k E] : Prop :=
  (∃ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y) ∧ ∀ (p q : MvPolynomial (Fin (r + 1)) k) (a b : ℕ), p.IsHomogeneous a →
    q.IsHomogeneous b → (∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → aeval y (p * q) = 0) →
      (∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → aeval y p = 0) ∨ ∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → aeval y q = 0

end AuxNs5287

end AuxNs4536
