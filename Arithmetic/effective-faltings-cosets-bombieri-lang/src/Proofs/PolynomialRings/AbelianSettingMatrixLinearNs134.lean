import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs708
import Proofs.SchemesCurves.AbelianSettingMatrixLinearNe

namespace AbelianSetting

namespace MatrixLinearNs2172

open MvPolynomial

variable {k : Type} [Field k] {r n : ℕ}

def MatrixLinearNs134 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) {E : Type} [Field E] [Algebra k E] (y : Fin (r + 1) → E) :
    Prop :=
  y ≠ 0 ∧ ∀ i, aeval y (ρ i) = 0

def IsMvpolyPolyPropPred232 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) {E : Type} [Field E]
    [Algebra k E] (y : Fin (r + 1) → E) : Prop :=
  MatrixLinearNs134 ρ y ∧ ∀ p ∈ S, aeval y p = 0

def IsMvpolyPolyPropPred50 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) (E : Type)
    [Field E] [Algebra k E] : Prop :=
  (∃ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y) ∧ ∀ (p q : MvPolynomial (Fin (r + 1)) k) (a b : ℕ), p.IsHomogeneous a →
    q.IsHomogeneous b → (∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → aeval y (p * q) = 0) →
      (∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → aeval y p = 0) ∨ ∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → aeval y q = 0

end MatrixLinearNs2172

end AbelianSetting
