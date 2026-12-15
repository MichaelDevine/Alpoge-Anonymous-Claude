module

public import Proofs.PolynomialRings.AbelianHeightsMatrixStruct6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def IsMvpolyPolyIffPred38 (g M : ℕ) : Prop :=
  0 < M → ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M),
    ∃ (ι : Type) (ℓ : ι → (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ ×
        MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) →ₗ[ℂ] ℂ),
      (∀ i m, ℓ i (monomial m 1, 0) ∈ mvpolyPolyDef_190 M ∧
        ℓ i (0, monomial m 1) ∈ mvpolyPolyDef_190 M) ∧
      ∀ A B, IsMvpolyPolyPropPred54 M I b A B ↔ ∀ i, ℓ i (A, B) = 0

def IsPolynomialRingsEqPred366 : Prop :=
  ∀ g M : ℕ, IsMvpolyPolyMatrixLtPred6 g M → IsMatrixNeZeroPred14 g M → IsMatrixHasSumNormNeZeroPred g →
    IsMvpolyPolyIffPred38 g M

end Arithmetic2.AbelianHeights
