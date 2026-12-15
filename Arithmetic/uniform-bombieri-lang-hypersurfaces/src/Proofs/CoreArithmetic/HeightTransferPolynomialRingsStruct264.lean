import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

namespace Arithmetic2.HeightTransfer

open MilnorWood MilnorWood.Cone MilnorWood.PolynomialRingsNs966

def PolynomialRingsStruct264 : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℚ B]
  [Algebra.EssFiniteType ℚ B] [Algebra.FormallySmooth ℚ B], IsIntegrallyClosed B

def MvpolyPolyCardStruct16 : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B → IsIntegrallyClosed B →
  IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    (∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹) ∧ x ∉ O

def ValStruct42 : Prop := ∀ (n : ℕ) (X : CoreArithmeticNs2252 n) (A : Subalgebra ℚ X.K), A.FG → Algebra.FormallySmooth ℚ A →
  IsFractionRing A X.K → (∀ i, X.τ i ∈ A) → (∀ i, ∀ w ∈ A, X.D i w ∈ A) → ∀ φ ∉ A, ∃ O : ValuationSubring X.K,
    IsDivisorial n O ∧ (∀ w ∈ A, w ∈ O) ∧ φ ∉ O ∧ ∀ u, ((∀ l, O.valuation (u l) = 1) → matrixLinearDef_1496 X.D u ∈ O) ∧
      ∀ π, O.valuation π < 1 → π * matrixLinearDef_1496 X.D u ∈ O

def MatrixLinearNs2838 : Prop := PolynomialRingsStruct264 → MvpolyPolyCardStruct16 → IsMvpolyPolyPrimeExistsPred56 → ValStruct42

end Arithmetic2.HeightTransfer
