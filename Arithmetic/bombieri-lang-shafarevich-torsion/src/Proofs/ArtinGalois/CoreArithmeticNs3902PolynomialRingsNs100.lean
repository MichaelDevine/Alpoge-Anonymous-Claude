import Proofs.AbelianHeights.BirationalCaseFunctionField

noncomputable section

open MvPolynomial ProjectiveVarieties.SmoothCase ProjectiveVarieties.BirationalCase

namespace ProjectiveVarieties.CoreArithmeticNs3902

def PolynomialRingsNs100 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IsModel n d a b I →
    IsMvpolyPolyIdealExistsPred192 I → (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → IsMvpolyPolyExistsPred292 n O I) →
      ∃ g : GL (Fin N) K, move g I ∈ s

def Torsion2 : Prop := ∀ a, 0 < a → PolynomialRingsNs100 a 0

def IsMvpolyPolyIdealLtPred16 : Prop := ∀ a b, 0 < a → 0 < b → PolynomialRingsNs100 a b

def ArtinGaloisNs20 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (T : Finset K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x → GT.GeneralType K R) ∧
      ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → IsMvpolyPolyExistsPred292 n O I

def General : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, ArtinGaloisNs20 n d T I → ∃ J ∈ s, Birational K I J

end ProjectiveVarieties.CoreArithmeticNs3902
