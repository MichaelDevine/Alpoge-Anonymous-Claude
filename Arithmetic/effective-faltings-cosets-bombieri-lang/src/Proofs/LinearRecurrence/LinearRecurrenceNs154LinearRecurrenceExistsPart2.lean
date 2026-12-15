module
public import Proofs.AbelianHeights.LinearRecurrenceNs154FieldMvpolyPolyPrime
public import Proofs.ZetaLSeries.LinearRecurrenceNs154PrimeExistsPred162
public import Proofs.PolynomialRings.PolynomialRingsNs910PrimeDvdPred10

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

def IsLinearRecurrenceExistsPred32 : Prop := ∀ n t : ℕ, 2 ≤ n → ∃ A : ℝ, 0 ≤ A ∧ IsLogCoprimeSeparableNeZeroPred n (1 / ((t : ℝ) + 1)) A

def IsSeparableLePred4 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → sumDef_456 f k = Corollaries.PolynomialRingsNs910.polynomialRingsDef_606 f k

def IsLinearRecurrenceIffPred14 : Prop := ∀ n : ℤ, Squarefree n ↔ IsPrimeNeZeroPred28 2 n

def CoreArithmeticNs620 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 → ∀ k : ℕ, 2 ≤ k → ∀ X : ℕ,
    (cardAbsDef_2 f k X : ℝ) = sumDef_456 f k * X

def CoreArithmeticNs2516 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 →
    (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
      {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def IsPrimeCoprimeExistsPred14 : Prop :=
  ∀ f : ℤ[X], (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) → IsPrimeExistsPred162 f

def IsCoprimeSeparableCoeffExistsPred2 : Prop :=
  IsLinearRecurrenceExistsPred32 → ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * Corollaries.coeffNatDegSumDef_18 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤
          H ^ A * (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def CoreArithmeticNs3582 : Prop := IsLinearRecurrenceExistsPred32 → Corollaries.IsCoprimeSeparableNatDegExistsPred

end Arithmetic2.LinearRecurrenceNs154
