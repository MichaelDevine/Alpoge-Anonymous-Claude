module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154PrimeNeZero

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

def absDef_56 (r : ℕ) (A : ℝ) : ℝ := 1 / (8 * r * (|A| + 1))

def LinearRecurrenceNs132 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l₀ : ℕ, ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) → ((polynomialRingsDef_652 f S).map (Int.castRingHom ℚ)).Separable

def CoreArithmeticNs2832 : Prop := ∀ (f : ℤ[X]) (S : Finset ℤ), (polynomialRingsDef_652 f S).natDegree = S.card * f.natDegree

def IsProdMemPred : Prop :=
  ∀ (f : ℤ[X]) (S : Finset ℤ) (m : ℤ), (polynomialRingsDef_652 f S).eval m = ∏ s ∈ S, f.eval (m + s)

def IsLogCardCoeffExistsPred : Prop :=
  ∀ (f : ℤ[X]) (J : ℕ), ∃ C : ℝ, ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((polynomialRingsDef_652 f S).coeff i : ℝ)|) ≤ C + J * f.natDegree * Real.log (1 + W)

def IsLinearRecurrenceEqPred54 : Prop := ∀ (g : ℤ[X]) (a : ℤ), Corollaries.coeffNatDegSumDef_18 g a 1 = g.eval a

def CoreArithmeticNs1668 : Prop :=
  ∀ (J : ℕ) (x : Fin J → ℤ) (p : Fin J → ℕ), (∀ i, (p i).Prime) → (∀ i, x i ≠ 0) → (∀ i, (p i : ℤ) ^ 2 ∣ x i) →
    AbcStatement.naturalRadical (∏ i, x i).natAbs * ∏ i, p i ≤ (∏ i, x i).natAbs

def IsSeparableNatDegAbsExistsPred4 : Prop :=
  ∀ (f : ℤ[X]) (A : ℝ) (l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    IsLogCoprimeSeparableNeZeroPred (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((polynomialRingsDef_652 f S).map (Int.castRingHom ℚ)).Separable) →
    ∃ M : ℕ, ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ absDef_56 f.natDegree A →
      ¬ (IsPrimeExistsPred164 f m ∧ IsPrimeExistsPred164 f (m + s) ∧ IsPrimeExistsPred164 f (m + t))

end Arithmetic2.LinearRecurrenceNs154
