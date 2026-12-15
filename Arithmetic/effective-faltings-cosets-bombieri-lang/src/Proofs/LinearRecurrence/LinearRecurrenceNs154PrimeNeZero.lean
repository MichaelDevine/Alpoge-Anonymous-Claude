module
public import Proofs.WittSubspace.WittSubspaceNs82TargetCoeffSum4
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumIdeal

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

def IsPrimeNeZeroPred28 (k : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ n

open scoped Classical in
def cardAbsDef_2 (f : ℤ[X]) (k X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | IsPrimeNeZeroPred28 k (f.eval ((m : ℕ) : ℤ))}.card

def abelianHeightsDef_528 (f : ℤ[X]) (n : ℕ) : ℕ := {x ∈ Finset.range n | (n : ℤ) ∣ f.eval ((x : ℕ) : ℤ)}.card

def cardAbsDef_4 (f : ℤ[X]) (n X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card

def sumDef_456 (f : ℤ[X]) (k : ℕ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k

def IsPrimeExistsPred164 (f : ℤ[X]) (m : ℕ) : Prop :=
  f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ)

open scoped Classical in
def primeSpectrumIdealNormIdealDef_4 (f : ℤ[X]) (X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | IsPrimeExistsPred164 f m}.card

def polynomialRingsDef_652 (f : ℤ[X]) (S : Finset ℤ) : ℤ[X] := ∏ s ∈ S, f.comp (X + C s)

def IsLogCoprimeSeparableNeZeroPred (n : ℕ) (δ A : ℝ) : Prop :=
  ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
    (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries.coeffNatDegSumDef_18 g a b ≠ 0 →
      A * (1 + B) ≤ Real.log (max |(a : ℝ)| |(b : ℝ)|) →
        ((n : ℝ) - 1 - δ) * Real.log (max |(a : ℝ)| |(b : ℝ)|) ≤
          Real.log (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 g a b).natAbs)

end Arithmetic2.LinearRecurrenceNs154
