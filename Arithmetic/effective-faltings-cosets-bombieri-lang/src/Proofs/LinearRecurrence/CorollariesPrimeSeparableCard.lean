module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableLePred6

@[expose] public section

namespace Corollaries

open Polynomial ArtinGaloisNs2296

def IsPrimeSeparableCardExistsPred6 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
      c * N ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
        ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def IsLinearRecurrenceEqPred200 : Prop := IsSeparableNatDegAbsExistsPred8 → IsPrimeSeparableCardExistsPred6

open scoped Classical in
def IsPrimeSeparableCardExistsPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * N ≤ ((Finset.Icc 1 N).filter fun n : ℕ => IsMvpolyPolyPrimeNeZeroPred 2 (f.eval (n : ℤ))).card

def IsLinearRecurrenceEqPred122 : Prop :=
  IsSeparableLePred6 → IsPrimeSeparableIffPred4 → IsPrimeSeparableCardExistsPred2

def IsLinearRecurrenceEqPred164 : Prop := IsPrimeSeparableCardExistsPred2 → IsPrimeSeparableCardExistsPred6

end Corollaries
