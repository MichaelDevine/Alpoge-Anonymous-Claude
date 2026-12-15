module
public import Proofs.LinearRecurrence.CorollariesPrimeSeparableCard
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

namespace Corollaries

open Polynomial ArtinGaloisNs2296

def linearRecurrenceDef_134 (K : ℕ → ℕ → ℕ → ℕ) (d H : ℕ) : ℕ :=
  2 * coreArithmeticDef_524 K d H 2 + 4

def linearRecurrenceDef_58 (d H : ℕ) : ℕ := 16 * 4 ^ (2 * coreArithmeticDef_1528 d H)

open scoped Classical in
def IsPrimeSeparableCardExistsPred4 (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) → ∀ N : ℕ, N₀ f.natDegree H ≤ N →
      (N : ℝ) / D f.natDegree H ≤
        ((Finset.Icc 1 N).filter fun n : ℕ ↦ IsMvpolyPolyPrimeNeZeroPred 2 (f.eval (n : ℤ))).card

def IsPrimeSeparableCardExistsPred (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
        (N : ℝ) / D f.natDegree H ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
          ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def IsLinearRecurrenceEqPred34 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegLePred18 (coreArithmeticDef_1662 K) →
    IsPrimeSeparableCoeffExistsPred2 →
      IsPrimeSeparableCardExistsPred (linearRecurrenceDef_134 K) fun d H ↦ d * linearRecurrenceDef_58 d H

def IsLinearRecurrenceEqPred70 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegLePred18 (coreArithmeticDef_1662 K) →
    IsPrimeSeparableCoeffExistsPred2 →
      IsPrimeSeparableCardExistsPred4 (linearRecurrenceDef_134 K) linearRecurrenceDef_58

def IsLinearRecurrenceEqPred90 : Prop :=
  ∀ N₀ D : ℕ → ℕ → ℕ, IsPrimeSeparableCardExistsPred4 N₀ D →
    IsPrimeSeparableCardExistsPred N₀ fun d H ↦ d * D d H

theorem linear_recurrence_prop_lem_92 (hL : IsLinearRecurrenceEqPred70)
    (hQ : IsLinearRecurrenceEqPred90) : IsLinearRecurrenceEqPred34 :=
  fun K hI hD ↦ hQ _ _ (hL K hI hD)

end Corollaries
