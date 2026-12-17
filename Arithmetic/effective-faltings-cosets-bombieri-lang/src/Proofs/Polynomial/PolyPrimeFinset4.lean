module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom41

@[expose] public section

namespace AuxNs3019

open Polynomial AuxNs5030

def polyPrimeFinsetDef_9 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
      c * N ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
        ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def auxDef_11683 : Prop := polyEvalDef_38 → polyPrimeFinsetDef_9

open scoped Classical in
def polyPrimeFinsetDef_4 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * N ≤ ((Finset.Icc 1 N).filter fun n : ℕ => primeDef_10 2 (f.eval (n : ℤ))).card

def auxDef_7324 : Prop :=
  polyDef_135 → polyPrimeEvalDef_12 → polyPrimeFinsetDef_4

def auxDef_9404 : Prop := polyPrimeFinsetDef_4 → polyPrimeFinsetDef_9

end AuxNs3019
