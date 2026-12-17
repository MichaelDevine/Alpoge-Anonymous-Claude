module
public import Proofs.Prime.PrimeFinsetSum
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

def primeDef_162 (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m

def primeLogDef_6 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤
      ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (auxDef_6870 p)}.ncard : ℝ)

def AuxNs4644 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (Nat.fib p : ZMod p) = 5 ^ (p / 2) ∧ 2 * (Nat.fib (p + 1) : ZMod p) = 1 + 5 ^ (p / 2)

def AuxNs6248 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ((5 : ZMod p) ^ (p / 2) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4)

def primeDef_77 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ Nat.fib (auxDef_6870 p)

def AuxNs5139 : Prop := AuxNs4644 → AuxNs6248 → primeDef_77

def AuxNs5114 : Prop :=
  ∀ n k : ℕ, 1 ≤ k →
    (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2]

def primeDef_45 : Prop :=
  ∀ p n k : ℕ, p.Prime → p ∣ Nat.fib n → ¬ p ^ 2 ∣ Nat.fib n → ¬ p ∣ k → ¬ p ^ 2 ∣ Nat.fib (n * k)

def auxDef_2956 : Prop := AuxNs5114 → primeDef_45

def auxDef_11569 : Prop :=
  primeDef_77 → primeDef_45 →
    ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → primeDef_162 p n → ¬ p ^ 2 ∣ Nat.fib (auxDef_6870 p)

def auxDef_2927 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / prodDef_62 (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ ε

def auxDef_2789 : Prop :=
  auxDef_6201 → (∀ ε : ℝ, 0 < ε → ∃ K, auxDef_6373 ε K) → auxDef_2927

def AuxNs5784 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, ¬ primeDef_162 p n) →
    prodDef_62 (Nat.fib n) ≤ ∏ l ∈ n.primeFactors, Nat.fib (n / l)

def AuxNs696 : Prop :=
  ∀ N : ℕ,
    ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}.ncard : ℝ) ≤
      16 / 21 * N

def AuxNs2011 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((1 + Real.sqrt 5) / 2) ^ n ≤ 3 * (Nat.fib n : ℝ) ∧
    (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n

def auxDef_12587 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ primeDef_162 p n}.ncard : ℝ)

def auxDef_11292 : Prop :=
  auxDef_2927 → AuxNs5784 → AuxNs696 → AuxNs2011 →
    auxDef_12587

def auxDef_9909 : Prop :=
  auxDef_12587 →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → primeDef_162 p n → ¬ p ^ 2 ∣ Nat.fib (auxDef_6870 p)) →
      AuxNs2011 → primeLogDef_6

end aux_sym_5167.AuxNs3164
