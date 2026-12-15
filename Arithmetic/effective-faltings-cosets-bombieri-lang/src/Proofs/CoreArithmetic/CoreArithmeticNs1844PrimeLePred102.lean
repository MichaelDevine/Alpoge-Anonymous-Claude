module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmetic1702
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

def IsPrimeLePred102 (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m

def IsLogPrimeNcardExistsPred : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤
      ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p)}.ncard : ℝ)

def CoreArithmeticNs2710 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (Nat.fib p : ZMod p) = 5 ^ (p / 2) ∧ 2 * (Nat.fib (p + 1) : ZMod p) = 1 + 5 ^ (p / 2)

def CoreArithmeticNs3644 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ((5 : ZMod p) ^ (p / 2) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4)

def IsPrimeNePred4 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ Nat.fib (coreArithmeticDef_1434 p)

def CoreArithmeticNs3014 : Prop := CoreArithmeticNs2710 → CoreArithmeticNs3644 → IsPrimeNePred4

def CoreArithmeticNs2990 : Prop :=
  ∀ n k : ℕ, 1 ≤ k →
    (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2]

def IsPrimeDvdPred12 : Prop :=
  ∀ p n k : ℕ, p.Prime → p ∣ Nat.fib n → ¬ p ^ 2 ∣ Nat.fib n → ¬ p ∣ k → ¬ p ^ 2 ∣ Nat.fib (n * k)

def IsCoreArithmeticEqPred616 : Prop := CoreArithmeticNs2990 → IsPrimeDvdPred12

def IsCoreArithmeticNePred20 : Prop :=
  IsPrimeNePred4 → IsPrimeDvdPred12 →
    ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsPrimeLePred102 p n → ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p)

def IsCoreArithmeticExistsPred116 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / prodDef_132 (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ ε

def IsCoreArithmeticExistsPred108 : Prop :=
  IsPolynomialRingsLePred86 → (∀ ε : ℝ, 0 < ε → ∃ K, IsPolynomialRingsLePred88 ε K) → IsCoreArithmeticExistsPred116

def CoreArithmeticNs3400 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, ¬ IsPrimeLePred102 p n) →
    prodDef_132 (Nat.fib n) ≤ ∏ l ∈ n.primeFactors, Nat.fib (n / l)

def CoreArithmeticNs356 : Prop :=
  ∀ N : ℕ,
    ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}.ncard : ℝ) ≤
      16 / 21 * N

def CoreArithmeticNs1112 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((1 + Real.sqrt 5) / 2) ^ n ≤ 3 * (Nat.fib n : ℝ) ∧
    (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n

def IsNcardAbsExistsPred40 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsPrimeLePred102 p n}.ncard : ℝ)

def IsCoreArithmeticEqPred2404 : Prop :=
  IsCoreArithmeticExistsPred116 → CoreArithmeticNs3400 → CoreArithmeticNs356 → CoreArithmeticNs1112 →
    IsNcardAbsExistsPred40

def IsCoreArithmeticNePred14 : Prop :=
  IsNcardAbsExistsPred40 →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsPrimeLePred102 p n → ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p)) →
      CoreArithmeticNs1112 → IsLogPrimeNcardExistsPred

end Arithmetic2.CoreArithmeticNs1844
