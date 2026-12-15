module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

namespace Corollaries

open AbcStatement

def coreArithmeticDef_1038 (n : ℤ) : ℕ := naturalRadical n.natAbs

def IsPrimeEqZeroPred22 (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

def IsArtinGaloisExistsPred114 (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n

def IsCoreArithmeticExistsPred166 (n : ℕ) : Prop := ∃ x m : ℕ, 2 ≤ m ∧ n = x ^ m

def IsCoreArithmeticIffPred14 : Prop := IsAbelianHeightsExistsPred226 ↔ PlacedTensorLiouville.IsCoprimeExistsPred4

def IsAbsExistsPred : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|

def IsAbsNeZeroPred62 : Prop :=
  ∀ A B k : ℤ, A ≠ 0 → B ≠ 0 → k ≠ 0 →
    {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 2 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
      (s.2.2.1, s.2.2.2) ≠ (2, 2) ∧ A * (s.1 : ℤ) ^ s.2.2.1 - B * (s.2.1 : ℤ) ^ s.2.2.2 = k}.Finite

def IsCoreArithmeticExistsPred232 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ u v : ℕ, 0 < u → u < v → IsCoreArithmeticExistsPred166 u → IsCoreArithmeticExistsPred166 v →
    c * (v : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ (v : ℝ) - u

def IsAbsExistsPred318 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    {t : ℤ × ℤ × ℤ | ∃ (x y z : ℤ) (p q r : ℕ), 0 < p ∧ 0 < q ∧ 0 < r ∧
      (1 : ℚ) / p + 1 / q + 1 / r < 1 ∧ x * y * z ≠ 0 ∧ Int.gcd (Int.gcd x y) z = 1 ∧
      A * x ^ p + B * y ^ q = C * z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def IsAbsExistsPred350 : Prop :=
  {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧
    Nat.gcd (Nat.gcd x y) z = 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def IsAbsExistsPred198 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y z : ℤ,
    x * y * z ≠ 0 → Int.gcd (Int.gcd x y) z = 1 → A * x ^ n + B * y ^ n = C * z ^ n →
      |x * y * z| = 1

def IsCoreArithmeticExistsPred138 : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, naturalRadical (x + i) = naturalRadical (y + i)) → x = y

def IsPolyNatDegAbsLePred : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree →
    {s : ℤ × ℕ | P.eval s.1 = (Nat.factorial s.2 : ℤ)}.Finite

def IsAbsEqPred20 : Prop := {s : ℕ × ℕ | Nat.factorial s.1 + 1 = s.2 ^ 2}.Finite

def IsLogPrimeCardExistsPred2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤ (((Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card : ℝ)

def IsAbsEqPred18 : Prop := {n : ℕ | IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1) ∧ IsPrimeEqZeroPred22 (n + 2)}.Finite

def IsCoreArithmeticExistsPred190 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (a : ℤ) ^ n + b ≠ 0 → c * (a : ℝ) ^ ((n : ℝ) * (1 - δ)) ≤ coreArithmeticDef_1038 ((a : ℤ) ^ n + b)

def IsAbsNeZeroPred74 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → {n : ℕ | IsPrimeEqZeroPred22 ((a : ℤ) ^ n + b).natAbs}.Finite

def IsAbsNeZeroPred28 : Prop :=
  ∀ b : ℤ, b ≠ 0 → {n : ℕ | IsPrimeEqZeroPred22 ((Nat.factorial n : ℤ) + b).natAbs}.Finite

def IsCoreArithmeticExistsPred268 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (Nat.fib n : ℝ) ^ (1 - δ) ≤ naturalRadical (Nat.fib n)

def IsAbsEqPred32 : Prop := {n : ℕ | IsPrimeEqZeroPred22 (Nat.fib n)}.Finite

def IsPrimeAbsExistsPred10 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite

def IsAbsSumLePred40 : Prop :=
  {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 3 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
    ∑ i ∈ Finset.range s.2.2.1, s.1 ^ i = s.2.1 ^ s.2.2.2}.Finite

def IsAbsExistsPred248 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℤ, ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q|

def IsCoreArithmeticExistsPred462 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k

def IsCoreArithmeticExistsPred252 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ a b : ℕ, 0 < a → 0 < b → naturalRadical a = naturalRadical (a + b) →
    κ * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ b

def IsExpPrimeCoprimeExistsPred : Prop :=
  ∃ C : ℝ, ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) → ((a + b : ℕ) : ℝ) ≤ Real.exp (C * y)

def IsPrimeExistsPred108 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p

def IsCoreArithmeticEqPred594 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred

def IsCoreArithmeticEqPred1794 : Prop := IsAbelianHeightsExistsPred226 → IsAbsNeZeroPred62

def IsCoreArithmeticEqPred1520 : Prop := IsAbelianHeightsExistsPred226 → IsCoreArithmeticExistsPred232

def IsCoreArithmeticEqPred800 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred318

def IsCoreArithmeticEqPred2552 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred350

def IsCoreArithmeticEqPred672 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred198

def IsCoreArithmeticEqPred1160 : Prop := IsAbelianHeightsExistsPred226 → IsCoreArithmeticExistsPred138

def IsCoreArithmeticEqPred886 : Prop := IsAbelianHeightsExistsPred226 → IsPolyNatDegAbsLePred

def IsCoreArithmeticEqPred518 : Prop := IsAbelianHeightsExistsPred226 → IsAbsEqPred20

def IsCoreArithmeticEqPred554 : Prop := IsAbelianHeightsExistsPred226 → IsLogPrimeCardExistsPred2

def IsCoreArithmeticEqPred582 : Prop := IsAbelianHeightsExistsPred226 → IsAbsEqPred18

def IsCoreArithmeticEqPred1918 : Prop := IsAbelianHeightsExistsPred226 → IsCoreArithmeticExistsPred190

def IsCoreArithmeticEqPred408 : Prop := IsAbelianHeightsExistsPred226 → IsAbsNeZeroPred74

def IsCoreArithmeticEqPred68 : Prop := IsAbelianHeightsExistsPred226 → IsAbsNeZeroPred28

def IsCoreArithmeticEqPred2332 : Prop := IsAbelianHeightsExistsPred226 → IsCoreArithmeticExistsPred268

def IsCoreArithmeticEqPred1656 : Prop := IsAbelianHeightsExistsPred226 → IsAbsEqPred32

def IsCoreArithmeticEqPred1478 : Prop := IsAbelianHeightsExistsPred226 → IsPrimeAbsExistsPred10

def IsCoreArithmeticEqPred2436 : Prop := IsAbelianHeightsExistsPred226 → IsAbsSumLePred40

def IsCoreArithmeticEqPred2888 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred248

def IsCoreArithmeticEqPred1936 : Prop := IsAbelianHeightsExistsPred226 → IsCoreArithmeticExistsPred462

def IsCoreArithmeticEqPred1846 : Prop := IsAbelianHeightsExistsPred226 → IsCoreArithmeticExistsPred252

def IsCoreArithmeticEqPred1198 : Prop := IsAbelianHeightsExistsPred226 → IsExpPrimeCoprimeExistsPred

def IsCoreArithmeticEqPred2696 : Prop := IsAbelianHeightsExistsPred226 → IsPrimeExistsPred108

end Corollaries
