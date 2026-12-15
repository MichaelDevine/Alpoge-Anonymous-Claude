module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1038

@[expose] public section

namespace Corollaries

open AbcStatement

def IsPolynomialRingsEqPred1498 : Prop := ∀ m : ℕ, naturalRadical m = UniqueFactorizationMonoid.radical m

def IsPolynomialRingsNeZeroPred26 : Prop :=
  (∀ m n : ℕ, naturalRadical (m * n) ≤ naturalRadical m * naturalRadical n) ∧ (∀ m k : ℕ, 0 < k → naturalRadical (m ^ k) = naturalRadical m) ∧
    (∀ m : ℕ, 0 < m → naturalRadical m ≤ m) ∧ (∀ m n : ℕ, m ∣ n → n ≠ 0 → naturalRadical m ≤ naturalRadical n)

def IsPolynomialRingsLePred86 : Prop := ∀ k n : ℕ, IsArtinGaloisExistsPred114 k n → naturalRadical n ^ k ≤ n

def IsPrimeNeZeroPred6 : Prop :=
  ∀ m y : ℕ, m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) → naturalRadical m ≤ 4 ^ y

def IsPolynomialRingsLePred24 : Prop := ∀ ε K K' : ℝ, K ≤ K' → NaturalInequalityAt ε K → NaturalInequalityAt ε K'

def IsPolynomialRingsLePred110 : Prop :=
  ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → (1 : ℚ) / p + 1 / q + 1 / r < 1 →
    (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42

def IsPolyCoeffNatDegExistsPred14 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → ∃ R : Polynomial ℤ, R.natDegree ≤ P.natDegree - 2 ∧
    ∀ x : ℤ, (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1) * P.eval x =
      (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1)) ^ P.natDegree +
        R.eval (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1))

def IsPolynomialRingsNeZeroPred28 : Prop :=
  ∀ (c z : ℤ) (d n : ℕ), 2 ≤ d → c ≠ 0 → c * (Nat.factorial n : ℤ) = z ^ d → n < 2 * c.natAbs

def IsPolynomialRingsEqPred1368 : Prop :=
  ∀ n : ℕ, (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n

def IsPrimeNePred8 : Prop :=
  ∀ a n p : ℕ, 2 ≤ a → p.Prime → p ∣ a ^ n - 1 → ¬ p ^ 2 ∣ a ^ n - 1 →
    ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1

def IsCardExistsPred98 : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ h

def prodDef_132 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

def IsAbsNeZeroPred16 (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a + b + c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (coreArithmeticDef_1038 (a / (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))) : ℝ) ^
        (1 + ε)

def IsAbsNeZeroPred48 (ε K : ℝ) : Prop :=
  ∀ (A B x y : ℤ) (m n : ℕ), A ≠ 0 → B ≠ 0 → x ≠ 0 → y ≠ 0 → 1 ≤ m → 1 ≤ n →
    A * x ^ m - B * y ^ n ≠ 0 →
    (max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|) ^ (1 - (1 + ε) * ((1 : ℝ) / m + 1 / n)) ≤
      K * ((coreArithmeticDef_1038 (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|) ^ (1 + ε)

def IsAbsNeZeroPred2 (ε K : ℝ) : Prop :=
  ∀ (A B C u v w : ℤ) (p q r : ℕ), 1 ≤ p → 1 ≤ q → 1 ≤ r → A * B * C * u * v * w ≠ 0 →
    Int.gcd (Int.gcd u v) w = 1 → IsArtinGaloisExistsPred114 p u.natAbs → IsArtinGaloisExistsPred114 q v.natAbs → IsArtinGaloisExistsPred114 r w.natAbs →
    A * u + B * v = C * w →
    (max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|)) ^
        (1 - (1 + ε) * ((1 : ℝ) / p + 1 / q + 1 / r)) ≤ K * |(A : ℝ) * B * C| ^ (2 + ε)

def IsPolynomialRingsLePred112 (K : ℝ) : Prop :=
  ∀ x y : ℕ, 0 < x → x < y → (∀ i ≤ 2, naturalRadical (x + i) = naturalRadical (y + i)) → (y : ℝ) ≤ K ^ 2

def IsPolynomialRingsLePred116 (ε K : ℝ) : Prop :=
  ∀ n m : ℕ, Nat.factorial n + 1 = m ^ 2 → (m : ℝ) ≤ 2 * K * (4 : ℝ) ^ ((n : ℝ) * (1 + ε))

def IsAbsNeZeroPred12 (ε K : ℝ) : Prop :=
  ∀ (z r c : ℤ) (d n : ℕ), 1 ≤ d → z ≠ 0 → r ≠ 0 → c ≠ 0 → z ^ d + r = c * (Nat.factorial n : ℤ) →
    |(z : ℝ)| ^ d ≤ K * (|(z : ℝ)| * |(r : ℝ)| * |(c : ℝ)| * (4 : ℝ) ^ n) ^ (1 + ε)

def IsPolynomialRingsLePred152 (ε K : ℝ) : Prop :=
  ∀ a n : ℕ, 2 ≤ a → 1 ≤ n →
    (((a ^ n - 1) / prodDef_132 (a ^ n - 1) : ℕ) : ℝ) ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n)

def IsPrimeNcardAbsExistsPred (a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard : ℝ)

def IsPolynomialRingsLePred58 (K : ℝ) : Prop :=
  ∀ n : ℕ, IsPrimeEqZeroPred22 n → IsPrimeEqZeroPred22 (n + 1) → IsPrimeEqZeroPred22 (n + 2) → ((n + 1 : ℕ) : ℝ) ≤ K ^ 4

def IsAbsNeZeroPred72 (ε K : ℝ) : Prop :=
  ∀ (a : ℕ) (b : ℤ) (n : ℕ), 2 ≤ a → b ≠ 0 → (a : ℤ) ^ n + b ≠ 0 →
    (a : ℝ) ^ n ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * coreArithmeticDef_1038 ((a : ℤ) ^ n + b)) ^ (1 + ε)

def IsAbsNeZeroPred32 (ε K : ℝ) : Prop :=
  ∀ (b : ℤ) (n : ℕ), b ≠ 0 → (Nat.factorial n : ℤ) + b ≠ 0 →
    (Nat.factorial n : ℝ) ≤
      K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * coreArithmeticDef_1038 ((Nat.factorial n : ℤ) + b)) ^ (1 + ε)

def IsPolynomialRingsLePred88 (ε K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.fib n : ℝ) ^ 2 ≤ 4 * K * (30 * (Nat.fib n : ℝ) * naturalRadical (Nat.fib n)) ^ (1 + ε)

def IsSumLePred56 (K : ℝ) : Prop :=
  ∀ x y n q : ℕ, 2 ≤ x → 2 ≤ y → 3 ≤ n → 2 ≤ q → ∑ i ∈ Finset.range n, x ^ i = y ^ q →
    (x : ℝ) ^ n ≤ (4 * K) ^ 17

def IsCoprimeAbsLePred (ε K : ℝ) : Prop :=
  ∀ (a b k : ℕ) (q : ℤ), 2 ≤ b → b < a → a.Coprime b → 1 ≤ k →
    (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * (a : ℝ) * b) ^ (1 + ε)) ≤
      |((a : ℝ) / b) ^ k - q| ^ (1 + ε)

def IsPolynomialRingsLePred54 (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → naturalRadical a = naturalRadical (a + b) → ((a + b : ℕ) : ℝ) ≤ K * (b : ℝ) ^ (2 + ε)

def IsPolynomialRingsExistsPred282 (ε K : ℝ) : Prop :=
  ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b → (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) →
    ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε))

def IsPrimeCoprimeLePred (ε K : ℝ) : Prop :=
  ∀ v w t p : ℕ, 0 < v → 0 < w → v.Coprime w → p.Prime → p ^ t ∣ w →
    ((v + w : ℕ) : ℝ) ≤ K * ((naturalRadical (v * (v + w)) : ℝ) * p * ((w : ℝ) / (p : ℝ) ^ t)) ^ (1 + ε)

def IsPolynomialRingsLtPred138 : Prop :=
  IsPolynomialRingsNeZeroPred26 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → IsAbsNeZeroPred16 ε K

def IsPolynomialRingsLtPred50 : Prop :=
  IsPolynomialRingsNeZeroPred26 → ∀ ε K : ℝ, 0 < ε → IsAbsNeZeroPred16 ε K → IsAbsNeZeroPred48 ε K

def IsPolynomialRingsLtPred64 : Prop :=
  IsPolynomialRingsNeZeroPred26 → IsPolynomialRingsLePred86 → ∀ ε K : ℝ, 0 < ε → IsAbsNeZeroPred16 ε K → IsAbsNeZeroPred2 ε K

def IsPolynomialRingsEqPred168 : Prop := IsPolynomialRingsNeZeroPred26 → ∀ K : ℝ, NaturalInequalityAt (1 / 2) K → IsPolynomialRingsLePred112 K

def IsPolynomialRingsLtPred118 : Prop :=
  IsPolynomialRingsNeZeroPred26 → IsPrimeNeZeroPred6 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → IsPolynomialRingsLePred116 ε K

def IsPolynomialRingsLtPred46 : Prop :=
  IsPolynomialRingsNeZeroPred26 → IsPrimeNeZeroPred6 → ∀ ε K : ℝ, 0 < ε → IsAbsNeZeroPred16 ε K →
    IsAbsNeZeroPred12 ε K

def IsPolynomialRingsLePred178 : Prop :=
  IsPolynomialRingsNeZeroPred26 → IsPolynomialRingsLePred86 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → NaturalInequalityAt ε K → IsPolynomialRingsLePred152 ε K

def IsPolynomialRingsEqPred1376 : Prop :=
  IsPolynomialRingsNeZeroPred26 → IsPolynomialRingsLePred86 → ∀ K : ℝ, NaturalInequalityAt (1 / 6) K → IsPolynomialRingsLePred58 K

def IsPolynomialRingsLtPred42 : Prop :=
  IsPolynomialRingsNeZeroPred26 → ∀ ε K : ℝ, 0 < ε → IsAbsNeZeroPred16 ε K → IsAbsNeZeroPred72 ε K

def IsPolynomialRingsLtPred72 : Prop :=
  IsPolynomialRingsNeZeroPred26 → IsPrimeNeZeroPred6 → ∀ ε K : ℝ, 0 < ε → IsAbsNeZeroPred16 ε K → IsAbsNeZeroPred32 ε K

def IsPolynomialRingsLtPred74 : Prop :=
  IsPolynomialRingsNeZeroPred26 → IsPolynomialRingsEqPred1368 → ∀ ε K : ℝ, 0 < ε → IsAbsNeZeroPred16 ε K → IsPolynomialRingsLePred88 ε K

def IsPolynomialRingsEqPred1640 : Prop :=
  IsPolynomialRingsNeZeroPred26 → ∀ K : ℝ, NaturalInequalityAt (1 / 17) K → IsSumLePred56 K

def IsPolynomialRingsLePred148 : Prop :=
  IsPolynomialRingsNeZeroPred26 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → IsAbsNeZeroPred16 ε K → IsCoprimeAbsLePred ε K

def IsPolynomialRingsLtPred134 : Prop :=
  IsPolynomialRingsNeZeroPred26 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → IsPolynomialRingsLePred54 ε K

def IsPolynomialRingsLtPred66 : Prop :=
  IsPrimeNeZeroPred6 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → IsPolynomialRingsExistsPred282 ε K

def IsPolynomialRingsLtPred44 : Prop :=
  IsPolynomialRingsNeZeroPred26 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → IsPrimeCoprimeLePred ε K

def IsPolynomialRingsEqPred370 : Prop := IsPolynomialRingsEqPred1498 → IsCoreArithmeticIffPred14

def IsPolynomialRingsExistsPred18 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, IsAbsNeZeroPred48 ε K) → IsAbsExistsPred

def IsPolynomialRingsExistsPred152 : Prop := (∃ K, IsAbsNeZeroPred48 (1 / 11) K) → IsAbsNeZeroPred62

def IsPolynomialRingsExistsPred338 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, IsAbsNeZeroPred48 ε K) → IsCoreArithmeticExistsPred232

def IsPolynomialRingsExistsPred62 : Prop := IsPolynomialRingsLePred110 → (∃ K, IsAbsNeZeroPred2 (1 / 83) K) → IsAbsExistsPred318

def IsPolynomialRingsEqPred842 : Prop := IsAbsExistsPred318 → IsAbsExistsPred350

def IsPolynomialRingsExistsPred274 : Prop := (∃ K, IsAbsNeZeroPred2 (1 / 6) K) → IsAbsExistsPred198

def IsPolynomialRingsExistsPred104 : Prop := (∃ K, IsPolynomialRingsLePred112 K) → IsCoreArithmeticExistsPred138

def IsPolynomialRingsExistsPred44 : Prop := (∃ ε K : ℝ, IsPolynomialRingsLePred116 ε K) → IsAbsEqPred20

def IsPolynomialRingsExistsPred432 : Prop :=
  IsPolyCoeffNatDegExistsPred14 → IsPolynomialRingsNeZeroPred28 → (∀ ε : ℝ, 0 < ε → ∃ K, IsAbsNeZeroPred12 ε K) →
    IsPolyNatDegAbsLePred

def IsPolynomialRingsExistsPred262 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, IsPolynomialRingsLePred152 ε K) → ∀ a : ℕ, 2 ≤ a → IsPrimeNcardAbsExistsPred a

def IsPolynomialRingsLePred100 : Prop :=
  IsPrimeNePred8 → (∀ a : ℕ, 2 ≤ a → IsPrimeNcardAbsExistsPred a) → IsLogPrimeCardExistsPred2

def IsPolynomialRingsExistsPred240 : Prop := (∃ K, IsPolynomialRingsLePred58 K) → IsAbsEqPred18

def IsPolynomialRingsExistsPred492 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, IsAbsNeZeroPred72 ε K) → IsCoreArithmeticExistsPred190

def IsPolynomialRingsEqPred1088 : Prop := IsPolynomialRingsLePred86 → IsCoreArithmeticExistsPred190 → IsAbsNeZeroPred74

def IsPolynomialRingsExistsPred122 : Prop :=
  IsPolynomialRingsLePred86 → (∃ K, IsAbsNeZeroPred32 (1 / 4) K) → IsAbsNeZeroPred28

def IsPolynomialRingsExistsPred350 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, IsPolynomialRingsLePred88 ε K) → IsCoreArithmeticExistsPred268

def IsPolynomialRingsEqPred1652 : Prop := IsPolynomialRingsLePred86 → IsCoreArithmeticExistsPred268 → IsAbsEqPred32

def IsPolynomialRingsEqPred1074 : Prop := IsPolynomialRingsLePred86 → IsCoreArithmeticExistsPred268 → IsPrimeAbsExistsPred10

def IsPolynomialRingsExistsPred134 : Prop := (∃ K, IsSumLePred56 K) → IsAbsSumLePred40

def IsPolynomialRingsExistsPred448 : Prop := (∃ K, 0 < K ∧ IsCoprimeAbsLePred (1 / 4) K) → IsAbsExistsPred248

def IsPolynomialRingsEqPred132 : Prop := IsAbsExistsPred248 → IsCoreArithmeticExistsPred462

def IsPolynomialRingsExistsPred422 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, IsPolynomialRingsLePred54 ε K) → IsCoreArithmeticExistsPred252

def IsPolynomialRingsExistsPred206 : Prop := (∃ ε K : ℝ, 0 < ε ∧ IsPolynomialRingsExistsPred282 ε K) → IsExpPrimeCoprimeExistsPred

def IsPolynomialRingsEqPred92 : Prop := IsCardExistsPred98 → IsCoreArithmeticExistsPred190 → IsPrimeExistsPred108

end Corollaries
