module
public import Proofs.Polynomial.PolyPrimeCoprime

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

def auxDef_12594 : Prop := ∀ m : ℕ, aux_sym_9553 m = UniqueFactorizationMonoid.radical m

def auxDef_6523 : Prop :=
  (∀ m n : ℕ, aux_sym_9553 (m * n) ≤ aux_sym_9553 m * aux_sym_9553 n) ∧ (∀ m k : ℕ, 0 < k → aux_sym_9553 (m ^ k) = aux_sym_9553 m) ∧
    (∀ m : ℕ, 0 < m → aux_sym_9553 m ≤ m) ∧ (∀ m n : ℕ, m ∣ n → n ≠ 0 → aux_sym_9553 m ≤ aux_sym_9553 n)

def auxDef_6201 : Prop := ∀ k n : ℕ, auxDef_3499 k n → aux_sym_9553 n ^ k ≤ n

def primeDef_30 : Prop :=
  ∀ m y : ℕ, m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) → aux_sym_9553 m ≤ 4 ^ y

def auxDef_1520 : Prop := ∀ ε K K' : ℝ, K ≤ K' → NaturalInequalityAtInternal ε K → NaturalInequalityAtInternal ε K'

def auxDef_7478 : Prop :=
  ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → (1 : ℚ) / p + 1 / q + 1 / r < 1 →
    (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42

def polyCoeffEvalDef_12 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → ∃ R : Polynomial ℤ, R.natDegree ≤ P.natDegree - 2 ∧
    ∀ x : ℤ, (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1) * P.eval x =
      (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1)) ^ P.natDegree +
        R.eval (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1))

def auxDef_7384 : Prop :=
  ∀ (c z : ℤ) (d n : ℕ), 2 ≤ d → c ≠ 0 → c * (Nat.factorial n : ℤ) = z ^ d → n < 2 * c.natAbs

def auxDef_11534 : Prop :=
  ∀ n : ℕ, (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n

def primeDef_146 : Prop :=
  ∀ a n p : ℕ, 2 ≤ a → p.Prime → p ∣ a ^ n - 1 → ¬ p ^ 2 ∣ a ^ n - 1 →
    ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1

def cardDef_92 : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ h

def prodDef_62 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

def auxDef_2722 (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a + b + c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (auxDef_4907 (a / (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))) : ℝ) ^
        (1 + ε)

def auxDef_9540 (ε K : ℝ) : Prop :=
  ∀ (A B x y : ℤ) (m n : ℕ), A ≠ 0 → B ≠ 0 → x ≠ 0 → y ≠ 0 → 1 ≤ m → 1 ≤ n →
    A * x ^ m - B * y ^ n ≠ 0 →
    (max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|) ^ (1 - (1 + ε) * ((1 : ℝ) / m + 1 / n)) ≤
      K * ((auxDef_4907 (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|) ^ (1 + ε)

def auxDef_1049 (ε K : ℝ) : Prop :=
  ∀ (A B C u v w : ℤ) (p q r : ℕ), 1 ≤ p → 1 ≤ q → 1 ≤ r → A * B * C * u * v * w ≠ 0 →
    Int.gcd (Int.gcd u v) w = 1 → auxDef_3499 p u.natAbs → auxDef_3499 q v.natAbs → auxDef_3499 r w.natAbs →
    A * u + B * v = C * w →
    (max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|)) ^
        (1 - (1 + ε) * ((1 : ℝ) / p + 1 / q + 1 / r)) ≤ K * |(A : ℝ) * B * C| ^ (2 + ε)

def auxDef_7514 (K : ℝ) : Prop :=
  ∀ x y : ℕ, 0 < x → x < y → (∀ i ≤ 2, aux_sym_9553 (x + i) = aux_sym_9553 (y + i)) → (y : ℝ) ≤ K ^ 2

def auxDef_7680 (ε K : ℝ) : Prop :=
  ∀ n m : ℕ, Nat.factorial n + 1 = m ^ 2 → (m : ℝ) ≤ 2 * K * (4 : ℝ) ^ ((n : ℝ) * (1 + ε))

def auxDef_2467 (ε K : ℝ) : Prop :=
  ∀ (z r c : ℤ) (d n : ℕ), 1 ≤ d → z ≠ 0 → r ≠ 0 → c ≠ 0 → z ^ d + r = c * (Nat.factorial n : ℤ) →
    |(z : ℝ)| ^ d ≤ K * (|(z : ℝ)| * |(r : ℝ)| * |(c : ℝ)| * (4 : ℝ) ^ n) ^ (1 + ε)

def auxDef_10695 (ε K : ℝ) : Prop :=
  ∀ a n : ℕ, 2 ≤ a → 1 ≤ n →
    (((a ^ n - 1) / prodDef_62 (a ^ n - 1) : ℕ) : ℝ) ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n)

def zmodPrimeDef_4 (a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard : ℝ)

def auxDef_4124 (K : ℝ) : Prop :=
  ∀ n : ℕ, primeDef_187 n → primeDef_187 (n + 1) → primeDef_187 (n + 2) → ((n + 1 : ℕ) : ℝ) ≤ K ^ 4

def auxDef_13173 (ε K : ℝ) : Prop :=
  ∀ (a : ℕ) (b : ℤ) (n : ℕ), 2 ≤ a → b ≠ 0 → (a : ℤ) ^ n + b ≠ 0 →
    (a : ℝ) ^ n ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * auxDef_4907 ((a : ℤ) ^ n + b)) ^ (1 + ε)

def auxDef_5634 (ε K : ℝ) : Prop :=
  ∀ (b : ℤ) (n : ℕ), b ≠ 0 → (Nat.factorial n : ℤ) + b ≠ 0 →
    (Nat.factorial n : ℝ) ≤
      K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * auxDef_4907 ((Nat.factorial n : ℤ) + b)) ^ (1 + ε)

def auxDef_6373 (ε K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.fib n : ℝ) ^ 2 ≤ 4 * K * (30 * (Nat.fib n : ℝ) * aux_sym_9553 (Nat.fib n)) ^ (1 + ε)

def finsetSumDef_75 (K : ℝ) : Prop :=
  ∀ x y n q : ℕ, 2 ≤ x → 2 ≤ y → 3 ≤ n → 2 ≤ q → ∑ i ∈ Finset.range n, x ^ i = y ^ q →
    (x : ℝ) ^ n ≤ (4 * K) ^ 17

def auxDef_5360 (ε K : ℝ) : Prop :=
  ∀ (a b k : ℕ) (q : ℤ), 2 ≤ b → b < a → a.Coprime b → 1 ≤ k →
    (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * (a : ℝ) * b) ^ (1 + ε)) ≤
      |((a : ℝ) / b) ^ k - q| ^ (1 + ε)

def auxDef_3629 (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → aux_sym_9553 a = aux_sym_9553 (a + b) → ((a + b : ℕ) : ℝ) ≤ K * (b : ℝ) ^ (2 + ε)

def auxDef_8007 (ε K : ℝ) : Prop :=
  ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b → (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) →
    ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε))

def primeCoprimeDef_2 (ε K : ℝ) : Prop :=
  ∀ v w t p : ℕ, 0 < v → 0 < w → v.Coprime w → p.Prime → p ^ t ∣ w →
    ((v + w : ℕ) : ℝ) ≤ K * ((aux_sym_9553 (v * (v + w)) : ℝ) * p * ((w : ℝ) / (p : ℝ) ^ t)) ^ (1 + ε)

def auxDef_11863 : Prop :=
  auxDef_6523 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAtInternal ε K → auxDef_2722 ε K

def auxDef_4144 : Prop :=
  auxDef_6523 → ∀ ε K : ℝ, 0 < ε → auxDef_2722 ε K → auxDef_9540 ε K

def auxDef_5182 : Prop :=
  auxDef_6523 → auxDef_6201 → ∀ ε K : ℝ, 0 < ε → auxDef_2722 ε K → auxDef_1049 ε K

def auxDef_1871 : Prop := auxDef_6523 → ∀ K : ℝ, NaturalInequalityAtInternal (1 / 2) K → auxDef_7514 K

def auxDef_9914 : Prop :=
  auxDef_6523 → primeDef_30 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAtInternal ε K → auxDef_7680 ε K

def auxDef_3741 : Prop :=
  auxDef_6523 → primeDef_30 → ∀ ε K : ℝ, 0 < ε → auxDef_2722 ε K →
    auxDef_2467 ε K

def auxDef_12019 : Prop :=
  auxDef_6523 → auxDef_6201 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → NaturalInequalityAtInternal ε K → auxDef_10695 ε K

def auxDef_11610 : Prop :=
  auxDef_6523 → auxDef_6201 → ∀ K : ℝ, NaturalInequalityAtInternal (1 / 6) K → auxDef_4124 K

def auxDef_3627 : Prop :=
  auxDef_6523 → ∀ ε K : ℝ, 0 < ε → auxDef_2722 ε K → auxDef_13173 ε K

def auxDef_5714 : Prop :=
  auxDef_6523 → primeDef_30 → ∀ ε K : ℝ, 0 < ε → auxDef_2722 ε K → auxDef_5634 ε K

def auxDef_6054 : Prop :=
  auxDef_6523 → auxDef_11534 → ∀ ε K : ℝ, 0 < ε → auxDef_2722 ε K → auxDef_6373 ε K

def auxDef_13809 : Prop :=
  auxDef_6523 → ∀ K : ℝ, NaturalInequalityAtInternal (1 / 17) K → finsetSumDef_75 K

def auxDef_10597 : Prop :=
  auxDef_6523 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → auxDef_2722 ε K → auxDef_5360 ε K

def auxDef_11009 : Prop :=
  auxDef_6523 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAtInternal ε K → auxDef_3629 ε K

def auxDef_5325 : Prop :=
  primeDef_30 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAtInternal ε K → auxDef_8007 ε K

def auxDef_3683 : Prop :=
  auxDef_6523 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAtInternal ε K → primeCoprimeDef_2 ε K

def auxDef_3588 : Prop := auxDef_12594 → auxDef_1080

def auxDef_355 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, auxDef_9540 ε K) → auxDef_31

def auxDef_4369 : Prop := (∃ K, auxDef_9540 (1 / 11) K) → auxDef_11891

def auxDef_9387 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, auxDef_9540 ε K) → auxDef_6028

def auxDef_1686 : Prop := auxDef_7478 → (∃ K, auxDef_1049 (1 / 83) K) → auxDef_11510

def auxDef_7426 : Prop := auxDef_11510 → auxDef_12940

def auxDef_7934 : Prop := (∃ K, auxDef_1049 (1 / 6) K) → auxDef_7074

def auxDef_3190 : Prop := (∃ K, auxDef_7514 K) → auxDef_3479

def auxDef_888 : Prop := (∃ ε K : ℝ, auxDef_7680 ε K) → auxDef_5479

def auxDef_11909 : Prop :=
  polyCoeffEvalDef_12 → auxDef_7384 → (∀ ε : ℝ, 0 < ε → ∃ K, auxDef_2467 ε K) →
    polyEvalDef_4

def auxDef_7713 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, auxDef_10695 ε K) → ∀ a : ℕ, 2 ≤ a → zmodPrimeDef_4 a

def auxDef_7147 : Prop :=
  primeDef_146 → (∀ a : ℕ, 2 ≤ a → zmodPrimeDef_4 a) → primeLogFinsetDef_4

def auxDef_7208 : Prop := (∃ K, auxDef_4124 K) → auxDef_4732

def auxDef_13565 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, auxDef_13173 ε K) → auxDef_4880

def auxDef_9312 : Prop := auxDef_6201 → auxDef_4880 → auxDef_13737

def auxDef_3553 : Prop :=
  auxDef_6201 → (∃ K, auxDef_5634 (1 / 4) K) → auxDef_4117

def auxDef_9701 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, auxDef_6373 ε K) → auxDef_6752

def auxDef_13891 : Prop := auxDef_6201 → auxDef_6752 → auxDef_9080

def auxDef_9235 : Prop := auxDef_6201 → auxDef_6752 → primeDef_169

def auxDef_3902 : Prop := (∃ K, finsetSumDef_75 K) → finsetSumDef_144

def auxDef_12241 : Prop := (∃ K, 0 < K ∧ auxDef_5360 (1 / 4) K) → auxDef_9077

def auxDef_1596 : Prop := auxDef_9077 → auxDef_12455

def auxDef_11658 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, auxDef_3629 ε K) → auxDef_6447

def auxDef_5977 : Prop := (∃ ε K : ℝ, 0 < ε ∧ auxDef_8007 ε K) → primeCoprimeExpDef

def auxDef_1362 : Prop := cardDef_92 → auxDef_4880 → primeDef_86

end AuxNs3019
