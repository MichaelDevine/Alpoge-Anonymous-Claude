module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

def auxDef_4907 (n : ℤ) : ℕ := aux_sym_9553 n.natAbs

def primeDef_187 (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

def auxDef_3499 (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n

def auxDef_4383 (n : ℕ) : Prop := ∃ x m : ℕ, 2 ≤ m ∧ n = x ^ m

def auxDef_1080 : Prop := aux_decl_844 ↔ aux_sym_4249.coprimeDef_4

def auxDef_31 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|

def auxDef_11891 : Prop :=
  ∀ A B k : ℤ, A ≠ 0 → B ≠ 0 → k ≠ 0 →
    {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 2 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
      (s.2.2.1, s.2.2.2) ≠ (2, 2) ∧ A * (s.1 : ℤ) ^ s.2.2.1 - B * (s.2.1 : ℤ) ^ s.2.2.2 = k}.Finite

def auxDef_6028 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ u v : ℕ, 0 < u → u < v → auxDef_4383 u → auxDef_4383 v →
    c * (v : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ (v : ℝ) - u

def auxDef_11510 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    {t : ℤ × ℤ × ℤ | ∃ (x y z : ℤ) (p q r : ℕ), 0 < p ∧ 0 < q ∧ 0 < r ∧
      (1 : ℚ) / p + 1 / q + 1 / r < 1 ∧ x * y * z ≠ 0 ∧ Int.gcd (Int.gcd x y) z = 1 ∧
      A * x ^ p + B * y ^ q = C * z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def auxDef_12940 : Prop :=
  {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧
    Nat.gcd (Nat.gcd x y) z = 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def auxDef_7074 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y z : ℤ,
    x * y * z ≠ 0 → Int.gcd (Int.gcd x y) z = 1 → A * x ^ n + B * y ^ n = C * z ^ n →
      |x * y * z| = 1

def auxDef_3479 : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, aux_sym_9553 (x + i) = aux_sym_9553 (y + i)) → x = y

def polyEvalDef_4 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree →
    {s : ℤ × ℕ | P.eval s.1 = (Nat.factorial s.2 : ℤ)}.Finite

def auxDef_5479 : Prop := {s : ℕ × ℕ | Nat.factorial s.1 + 1 = s.2 ^ 2}.Finite

def primeLogFinsetDef_4 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤ (((Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card : ℝ)

def auxDef_4732 : Prop := {n : ℕ | primeDef_187 n ∧ primeDef_187 (n + 1) ∧ primeDef_187 (n + 2)}.Finite

def auxDef_4880 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (a : ℤ) ^ n + b ≠ 0 → c * (a : ℝ) ^ ((n : ℝ) * (1 - δ)) ≤ auxDef_4907 ((a : ℤ) ^ n + b)

def auxDef_13737 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → {n : ℕ | primeDef_187 ((a : ℤ) ^ n + b).natAbs}.Finite

def auxDef_4117 : Prop :=
  ∀ b : ℤ, b ≠ 0 → {n : ℕ | primeDef_187 ((Nat.factorial n : ℤ) + b).natAbs}.Finite

def auxDef_6752 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (Nat.fib n : ℝ) ^ (1 - δ) ≤ aux_sym_9553 (Nat.fib n)

def auxDef_9080 : Prop := {n : ℕ | primeDef_187 (Nat.fib n)}.Finite

def primeDef_169 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite

def finsetSumDef_144 : Prop :=
  {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 3 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
    ∑ i ∈ Finset.range s.2.2.1, s.1 ^ i = s.2.1 ^ s.2.2.2}.Finite

def auxDef_9077 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℤ, ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q|

def auxDef_12455 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k

def auxDef_6447 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ a b : ℕ, 0 < a → 0 < b → aux_sym_9553 a = aux_sym_9553 (a + b) →
    κ * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ b

def primeCoprimeExpDef : Prop :=
  ∃ C : ℝ, ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) → ((a + b : ℕ) : ℝ) ≤ Real.exp (C * y)

def primeDef_86 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p

def auxDef_2883 : Prop := aux_decl_844 → auxDef_31

def auxDef_8327 : Prop := aux_decl_844 → auxDef_11891

def auxDef_7200 : Prop := aux_decl_844 → auxDef_6028

def auxDef_3838 : Prop := aux_decl_844 → auxDef_11510

def auxDef_12008 : Prop := aux_decl_844 → auxDef_12940

def auxDef_3199 : Prop := aux_decl_844 → auxDef_7074

def auxDef_5473 : Prop := aux_decl_844 → auxDef_3479

def auxDef_4188 : Prop := aux_decl_844 → polyEvalDef_4

def auxDef_2516 : Prop := aux_decl_844 → auxDef_5479

def auxDef_2692 : Prop := aux_decl_844 → primeLogFinsetDef_4

def auxDef_2840 : Prop := aux_decl_844 → auxDef_4732

def auxDef_9051 : Prop := aux_decl_844 → auxDef_4880

def auxDef_1999 : Prop := aux_decl_844 → auxDef_13737

def auxDef_462 : Prop := aux_decl_844 → auxDef_4117

def auxDef_11012 : Prop := aux_decl_844 → auxDef_6752

def auxDef_7703 : Prop := aux_decl_844 → auxDef_9080

def auxDef_6995 : Prop := aux_decl_844 → primeDef_169

def auxDef_11420 : Prop := aux_decl_844 → finsetSumDef_144

def auxDef_13452 : Prop := aux_decl_844 → auxDef_9077

def auxDef_9167 : Prop := aux_decl_844 → auxDef_12455

def auxDef_8605 : Prop := aux_decl_844 → auxDef_6447

def auxDef_5657 : Prop := aux_decl_844 → primeCoprimeExpDef

def auxDef_12544 : Prop := aux_decl_844 → primeDef_86

end AuxNs3019
