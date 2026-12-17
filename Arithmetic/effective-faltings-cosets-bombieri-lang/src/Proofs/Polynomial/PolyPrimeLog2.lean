module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real Polynomial

def auxDef_1567 {A B : ℤ} : auxDef_2138 A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

def finsetDef_169 {A B : ℤ} (S : Finset ℕ) : auxDef_2138 A B → Prop
  | .zero => False
  | .some x _ _ => ∀ p ∈ x.den.primeFactors, p ∈ S

def auxDef_10007 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → ∀ P : auxDef_2138 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, auxDef_12862 (n • P) → n.natAbs ≤ N

def auxDef_10801 : Prop := auxDef_12976 → logDef_65 → auxDef_10007

def logFinsetSumDef_6 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → ∀ P : auxDef_2138 A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), finsetDef_169 S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / logDef_64 A B)

def auxDef_7497 : Prop := auxDef_12976 → AuxNs3378 → logFinsetSumDef_6

def primeDef_76 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → ∀ P : auxDef_2138 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ auxDef_1567 (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ auxDef_1567 (m • P)

def auxDef_7610 : Prop :=
  auxDef_10552 → auxDef_4690 → auxDef_10801

def logFinsetSumDef_15 : Prop :=
  ∃ c : ℝ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + logDef_64 A B + ∑ p ∈ S, Real.log p)

def auxDef_2663 : Prop := AuxNs3378 → logFinsetSumDef_15

def auxDef_5103 : Prop :=
  auxDef_10552 → auxDef_4690 → logFinsetSumDef_15 → auxDef_12976 → logFinsetSumDef_6

def auxDef_4642 : Prop :=
  ∀ (A B : ℤ) (x y : ℚ), y ^ 2 = x ^ 3 + A * x + B →
    ∃ b : ℕ, x.den = b ^ 2 ∧ ∃ w : ℤ, y * (b : ℚ) ^ 3 = w

def logDef_109 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 →
    y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (aux_sym_9553 x.den) + C * logDef_64 A B

def primeDef_142 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ p : ℕ, p.Prime → ∀ P Q : auxDef_2138 A B,
    p ∣ auxDef_1567 P → p ∣ auxDef_1567 Q → p ∣ auxDef_1567 (-P) ∧ p ∣ auxDef_1567 (P + Q)

def primeProdDef_5 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P → ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ auxDef_1567 (n • P) → ∃ m : ℕ, 0 < m ∧ m < n ∧ p ∣ auxDef_1567 (m • P)) →
      aux_sym_9553 (auxDef_1567 (n • P)) ^ 2 ∣ ∏ l ∈ n.primeFactors, auxDef_1567 ((n / l) • P)

def auxDef_5918 : Prop := primeDef_142 → auxDef_4642 → primeProdDef_5

def cardSumDef_2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ l ∈ n.primeFactors, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 3 / 4 ∧
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n

def auxDef_5910 : Prop :=
  auxDef_10552 → auxDef_4690 → logDef_109 → primeProdDef_5 → cardSumDef_2 →
    auxDef_12976 → primeDef_76

end AuxNs3019
