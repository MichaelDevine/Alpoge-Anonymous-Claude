module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

@[expose] public section

namespace Corollaries

open AbcStatement Real Polynomial

def IsAbsPropPred14 {A B : ℤ} : WittSubspaceStruct44 A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

def IsAbsPropPred28 {A B : ℤ} (S : Finset ℕ) : WittSubspaceStruct44 A B → Prop
  | .zero => False
  | .some x _ _ => ∀ p ∈ x.den.primeFactors, p ∈ S

def IsAbelianHeightsExistsPred220 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → ∀ P : WittSubspaceStruct44 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, IsAbsPropPred58 (n • P) → n.natAbs ≤ N

def IsAbelianHeightsEqPred894 : Prop := IsWittSubspaceExistsPred290 → IsLogAbsExistsPred8 → IsAbelianHeightsExistsPred220

def IsLogSumExistsPred4 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → ∀ P : WittSubspaceStruct44 A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), IsAbsPropPred28 S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / logAbsDef A B)

def IsAbelianHeightsEqPred642 : Prop := IsWittSubspaceExistsPred290 → Superelliptic → IsLogSumExistsPred4

def IsPrimeExistsPred90 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → ∀ P : WittSubspaceStruct44 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ IsAbsPropPred14 (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ IsAbsPropPred14 (m • P)

def IsAbelianHeightsEqPred648 : Prop :=
  IsWittSubspaceEqPred1198 → IsAbsExistsPred128 → IsAbelianHeightsEqPred894

def IsLogHeightLogSumExistsPred : Prop :=
  ∃ c : ℝ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + logAbsDef A B + ∑ p ∈ S, Real.log p)

def IsAbelianHeightsEqPred210 : Prop := Superelliptic → IsLogHeightLogSumExistsPred

def IsAbelianHeightsEqPred428 : Prop :=
  IsWittSubspaceEqPred1198 → IsAbsExistsPred128 → IsLogHeightLogSumExistsPred → IsWittSubspaceExistsPred290 → IsLogSumExistsPred4

def IsAbelianHeightsExistsPred88 : Prop :=
  ∀ (A B : ℤ) (x y : ℚ), y ^ 2 = x ^ 3 + A * x + B →
    ∃ b : ℕ, x.den = b ^ 2 ∧ ∃ w : ℤ, y * (b : ℚ) ^ 3 = w

def IsLogHeightLogExistsPred : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 →
    y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (naturalRadical x.den) + C * logAbsDef A B

def IsPrimeNeZeroPred30 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ p : ℕ, p.Prime → ∀ P Q : WittSubspaceStruct44 A B,
    p ∣ IsAbsPropPred14 P → p ∣ IsAbsPropPred14 Q → p ∣ IsAbsPropPred14 (-P) ∧ p ∣ IsAbsPropPred14 (P + Q)

def IsPrimeProdExistsPred2 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P → ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ IsAbsPropPred14 (n • P) → ∃ m : ℕ, 0 < m ∧ m < n ∧ p ∣ IsAbsPropPred14 (m • P)) →
      naturalRadical (IsAbsPropPred14 (n • P)) ^ 2 ∣ ∏ l ∈ n.primeFactors, IsAbsPropPred14 ((n / l) • P)

def IsAbelianHeightsEqPred518 : Prop := IsPrimeNeZeroPred30 → IsAbelianHeightsExistsPred88 → IsPrimeProdExistsPred2

def IsLogCardSumLePred : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ l ∈ n.primeFactors, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 3 / 4 ∧
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n

def IsAbelianHeightsEqPred514 : Prop :=
  IsWittSubspaceEqPred1198 → IsAbsExistsPred128 → IsLogHeightLogExistsPred → IsPrimeProdExistsPred2 → IsLogCardSumLePred →
    IsWittSubspaceExistsPred290 → IsPrimeExistsPred90

end Corollaries
