module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmetic1702
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

def IsNcardAbsExistsPred16 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1)}.ncard : ℝ) ≤ C * (x : ℝ) ^ ε

def IsAbsEqPred12 : Prop := {n : ℕ | IsArtinGaloisExistsPred114 3 n ∧ IsArtinGaloisExistsPred114 3 (n + 2)}.Finite

def CoreArithmeticNs3126 : Prop := ∀ n : ℕ, IsPrimeEqZeroPred22 n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3

def CoreArithmeticNs1522 : Prop :=
  ∀ a b c d a' c' : ℕ, 0 < a → 0 < b → 0 < d → d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 →
    d ^ 3 * c' ^ 2 = b ^ 3 * a' ^ 2 + 1 → a < a' → 2 * a ≤ a'

def IsNcardAbsExistsPred6 : Prop :=
  ∀ b d X : ℕ, 0 < b → 0 < d →
    {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1}.ncard ≤
      Nat.log 2 X + 1

def CombinatoricsGraphNs922 : Prop := CoreArithmeticNs1522 → IsNcardAbsExistsPred6

def CoreArithmeticNs3188 : Prop :=
  ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → ∀ n a b c d : ℕ, 0 < n → n = a ^ 2 * b ^ 3 →
    n + 1 = c ^ 2 * d ^ 3 → ((b * d : ℕ) : ℝ) ^ ((1 + ε) / 2) ≤ K * ((n + 1 : ℕ) : ℝ) ^ ε

def CombinatoricsGraphNs312 : Prop :=
  CoreArithmeticNs3126 → IsNcardAbsExistsPred6 → CoreArithmeticNs3188 → IsAbelianHeightsExistsPred226 → IsNcardAbsExistsPred16

def IsCoreArithmeticExistsPred154 : Prop := (∃ K, IsAbsNeZeroPred2 (1 / 10) K) → IsAbsEqPred12

end Arithmetic2.CoreArithmeticNs1844
