module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmetic1702
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

def IsLogExistsPred2 : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n * Real.log n ≤ abelianHeightsDef_350 ((Nat.factorial n : ℤ) + b).natAbs

def IsCoreArithmeticExistsPred438 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n ≤ abelianHeightsDef_350 ((a : ℤ) ^ n + b).natAbs

def IsCoreArithmeticLePred68 : Prop := ∀ m : ℕ, naturalRadical m ≤ 4 ^ abelianHeightsDef_350 m

def IsLogLePred40 : Prop :=
  ∀ n : ℕ, (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n)

def CoreArithmeticNs2642 : Prop :=
  IsCoreArithmeticLePred68 → IsLogLePred40 → (∃ K, IsAbsNeZeroPred32 1 K) →
    IsLogExistsPred2

def IsCoreArithmeticEqPred516 : Prop := IsCoreArithmeticLePred68 → IsCoreArithmeticExistsPred190 → IsCoreArithmeticExistsPred438

end Arithmetic2.CoreArithmeticNs1844
