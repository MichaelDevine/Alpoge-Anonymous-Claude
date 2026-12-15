module
public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

def IsCoprimeEqZeroPred : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f →
    wittSubspaceDef_632 f 0 = 0 ∧ wittSubspaceDef_632 f 1 = 1 ∧
    ∀ m n : ℕ, m.Coprime n → wittSubspaceDef_632 f (m * n) = wittSubspaceDef_632 f m * wittSubspaceDef_632 f n

def IsCoreArithmeticEqPred668 : Prop :=
  IsCoprimeLePred16 → IsCoreArithmeticNeZeroPred4 → IsAbsLePred124 → IsCoprimeEqZeroPred

def IsPrimeEqZeroPred12 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ,
    (wittSubspaceDef_1056 p 1 A B : ℝ) =
      -(wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p 2 A B) + wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 1 2 A B)) ∧
    wittSubspaceDef_1056 p 2 A B = 0 ∧
    ∀ k : ℕ, 1 ≤ k → (wittSubspaceDef_1056 p (k + 2) A B : ℝ) =
      wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p (k + 1) A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p (k + 2) A B) +
      (if 5 ≤ k then
        wittSubspaceDef_934 (IsAbsDvdPred p (k - 4) A B) - wittSubspaceDef_934 (IsAbsDvdPred p (k - 3) A B)
      else 0) + absDef_376 p A B k

def IsPrimeLePred78 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    wittSubspaceDef_632 f p = -1 / (p : ℝ) ^ 2 ∧
    ∀ k : ℕ, wittSubspaceDef_632 f (p ^ (k + 2)) = IsWittSubspaceEqZeroPred8 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6)

def IsCoreArithmeticEqPred1072 : Prop := IsPrimeEqZeroPred12 → IsPrimeLePred8 → IsConvexMeasureLePred82 → IsPrimeLePred34 → IsPrimeLePred78

def IsDerivCoeffNormExistsPred : Prop :=
  ∀ p : ℕ, 5 ≤ p →
    (∀ k : ℕ, 0 ≤ IsWittSubspaceEqZeroPred8 p k ∧ IsWittSubspaceEqZeroPred8 p k ≤ 3 / (p : ℝ) ^ (k + 1)) ∧
    HasSum (fun k : ℕ => IsWittSubspaceEqZeroPred8 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6))
      (wittSubspaceDef_958 p - 1 + 1 / (p : ℝ) ^ 2) ∧ 1 ≤ wittSubspaceDef_958 p

def IsCoreArithmeticLePred504 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    wittSubspaceDef_632 f p = -1 ∧ (∀ k : ℕ, wittSubspaceDef_632 f (p ^ (k + 2)) = wittSubspaceDef_638 f p k) ∧
    (∀ k : ℕ, 0 ≤ wittSubspaceDef_638 f p k ∧
      wittSubspaceDef_638 f p k ≤ (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6)) ∧ 0 < wittSubspaceDef_638 f p 0

def IsCoreArithmeticEqPred1616 : Prop := IsConvexMeasureLePred72 → IsCoreArithmeticLePred504

def IsHasSumPrimeAbsLePred : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    HasSum (fun e : ℕ => wittSubspaceDef_632 f (p ^ e)) (wittSubspaceDef_958 p) ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |wittSubspaceDef_632 f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      1 + 20 * (p : ℝ) ^ (-(13 : ℝ) / 12)

def IsCoreArithmeticEqPred1600 : Prop := IsPrimeLePred78 → IsDerivCoeffNormExistsPred → IsHasSumPrimeAbsLePred

def IsHasSumAbsSumLePred : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    HasSum (fun e : ℕ => wittSubspaceDef_632 f (p ^ e)) (sumDef_318 f p) ∧ 0 < sumDef_318 f p ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |wittSubspaceDef_632 f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      (p : ℝ) ^ 17

def IsCoreArithmeticEqPred1732 : Prop := IsCoreArithmeticLePred504 → IsHasSumAbsSumLePred

def IsAbsSumLePred42 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f → ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, |wittSubspaceDef_632 f n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ wittSubspaceDef_176

def IsCoreArithmeticEqPred236 : Prop :=
  IsCoprimeEqZeroPred → SumProdStruct12 → IsHasSumPrimeAbsLePred → IsHasSumAbsSumLePred → IsAbsSumLePred42

def IsPrimeAbsSumLePred : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f →
    Multipliable (fun p : Nat.Primes => polynomialRingsDef_60 f p) ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, wittSubspaceDef_632 f n - ∏' p : Nat.Primes, polynomialRingsDef_60 f p| ≤
        wittSubspaceDef_176 * Y ^ (-(1 : ℝ) / 36)

def IsCoreArithmeticEqPred2462 : Prop :=
  IsCoprimeEqZeroPred → IsAbsSumLePred42 → IsHasSumPrimeAbsLePred → IsHasSumAbsSumLePred → IsPrimeAbsSumLePred

def IsCoreArithmeticEqPred2628 : Prop :=
  IsPrimeAbsSumLePred → IsDerivCoeffNormExistsPred → IsHasSumAbsSumLePred → IsConvexMeasureNePred4 → IsPrimeLtPred8

def IsCoreArithmeticEqPred2808 : Prop :=
  IsPrimeAbsSumLePred → IsConvexMeasureNePred4 → ∀ C₁ C₂ : ℕ → ℕ, IsCardNeZeroPred18 C₂ → IsCardAbsNeZeroPred4 C₁ →
    IsCardAbsSumIffPred C₁ C₂ → IsNcardAbsLePred16 (wittSubspaceDef_334 C₁ C₂)

def IsCoreArithmeticLtPred50 : Prop :=
  0 < wittSubspaceDef_868 → IsNcardAbsExistsPred32 → IsNcardLtPred

def IsCoreArithmeticEqPred1588 : Prop := IsComputableEqPred80 → IsComputableEqPred150

end Corollaries.ConductorCount
