module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticEqPart3
public import Proofs.AbelianHeights.CorollariesAbsPred14
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart76

@[expose] public section

namespace Corollaries

open AbcStatement Real Polynomial

def IsCoprimeSeparableCoeffNeZeroPred6 (E : ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 3 → ∀ H : ℝ, 2 ≤ H →
    (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b → b * coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((3 : ℝ) - 1 - 1 / 16) ≤
        H ^ (E : ℝ) * (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def IsAbelianHeightsNeZeroPred26 (N : ℕ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → ∀ P : WittSubspaceStruct44 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, IsAbsPropPred58 (n • P) → n.natAbs ≤ N

def IsLogSumNeZeroPred2 (C : ℕ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → ∀ P : WittSubspaceStruct44 A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), IsAbsPropPred28 S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / logAbsDef A B)

def IsPrimeExistsPred146 (N : ℕ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → ∀ P : WittSubspaceStruct44 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ IsAbsPropPred14 (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ IsAbsPropPred14 (m • P)

def abelianHeightsDef_788 (K c : ℕ) : ℕ := (c + abelianHeightsDef_22) * abelianHeightsDef_488 K

def abelianHeightsDef_524 (K c : ℕ) : ℕ := (7 * c + abelianHeightsDef_22) * abelianHeightsDef_488 K

def abelianHeightsDef_630 (K E : ℕ) : ℕ := 2 * (8 * abelianHeightsDef_488 K * (2 * E + 20) + 1) + 1

def IsAbelianHeightsEqPred384 : Prop :=
  ∀ K c : ℕ, IsAbsNePred4 (1 / 50) K → IsCoreArithmeticEqPred524 c →
    IsAbelianHeightsNeZeroPred26 (abelianHeightsDef_788 K c)

def IsAbelianHeightsEqPred864 : Prop :=
  ∀ K c : ℕ, IsAbsNePred4 (1 / 50) K → PrimeSpectrumDiscrFinrankStruct18 1 3 {2} c →
    IsLogSumNeZeroPred2 (abelianHeightsDef_524 K c)

def IsAbelianHeightsEqPred790 : Prop :=
  ∀ K E : ℕ, IsAbsNePred4 (1 / 50) K → IsCoprimeSeparableCoeffNeZeroPred6 E →
    IsPrimeExistsPred146 (abelianHeightsDef_630 K E)

def IsComputableEqPred46 : Prop :=
  Computable₂ abelianHeightsDef_788 ∧ Computable₂ abelianHeightsDef_524 ∧
    Computable₂ abelianHeightsDef_630

def IsLogHeightLogSumNeZeroPred (c : ℝ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + logAbsDef A B + ∑ p ∈ S, Real.log p)

def IsLogHeightLogNeZeroPred (ε C : ℝ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (naturalRadical x.den) + C * logAbsDef A B

def IsAbelianHeightsEqPred632 : Prop :=
  ∀ c D : ℕ, IsWittSubspaceEqPred1198 → IsAbsNeZeroPred38 abelianHeightsDef_22 → IsAbelianHeightsNeZeroPred56 (1 / (D : ℝ)) →
    IsCoreArithmeticEqPred524 c → IsAbelianHeightsNeZeroPred26 ((c + abelianHeightsDef_22) * D)

def IsAbelianHeightsEqPred860 : Prop :=
  ∀ c : ℕ, PrimeSpectrumDiscrFinrankStruct18 1 3 {2} c → IsLogHeightLogSumNeZeroPred (2 * c)

def IsAbelianHeightsEqPred114 : Prop :=
  ∀ c D : ℕ, IsWittSubspaceEqPred1198 → IsAbsNeZeroPred38 abelianHeightsDef_22 →
    IsLogHeightLogSumNeZeroPred (2 * c) → IsAbelianHeightsNeZeroPred56 (1 / (D : ℝ)) →
      IsLogSumNeZeroPred2 ((7 * c + abelianHeightsDef_22) * D)

def IsAbelianHeightsEqPred34 : Prop :=
  ∀ E : ℕ, IsAbelianHeightsExistsPred88 → IsCoprimeSeparableCoeffNeZeroPred6 E → IsLogHeightLogNeZeroPred (1 / 16) (E + 2)

def IsAbelianHeightsEqPred946 : Prop :=
  ∀ D E : ℕ, IsWittSubspaceEqPred1198 → IsAbsNeZeroPred38 abelianHeightsDef_22 →
    IsLogHeightLogNeZeroPred (1 / 16) (E + 2) → IsPrimeProdExistsPred2 → IsLogCardSumLePred →
      IsAbelianHeightsNeZeroPred56 (1 / (D : ℝ)) →
        IsPrimeExistsPred146 (2 * (8 * D * (2 * E + 20) + 1) + 1)

end Corollaries
