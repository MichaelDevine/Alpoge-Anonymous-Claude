module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticEqPart3
public import Proofs.WittSubspace.CorollariesDetLogNorm

@[expose] public section

namespace Corollaries

open Real

def IsLogNormAbsNeZeroPred (C : ℝ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖wittSubspaceDef_58 A B v‖ - 4 * Real.log ‖v‖| ≤ C * logAbsDef A B

def IsDetLogNormNeZeroPred (C : ℝ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((matrixDef_144 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(wittSubspaceDef_58 A B)^[m] (v b)‖ +
          3 * j * C * logAbsDef A B)

def IsLogPrimeInjNeZeroPred (C : ℝ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → WittSubspaceStruct44 A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b ↦ (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ wittSubspaceDef_222 A B ∧
          ∀ b (i : ℕ), ¬ IsAbsPropPred18 p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, logHeightDef_4 (P b) + C * 4 ^ j * j * logAbsDef A B

def IsLogSumNeZeroPred4 (C : ℝ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    logAbsDef A B / 20 - C ≤ ∑ p ∈ IsPadicValLePred A B, Real.log p

def IsAbelianHeightsNeZeroPred74 (c J₀ : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B → J₀ ≤ logAbsDef A B →
    ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P → c * logAbsDef A B ≤ logHeightDef_4 P

def abelianHeightsDef_354 (H : ℕ) : ℕ := (abelianHeightsDef_88 (1 + abelianHeightsDef_22 * H) + 1) ^ 2

def IsAbelianHeightsNeZeroPred8 (g : ℕ → ℕ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ H : ℕ, logAbsDef A B ≤ H →
    ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P → 1 / (g H : ℝ) ≤ logHeightDef_4 P

def IsAbelianHeightsNeZeroPred22 (N : ℕ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    ∀ P : WittSubspaceStruct44 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def IsLogAbsExistsPred12 (C : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 ∧ IsPrimeDvdPred4 A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(wittSubspaceDef_222 A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ WittSubspaceStruct44 A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (abelianHeightsDef_798 A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def IsAbelianHeightsEqPred462 : Prop := IsLogNormAbsNeZeroPred abelianHeightsDef_254

def IsAbelianHeightsEqPred84 : Prop :=
  IsTendstoNeZeroPred → IsWittSubspaceExistsPred218 → IsCoprimeNeZeroPred2 → IsLogNormAbsNeZeroPred abelianHeightsDef_254 →
    IsAbsNeZeroPred38 abelianHeightsDef_22

def IsAbelianHeightsEqPred1052 : Prop :=
  IsLogNormAbsNeZeroPred abelianHeightsDef_254 → IsCoprimeNeZeroPred2 → IsDetLogNormNeZeroPred abelianHeightsDef_254

def IsAbelianHeightsEqPred160 : Prop :=
  IsTendstoNeZeroPred → IsWittSubspaceExistsPred218 → IsCoprimeNeZeroPred2 → IsDetLogNormNeZeroPred abelianHeightsDef_254 →
    IsPadicValDetPrimeNeZeroPred → IsDetNeZeroPred10 → IsDetPrimeNeZeroPred → IsPrimeCoprimeExistsPred10 →
      IsLogPrimeInjNeZeroPred abelianHeightsDef_668

def IsAbelianHeightsEqPred62 : Prop :=
  ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsLogSumNeZeroPred4 (abelianHeightsDef_782 K)

def IsAbelianHeightsEqPred374 : Prop :=
  ∀ K : ℕ, IsWittSubspaceNeZeroPred6 → IsLogPrimeInjNeZeroPred abelianHeightsDef_668 → IsPadicValPrimeNeZeroPred2 → IsPrimeNeZeroPred →
    IsLogSumNeZeroPred4 (abelianHeightsDef_782 K) →
      IsAbelianHeightsNeZeroPred74 (1 / (abelianHeightsDef_642 : ℝ)) (abelianHeightsDef_768 K)

def IsCardNeZeroPred10 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ H : ℕ, ∀ s : Finset (WittSubspaceStruct44 A B),
    (∀ P ∈ s, P.naiveHeight ≤ H) → s.card ≤ abelianHeightsDef_88 H

def IsAbelianHeightsEqPred520 : Prop :=
  IsAbsNeZeroPred38 abelianHeightsDef_22 → IsWittSubspaceNeZeroPred6 → IsCardNeZeroPred10 →
    IsAbelianHeightsNeZeroPred8 abelianHeightsDef_354

def IsAbelianHeightsEqPred876 : Prop :=
  ∀ K : ℕ, IsAbelianHeightsNeZeroPred74 (1 / (abelianHeightsDef_642 : ℝ)) (abelianHeightsDef_768 K) →
    IsAbelianHeightsNeZeroPred8 abelianHeightsDef_354 → IsAbelianHeightsNeZeroPred56 (coreArithmeticDef_2072 K)

def IsAbelianHeightsEqPred968 : Prop :=
  ∀ K : ℕ, IsWittSubspaceIffPred10 → IsAbsNeZeroPred38 abelianHeightsDef_22 → IsLogPrimeInjNeZeroPred abelianHeightsDef_668 →
    IsPrimeNeZeroPred18 → IsPadicValPrimeNeZeroPred2 → IsPrimeNeZeroPred →
      IsLogSumNeZeroPred4 (abelianHeightsDef_782 K) → IsCardNeZeroPred10 →
        IsAbelianHeightsNeZeroPred22 (abelianHeightsDef_462 K)

def IsAbelianHeightsEqPred904 : Prop :=
  ∀ N : ℕ, IsWittSubspaceNeZeroPred → IsWittSubspaceExistsPred230 → IsAbelianHeightsNeZeroPred22 N →
    IsAbelianHeightsNeZeroPred4 N

def IsAbelianHeightsEqPred216 : Prop :=
  ∀ N : ℕ, IsWittSubspaceExistsPred218 → IsAbelianHeightsNeZeroPred4 N →
    IsCardNeZeroPred2 (2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1)

def IsAbelianHeightsEqPred720 : Prop :=
  ∀ c D τ : ℕ, IsCoreArithmeticEqPred524 c → IsAbelianHeightsNeZeroPred56 (1 / (D : ℝ)) →
    IsAbsNeZeroPred38 abelianHeightsDef_22 → IsWittSubspaceNeZeroPred16 → IsWittSubspaceNeZeroPred6 →
      IsCardNeZeroPred2 τ →
        IsFinrankCardNeZeroPred (max (4 * (c + abelianHeightsDef_22) * D + 1) (τ ^ 2))

def IsAbelianHeightsEqPred926 : Prop :=
  ∀ c : ℝ, IsAbelianHeightsNeZeroPred56 c → IsLogAbsNeZeroPred4 (c / 6)

def IsLogEqPred14 : Prop :=
  IsAbelianHeightsNeZeroPred84 → IsAbelianHeightsExistsPred178 → IsLogAbsExistsPred12 (12 * Real.log 36)

def IsLogEqPred10 : Prop :=
  ∀ c : ℝ, IsAbelianHeightsNeZeroPred56 c → IsLogAbsExistsPred12 (12 * Real.log 36) → IsWittSubspaceEqPred1198 →
    IsLogHeightAbsExistsPred → IsLogAbsNeZeroPred (c / 78)

end Corollaries
