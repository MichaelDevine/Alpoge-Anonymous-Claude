module
public import Proofs.AbelianHeights.CorollariesAbelianHeights656
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries

open Real

def IsCoreArithmeticEqPred524 (c : ℕ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def IsAbelianHeightsNeZeroPred56 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P → c * logAbsDef A B ≤ logHeightDef_4 P

def IsCardNeZeroPred2 (N : ℕ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ s : Finset (WittSubspaceStruct44 A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def IsAbsNeZeroPred38 (C₀ : ℝ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P : WittSubspaceStruct44 A B,
    |logHeightDef_4 P - P.naiveHeight| ≤ C₀ * logAbsDef A B

def IsFinrankCardNeZeroPred (C₀ : ℕ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    ∀ G : AddSubgroup (WittSubspaceStruct44 A B), G.FG → ∀ s : Finset (WittSubspaceStruct44 A B),
      (∀ P ∈ s, P ∈ G ∧ IsAbsPropPred58 P) → s.card ≤ C₀ ^ (1 + Module.finrank ℤ G)

def IsLogAbsNeZeroPred4 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → IsPrimeDvdPred4 A B →
    ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(wittSubspaceDef_222 A B : ℝ)| ≤ logHeightDef_4 P

def IsAbelianHeightsNeZeroPred4 (N : ℕ) : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ P : WittSubspaceStruct44 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def IsLogAbsNeZeroPred (c : ℝ) : Prop :=
  0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ abelianHeightsDef_656 P

def abelianHeightsDef_254 : ℕ := 15

def abelianHeightsDef_22 : ℕ := 8

def abelianHeightsDef_668 : ℕ := 26 + 3 * abelianHeightsDef_254

def abelianHeightsDef_782 (K : ℕ) : ℕ := 7 * K + 160

def abelianHeightsDef_550 : ℕ := 41 + 160 * abelianHeightsDef_668

def abelianHeightsDef_140 : ℕ := 4 ^ abelianHeightsDef_550 * (4 ^ abelianHeightsDef_550 - 1) / 2

def sumDef_558 : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (abelianHeightsDef_550 + 1)), ((i + 1) * (58).factorial) ^ 2

def abelianHeightsDef_642 : ℕ := 2 * (4 ^ (abelianHeightsDef_550 + 1) - 1) * sumDef_558

def abelianHeightsDef_768 (K : ℕ) : ℕ := 2 * abelianHeightsDef_140 * abelianHeightsDef_782 K

def abelianHeightsDef_88 (H : ℕ) : ℕ := 7 * 9 ^ H

def abelianHeightsDef_80 (K : ℕ) : ℕ :=
  (abelianHeightsDef_88 (1 + abelianHeightsDef_22 * abelianHeightsDef_768 K) + 1) ^ 2 * (abelianHeightsDef_768 K + 1)

def abelianHeightsDef_488 (K : ℕ) : ℕ := max abelianHeightsDef_642 (abelianHeightsDef_80 K)

noncomputable def coreArithmeticDef_2072 (K : ℕ) : ℝ := 1 / (abelianHeightsDef_488 K : ℝ)

noncomputable def abelianHeightsDef_46 (K : ℕ) : ℝ := coreArithmeticDef_2072 K / 6

noncomputable def abelianHeightsDef_420 (K : ℕ) : ℝ := coreArithmeticDef_2072 K / 78

def abelianHeightsDef_612 : ℕ := 160 * abelianHeightsDef_668 + 2

def abelianHeightsDef_614 (K : ℕ) : ℕ := 20 * 4 ^ (abelianHeightsDef_612 - 1) * abelianHeightsDef_782 K

def abelianHeightsDef_462 (K : ℕ) : ℕ :=
  max ((58).factorial * (2 * 4 ^ abelianHeightsDef_612))
    (abelianHeightsDef_88 (abelianHeightsDef_22 * abelianHeightsDef_614 K))

def abelianHeightsDef_252 (K : ℕ) : ℕ :=
  2 * ((abelianHeightsDef_462 K + 1) * (abelianHeightsDef_462 K + 1) * (2 * 4 ^ abelianHeightsDef_462 K)) + 1

def abelianHeightsDef_842 (K c : ℕ) : ℕ :=
  max (4 * (c + abelianHeightsDef_22) * abelianHeightsDef_488 K + 1) (abelianHeightsDef_252 K ^ 2)

def IsAbelianHeightsEqPred524 : Prop :=
  ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsAbelianHeightsNeZeroPred56 (coreArithmeticDef_2072 K)

def IsAbelianHeightsEqPred696 : Prop :=
  ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsLogAbsNeZeroPred4 (abelianHeightsDef_46 K)

def IsAbelianHeightsEqPred510 : Prop :=
  ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsAbelianHeightsNeZeroPred4 (abelianHeightsDef_462 K)

def IsAbelianHeightsEqPred28 : Prop :=
  ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsCardNeZeroPred2 (abelianHeightsDef_252 K)

def IsAbelianHeightsEqPred526 : Prop :=
  ∀ K c : ℕ, IsAbsNePred4 (1 / 50) K → IsCoreArithmeticEqPred524 c →
    IsFinrankCardNeZeroPred (abelianHeightsDef_842 K c)

def IsAbelianHeightsEqPred1098 : Prop :=
  ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsLogAbsNeZeroPred (abelianHeightsDef_420 K)

def IsAbelianHeightsEqPred852 : Prop := IsAbsNeZeroPred38 abelianHeightsDef_22

def IsComputableEqPred132 : Prop :=
  Computable abelianHeightsDef_488 ∧ Computable abelianHeightsDef_462 ∧ Computable abelianHeightsDef_252 ∧
    Computable₂ abelianHeightsDef_842

end Corollaries
