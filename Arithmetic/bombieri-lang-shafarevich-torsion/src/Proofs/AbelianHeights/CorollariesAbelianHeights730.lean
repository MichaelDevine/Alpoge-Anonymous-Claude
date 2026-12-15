module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement Real

def abelianHeightsDef_730 (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := b - a, a₃ := 0, a₄ := -(a * b), a₆ := 0 }

def IsCoprimeAbsExistsPred2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C • (abelianHeightsDef_730 a b).baseChange ℚ) ∧
      (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧ abelianHeightsDef_422 W ≤ 4 * naturalRadical (a * b * c)

def IsCoprimeExistsPred14 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧
      (∃ C' : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C' • (abelianHeightsDef_730 a b).baseChange ℚ) ∧
      abelianHeightsDef_422 W ≤ 4 * naturalRadical (a * b * c) ∧
      log c ≤ (2 + η) * faltingsHeightInt W + C

def IsAbelianHeightsEqPred700 : Prop := IsCoprimeAbsExistsPred2 → IsAbelianHeightsNeZeroPred2 → IsNormExistsPred58 → IsCoprimeExistsPred14

def IsAbelianHeightsEqPred370 : Prop := IsCoprimeExistsPred14 → IsAbelianHeightsExistsPred222 → IsAbelianHeightsExistsPred226

end Corollaries
