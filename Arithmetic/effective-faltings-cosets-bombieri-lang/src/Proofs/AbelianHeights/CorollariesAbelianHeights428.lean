module
public import Proofs.AbelianHeights.CorollariesSzpiroIndex
public import Proofs.AbelianHeights.CorollariesAbelianHeights730

@[expose] public section

namespace Corollaries

open AbcStatement Real

def abelianHeightsDef_428 (C : ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (3 * C (4 * n + 5) + 14) * (12 * n + 18) ^ 2

def IsAbelianHeightsEqPred698 : Prop :=
  ∀ C : ℕ → ℕ, IsAbelianHeightsNeZeroPred86 C → ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (abelianHeightsDef_428 C n)

def IsComputableEqPred50 : Prop := ∀ C : ℕ → ℕ, Computable C → Computable (abelianHeightsDef_428 C)

def IsNormNeZeroPred : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    curveArea W ≤ 1152 * π * normDef W ^ (-(1 / 6 : ℝ)) * (1 + log (normDef W / ‖W.Δ‖))

def IsCoprimeExistsPred24 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧
      abelianHeightsDef_422 W ≤ 4 * naturalRadical (a * b * c) ∧
      log c ≤ (2 + η) * faltingsHeightInt W + (log 8 / 6 + (2 + η) *
        (1 / 2 * log (1152 * π) + η / (6 * (2 + η)) / 2 - 1 / 2 -
          1 / 2 * log (η / (6 * (2 + η)))))

def IsAbelianHeightsEqPred274 : Prop := IsCoprimeAbsExistsPred2 → IsAbelianHeightsNeZeroPred2 → IsNormNeZeroPred → IsCoprimeExistsPred24

def IsAbelianHeightsEqPred832 : Prop := IsCoprimeExistsPred24 → IsAbelianHeightsEqPred698

end Corollaries
