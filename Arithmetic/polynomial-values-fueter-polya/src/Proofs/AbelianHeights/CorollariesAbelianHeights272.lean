module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

noncomputable def abelianHeightsDef_272 (c γ d : ℕ) (κ a : ℝ) : ℝ :=
  (10 ^ 50 * (c + 1) * (d * (γ + 1) * (1 + a) / (1 - 5 * κ / 6)) ^ 2) ^ (8 * (γ + 1))

def FinrankPrimeStruct6 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → IsAbelianHeightsNeZeroPred88 F κ a →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W → p.Prime →
      abelianHeightsDef_272 c γ (finrank ℚ F) κ a < p → IsMatrixZmodExistsPred4 W p

def FinrankPrimeStruct14 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → IsAbelianHeightsNeZeroPred88 F κ a →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      abelianHeightsDef_272 c γ (finrank ℚ F) κ a < p → IsCoreArithmeticPropPred94 W₁ W₂ p → IsPolyExistsPred34 W₁ W₂

end Corollaries
