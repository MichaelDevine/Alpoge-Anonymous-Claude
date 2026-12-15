module
public import Proofs.AbelianHeights.CorollariesAbelianHeights486

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve
open scoped Classical

def PrimeStruct88 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → IsAbelianHeightsEqZeroPred p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = abelianHeightsDef_506 j₀ θ (T₀.xRep 0) →
      ∃ θ' : K, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀).c₄ = 0 ∧
          (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)

def PrimeStruct76 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (x₁ h_step_hyp_49506 : K⟦X⟧), p.Prime → 5 ≤ p →
    IsAbelianHeightsEqZeroPred p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_hyp_49506 →
    constantCoeff h_step_hyp_49506 = abelianHeightsDef_506 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ C A : K⟦X⟧, (wittSubspaceDef_1010 (abelianHeightsDef_486 K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (wittSubspaceDef_1010 (abelianHeightsDef_486 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        (j₀ = 1728 → (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∧
        (j₀ = 0 → (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)

def PrimeStruct108 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (x₁ h_step_hyp_49506 : K⟦X⟧), p.Prime → 5 ≤ p →
    IsAbelianHeightsEqZeroPred p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_hyp_49506 →
    constantCoeff h_step_hyp_49506 = abelianHeightsDef_506 j₀ θ (constantCoeff x₁) →
      ∃ (C A : K⟦X⟧) (θ' : K), (wittSubspaceDef_1010 (abelianHeightsDef_486 K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (wittSubspaceDef_1010 (abelianHeightsDef_486 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        ((j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧ constantCoeff C = (a + b * θ') ^ 4 * 1296 ∧
            constantCoeff A = 0 ∧ (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∨
          (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ constantCoeff C = 0 ∧
            constantCoeff A = (a + b * θ') ^ 6 * 46656 ∧
            (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296))

def IsAbelianHeightsEqPred484 : Prop :=
  PrimeStruct72 → PrimeStruct88 → PrimeStruct76 → PrimeStruct108

def IsAbelianHeightsEqPred1056 : Prop :=
  PrimeProdStruct6 → PrimeStruct108 → PrimeStruct12

def IsAbelianHeightsEqPred556 : Prop := IsSurjIffPred2 → PrimeStruct88

end Corollaries
