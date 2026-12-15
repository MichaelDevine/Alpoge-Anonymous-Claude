module
public import Proofs.AbelianHeights.CorollariesMatrixCardZmod

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane

def IsPrimeNormSumNePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ), abelianHeightsDef_344 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im →
      (∀ c : ZMod 48, 0 < ∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ^ 2) ∧
      ∀ c c' : ZMod 48, c ≠ c' →
        ‖∑ x : ZMod p, primeSumZmodDef_4 c τ x * (starRingEnd ℂ) (primeSumZmodDef_4 c' τ x)‖ ≤
          (p : ℝ)⁻¹ * √(∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖primeSumZmodDef_4 c' τ x‖ ^ 2)

def IsPrimeNormSumExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (a : ZMod p), abelianHeightsDef_344 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → a ≠ 1 → a ≠ -1 → (∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) →
      ∀ c c' : ZMod 48, c ≠ 0 →
        ∑ x : ZMod p, ‖primeSumZmodDef_4 c τ (a * x)‖ * ‖primeSumZmodDef_4 c' τ x‖ ≤
          (log p)⁻¹ * √(∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖primeSumZmodDef_4 c' τ x‖ ^ 2)

def IsCoreArithmeticEqPred432 : Prop :=
  IsPrimeNormAbsExistsPred → IsPrimeNormSumNePred → IsPrimeNormSumExistsPred → IsMatrixPrimeZmodNeZeroPred2

end Corollaries
