module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix27

@[expose] public section

namespace AuxNs3019

open Real UpperHalfPlane

def zmodPrimeComplexDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ), auxDef_5059 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im →
      (∀ c : ZMod 48, 0 < ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2) ∧
      ∀ c c' : ZMod 48, c ≠ c' →
        ‖∑ x : ZMod p, zmodComplexExpDef c τ x * (starRingEnd ℂ) (zmodComplexExpDef c' τ x)‖ ≤
          (p : ℝ)⁻¹ * √(∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖zmodComplexExpDef c' τ x‖ ^ 2)

def zmodPrimeNormDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (a : ZMod p), auxDef_5059 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → a ≠ 1 → a ≠ -1 → (∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) →
      ∀ c c' : ZMod 48, c ≠ 0 →
        ∑ x : ZMod p, ‖zmodComplexExpDef c τ (a * x)‖ * ‖zmodComplexExpDef c' τ x‖ ≤
          (log p)⁻¹ * √(∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖zmodComplexExpDef c' τ x‖ ^ 2)

def auxDef_2087 : Prop :=
  zmodPrimeNormDef_2 → zmodPrimeComplexDef_7 → zmodPrimeNormDef → matrixSubgroupZmodDef_2

end AuxNs3019
