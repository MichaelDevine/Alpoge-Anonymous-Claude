module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve
open scoped Classical

def primeDef_90 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (aux_sym_4300 j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = aux_sym_6330 j₀ θ (T₀.xRep 0) →
      ∃ θ' : K, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀).c₄ = 0 ∧
          (weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)

def powerSeriesLaurentPrimeDef_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (x₁ h_step_43829 : K⟦X⟧), p.Prime → 5 ≤ p →
    auxDef_806 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_43829 →
    constantCoeff h_step_43829 = aux_sym_6330 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ C A : K⟦X⟧, (weierstrassDef_74 (weierstrassLaurentDef K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (weierstrassDef_74 (weierstrassLaurentDef K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        (j₀ = 1728 → (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∧
        (j₀ = 0 → (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)

def powerSeriesLaurentPrimeDef_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (x₁ h_step_43829 : K⟦X⟧), p.Prime → 5 ≤ p →
    auxDef_806 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_43829 →
    constantCoeff h_step_43829 = aux_sym_6330 j₀ θ (constantCoeff x₁) →
      ∃ (C A : K⟦X⟧) (θ' : K), (weierstrassDef_74 (weierstrassLaurentDef K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (weierstrassDef_74 (weierstrassLaurentDef K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        ((j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧ constantCoeff C = (a + b * θ') ^ 4 * 1296 ∧
            constantCoeff A = 0 ∧ (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∨
          (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ constantCoeff C = 0 ∧
            constantCoeff A = (a + b * θ') ^ 6 * 46656 ∧
            (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296))

def auxDef_5639 : Prop :=
  powerSeriesLaurentPrimeDef_3 → primeDef_90 → powerSeriesLaurentPrimeDef_4 → powerSeriesLaurentPrimeDef_5

def auxDef_12790 : Prop :=
  weierstrassPrimeFinsetDef_3 → powerSeriesLaurentPrimeDef_5 → powerSeriesLaurentPrimeDef

def auxDef_6432 : Prop := weierstrassComplexDef_6 → primeDef_90

end AuxNs3019
