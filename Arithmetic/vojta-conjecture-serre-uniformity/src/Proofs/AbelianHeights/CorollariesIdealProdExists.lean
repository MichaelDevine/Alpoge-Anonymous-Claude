module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part2

@[expose] public section

namespace Corollaries

open NumberField Module IsDedekindDomain

def IsIdealValProdExistsPred {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ) : Prop :=
  ∃ L₁ L₂ : PeriodPair, IsAbelianHeightsEqPred336 (W₁.map σ) L₁ ∧ IsAbelianHeightsEqPred336 (W₂.map σ) L₂ ∧
    ∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice

def AbelianHeightsStruct222 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ),
    W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → IsIdealValProdExistsPred W₁ W₂ σ α → IsAlgebraic ℚ α

def AbelianHeightsStruct230 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ)
    (τ : ℂ ≃+* ℂ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → IsIdealValProdExistsPred W₁ W₂ σ α →
      IsIdealValProdExistsPred W₁ W₂ ((τ : ℂ →+* ℂ).comp σ) (τ α)

def IsZmodExistsPred10 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, IsInjZmodEqZeroPred W p e ∧ ∀ σ, ∃ c : ZMod p, ∀ v, schemesCurvesDef_452 W σ (e v) = e (c • v)

def PrimeSpectrumIdealFinrankStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → (p : 𝓞 F) ∈ v.asIdeal →
      v.valuation F (jInv W) ≤ 1 → IsZmodExistsPred10 W p →
      p ≤ 144 * finrank ℚ F + 1

def FinrankPrimeStruct22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → 144 * 480 * finrank ℚ F + 1 < p → IsCoreArithmeticPropPred94 W₁ W₂ p → ¬ IsAbelianHeightsEqZeroPred6 W₁ W₂ →
      (IsAbelianHeightsExistsPred52 W₁ → IsMatrixZmodExistsPred4 W₁ p) → IsAbelianHeightsExistsPred86 W₁ W₂

def IsAbelianHeightsEqPred284 : Prop :=
  IsAbelianHeightsExistsPred252 → IsAbelianHeightsExistsPred152 → PrimeSpectrumIdealFinrankStruct → FinrankPrimeStruct22

end Corollaries
