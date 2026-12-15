module

public import Proofs.AbelianHeights.CorollariesAbelianHeights358
public import Proofs.CoreArithmetic.CorollariesPolyCoeffNat

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def PrimeSpectrumPrimeCoeffStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (j₀ : ℤ) (p : ℕ)
    (T : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → w.valuation K (6 : K) = 1 →
    (∀ k : ℕ, 0 < k → k < p → ∃ y : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K y ∧
      ∀ n, w.valuation K (coeff n y) ≤ 1) →
    ∃ G : K⟦X⟧, abelianHeightsDef_226 (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T =
      HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1

def AbelianHeightsStruct86 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ ψ : K⟦X⟧), j₀ = 0 ∨ j₀ = 1728 →
    u ≠ 0 → IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) u φ → constantCoeff ψ = 0 → PowerSeries.subst φ ψ = X →
      IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) u⁻¹ ψ

def IsAbelianHeightsEqPred90 : Prop :=
  IsPolyCoeffNatDegIffPred4 → AbelianHeightsStruct228 → PrimeSpectrumPrimeValStruct26 → PrimeSpectrumPrimeCardStruct4 → PrimeStruct48 →
    PrimeStruct130 → PrimeSpectrumPrimeCoeffStruct2 → AbelianHeightsStruct86 → PrimeSpectrumPrimeCoeffStruct

end Corollaries
