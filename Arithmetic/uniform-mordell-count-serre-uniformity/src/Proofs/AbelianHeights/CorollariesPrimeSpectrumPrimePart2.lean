module
public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def PrimeSpectrumPrimeValStruct34 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (abelianHeightsDef_358 j₀ t₀).toAffine.Point)
    (P₀ : (abelianHeightsDef_358 j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → IsAbelianHeightsEqZeroPred p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = abelianHeightsDef_506 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((abelianHeightsDef_358 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), IsAbelianHeightsExistsPred16 p j₀ u ∧ IsMvpolyPolyCoeffEqZeroPred2 (j₀ : L) u φ ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (abelianHeightsDef_226 (abelianHeightsDef_358 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv (abelianHeightsDef_358 j₀ t₀) - j₀)) ≤
              w.valuation L (jInv (abelianHeightsDef_358 j₀ t₀) - j₀) ^ μ

def IsAbelianHeightsEqPred658 : Prop :=
  AbelianHeightsStruct80 → PrimeStruct48 → PrimeStruct130 → PrimeSpectrumPrimeCoeffStruct → PrimeSpectrumPrimeValStruct34

end Corollaries
