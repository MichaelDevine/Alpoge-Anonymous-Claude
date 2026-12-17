module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def numberFieldPowerSeriesPrimeDef_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (aux_sym_4300 j₀ t₀).toAffine.Point)
    (P₀ : (aux_sym_4300 j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = aux_sym_6330 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((aux_sym_4300 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), auxDef_1142 p j₀ u ∧ auxDef_9398 (j₀ : L) u φ ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀)) ≤
              w.valuation L (aux_sym_4971 (aux_sym_4300 j₀ t₀) - j₀) ^ μ

def auxDef_7757 : Prop :=
  weierstrassEvalDef_2 → numberFieldPowerSeriesLaurentDef → polyPowerSeriesLaurentDef_3 → numberFieldPowerSeriesPrimeDef_2 → numberFieldPowerSeriesPrimeDef_4

end AuxNs3019
