module

public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14
public import Proofs.Polynomial.PolyPowerSeriesCoeff4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def numberFieldPowerSeriesLaurentDef_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (j₀ : ℤ) (p : ℕ)
    (T : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → w.valuation K (6 : K) = 1 →
    (∀ k : ℕ, 0 < k → k < p → ∃ y : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K y ∧
      ∀ n, w.valuation K (coeff n y) ≤ 1) →
    ∃ G : K⟦X⟧, weierstrassFinsetSumDef_2 (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T =
      HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1

def powerSeriesDef_10 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ ψ : K⟦X⟧), j₀ = 0 ∨ j₀ = 1728 →
    u ≠ 0 → auxDef_9398 (j₀ : K) u φ → constantCoeff ψ = 0 → PowerSeries.subst φ ψ = X →
      auxDef_9398 (j₀ : K) u⁻¹ ψ

def auxDef_1174 : Prop :=
  polyPowerSeriesCoeffDef_8 → weierstrassDef_73 → weierstrassNumberFieldAlgHomDef_7 → numberFieldPrimeFinsetDef_2 → numberFieldPowerSeriesLaurentDef →
    polyPowerSeriesLaurentDef_3 → numberFieldPowerSeriesLaurentDef_2 → powerSeriesDef_10 → numberFieldPowerSeriesPrimeDef_2

end AuxNs3019
