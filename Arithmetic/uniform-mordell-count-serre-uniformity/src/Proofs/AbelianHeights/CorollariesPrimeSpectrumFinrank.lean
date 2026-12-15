module
public import Proofs.ArtinGalois.CorollariesFinrankPrimeStruct18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module
open scoped Classical

def PrimeSpectrumFinrankPrimeStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (jInv W)) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 →
      schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def AbelianHeightsLoopNs : Prop :=
  AbelianHeightsStruct120 → AbelianHeightsStruct228 → PrimeProdZmodStruct → MatrixPrimeZmodStruct16 → CoreArithmeticNs1998 → MatrixLinearNs2628 →
    IsNormExistsPred78 → PrimeSpectrumFinrankPrimeStruct6

def PrimeSpectrumFinrankPrimeStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 → v.valuation F (jInv W) ≤ 1) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 →
      schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def IsAbelianHeightsEqPred1196 : Prop := PrimeSpectrumFinrankPrimeStruct6 → PrimeSpectrumFinrankPrimeStruct4 → FinrankPrimeStruct18

end Corollaries
