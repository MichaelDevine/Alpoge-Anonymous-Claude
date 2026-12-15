module
public import Proofs.ArtinGalois.MatrixLinearNs12GaloisPrimeStruct2

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries IsDedekindDomain NumberField
open scoped Classical

def PrimeSpectrumPrimeValStruct24 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    (∀ (T : Corollaries.SchemesCurvesStruct92 W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      schemesCurvesDef_452 W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ valPrimeSpectrumDef_6 w (jInv W) → 3 ∣ valPrimeSpectrumDef_6 w W.Δ

def AbelianHeightsCubicNs2 : Prop := PrimeProdZmodStruct → AbelianHeightsStruct228 → PrimeSpectrumPrimeValStruct24

def ArtinGaloisNs2908 : Prop :=
  PrimeSpectrumPrimeValStruct24 → GaloisPrimeStruct2 → IsMatrixDetPrimeEqPred → MatrixPrimeZmodStruct16 → CoreArithmeticNs1998 →
    MatrixLinearNs2628 → IsNormExistsPred78 → PrimeSpectrumPrimeValStruct12

end Arithmetic2.Variants.MatrixLinearNs12
