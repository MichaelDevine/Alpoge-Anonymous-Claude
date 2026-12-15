module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def PrimeSpectrumPrimeSumStruct : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (ξ : L), W.Δ ≠ 0 → p.Prime → abelianHeightsDef_344 ≤ p →
    IsPrimitiveRoot ξ 12 → addOrderOf T = p → (∀ w ∈ S, IsPrimeSpectrumPropPred22 W p T w) →
      ht (jInv W) ≤ log p ^ 3 ∨
        (∑ w ∈ S, (valPrimeSpectrumDef_6 w (algebraMap F L (jInv W * (jInv W - 1728))) : ℝ) *
          log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (jInv W) / 5000 + log p ^ 3

def FinrankPrimeStruct28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    abelianHeightsDef_732 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ IsMatrixZmodExistsPred4 W p →
      IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + log p ^ 2

def IsAbelianHeightsEqPred758 : Prop :=
  PrimeProdZmodStruct → IsMatrixPrimeCardExistsPred4 → IsMatrixDetPrimeExistsPred4 → PrimeSpectrumPrimeSumStruct → PrimeSpectrumGaloisIdealStruct6 →
    WittSubspaceNs102 → FinrankPrimeStruct8 → FinrankPrimeZmodStruct → FinrankPrimeStruct10 → FinrankPrimeStruct28 →
      FinrankPrimeStruct16

end Corollaries
