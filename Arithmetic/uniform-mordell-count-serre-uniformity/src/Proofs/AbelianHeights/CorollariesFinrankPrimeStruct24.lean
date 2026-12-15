module
public import Proofs.ArtinGalois.CorollariesFinrankPrimeStruct18
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module
open scoped MatrixGroups Classical

def FinrankPrimeStruct24 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    abelianHeightsDef_344 ≤ p → 720 * finrank ℚ F < p → ¬ IsMatrixZmodExistsPred4 W p →
      IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + log p ^ 2

def IsAbelianHeightsEqPred896 : Prop :=
  PrimeProdZmodStruct → IsMatrixPrimeCardExistsPred4 → IsMatrixDetPrimeExistsPred4 → PrimeSpectrumPrimeSumStruct → PrimeSpectrumGaloisIdealStruct6 →
    WittSubspaceNs102 → FinrankPrimeStruct8 → FinrankPrimeStruct18 → FinrankPrimeStruct10 → FinrankPrimeStruct24 →
      FinrankPrimeStruct4

end Corollaries
