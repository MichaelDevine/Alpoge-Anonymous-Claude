module
public import Proofs.AbelianHeights.CorollariesMatrixZmodExists

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module
open scoped Classical

def FinrankPrimeStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 →
      schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def IsArtinGaloisEqPred2240 : Prop :=
  AbelianHeightsStruct120 → AbelianHeightsStruct228 → PrimeProdZmodStruct → MatrixPrimeZmodStruct16 → CoreArithmeticNs1998 → MatrixLinearNs2628 →
    IsNormExistsPred78 → FinrankPrimeStruct18

def FinrankPrimeStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    abelianHeightsDef_344 ≤ p → 720 * finrank ℚ F < p → ¬ IsMatrixZmodExistsPred4 W p →
      ht (jInv W) ≤ log p ^ 21 ∨ logarithmicRadical (jInv W / 1728) ≤ 47 / 48 * ht (jInv W) + log p ^ 4

def IsPrimeNeZeroPred14 : Prop :=
  PrimeProdZmodStruct → IsMatrixPrimeCardExistsPred4 → IsMatrixDetPrimeExistsPred4 → IsDetNormSumEventuallyPred → PrimeSpectrumGaloisIdealStruct6 → WittSubspaceNs102 →
    FinrankPrimeStruct8 → FinrankPrimeStruct18 → FinrankPrimeStruct10 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ IsMatrixZmodExistsPred4 W p → IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80) →
      FinrankPrimeStruct4

def IsArtinGaloisLePred48 : Prop :=
  FinrankPrimeStruct4 → DiscrPrimeStruct6 → ∀ (c γ : ℕ) (A : ℕ → ℕ), 360 ≤ c → 1 ≤ γ →
    FinrankPrimeStruct2 c γ → (∀ d, ArtinGaloisNs1958 d (1 / 100) (A d)) →
      DiscrFinrankPrimeStruct8 (fun d D => linearRecurrenceDef_70 c γ d (A d) D) ∧
        IsPrimeNeZeroPred32 (linearRecurrenceDef_70 c γ 1 (A 1) 1)

end Corollaries
