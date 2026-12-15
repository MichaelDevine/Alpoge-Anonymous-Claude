module

public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEqPart5

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

def artinGaloisDef_574 : ℕ := 2 ^ 51

def artinGaloisDef_1194 : ℕ := 2 ^ 62

def IsNormSumLePred2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ ≤ 25

def IsNormNeZeroPred6 (C : ℕ) : Prop :=
  ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def IsArtinGaloisEqPred1072 : Prop := IsNormSumLePred2 → IsNormNeZeroPred6 artinGaloisDef_574

def IsPrimeNormNeZeroPred (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p →
      1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖abelianHeightsDef_502 W p T‖

def IsArtinGaloisEqPred420 : Prop :=
  IsAbelianHeightsExistsPred252 → IsPrimeExistsPred140 → IsNormNeZeroPred6 artinGaloisDef_574 → IsNormNeZeroPred2 →
    IsPrimeNormNeZeroPred artinGaloisDef_1194

def PrimeNormStruct2 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : SchemesCurvesStruct92 W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ (jInv W)‖ * ‖σ ρ‖

def IsArtinGaloisEqPred248 : Prop :=
  IsAbelianHeightsEqPred752 → ∀ C : ℕ, IsPrimeNormNeZeroPred C → PrimeNormStruct2 C

def PrimeNormStruct (B C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, IsPrimeSpectrumPropPred p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ (B : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      IsPrimeSpectrumIdealNormIdealLtPred2 j ≤ 2 / (p + 1) * ht j + C

def IsArtinGaloisEqPred270 : Prop := WittSubspaceNs128 → PrimeNormStruct artinGaloisDef_1194 abelianHeightsDef_430

def PrimeSpectrumPrimeStruct (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), valPrimeSpectrumDef_6 v j < 0 → (p : ℤ) ∣ valPrimeSpectrumDef_6 v j ∨
      -((p : ℤ) ^ 2 - 1) * valPrimeSpectrumDef_6 v j ≤ 12 * valPrimeSpectrumDef_6 v (p : F)) →
      IsPrimeSpectrumIdealNormIdealLtPred2 j ≤ 1 / p * ht j + C

def IsArtinGaloisEqPred2084 : Prop := WittSubspaceNs128 → PrimeSpectrumPrimeStruct abelianHeightsDef_430

def PrimeStruct56 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : SchemesCurvesStruct92 W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) →
      IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + C

def GaloisFinrankPrimeStruct (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W σ T = T) →
      IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 1 / p * ht (jInv W) + C

def IsArtinGaloisEqPred1678 : Prop :=
  MatrixPrimeZmodStruct4 → IsFinrankExistsPred196 → PrimeProdZmodStruct → IsMatrixPrimeCardExistsPred4 →
    ∀ C : ℕ, PrimeStruct56 C → GaloisFinrankPrimeStruct C → PrimeStruct42 C

def IsArtinGaloisEqPred534 : Prop :=
  PrimeStruct42 abelianHeightsDef_430 → AbelianHeightsStruct210 → ∀ A : ℕ → ℕ → ℕ,
    (∀ d, DiscrFinrankAbsStruct10 d (1 / 3600) (A d 3599)) → PrimeSpectrumDiscrFinrankStruct12 (abelianHeightsDef_706 A)

def IsArtinGaloisEqPred1106 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, PrimeSpectrumDiscrFinrankStruct12 (abelianHeightsDef_706 A) → IsArtinGaloisEqPred1404 (core_arithmetic_eq_lem_2766 A)

def FinrankStruct82 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H : ℕ) (x : F), ht x ≤ H →
    IsPolyCoeffNatDegExistsPred4 (finrank ℚ F) (IsCoreArithmeticLePred510 (finrank ℚ F) H) x

def IsArtinGaloisEqPred1224 : Prop := WittSubspaceNs128 → FinrankStruct82

def NcardAbsStruct22 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d c : ℕ),
    {x : F | IsPolyCoeffNatDegExistsPred4 d c x}.encard ≤ abelianHeightsDef_528 d c

def PrimeSpectrumValStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → IntegralAt v W → v.valuation F W.Δ = 1 ∨ v.valuation F W.c₄ = 1 → condExp v W ≤ 1

def IsCoprimeNeZeroPred4 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → primeSpectrumIdealNormIdealDef_14 (W.baseChange ℚ) = 0

def IsArtinGaloisEqPred594 : Prop := PrimeSpectrumValStruct12 → IsCoprimeNeZeroPred4

def IsArtinGaloisEqPred554 : Prop :=
  IsCoprimeNeZeroPred4 → ∀ B : ℕ → ℕ, PrimeSpectrumDiscrFinrankStruct12 B → IsPrimeCoprimeNeZeroPred (3 ^ B 1)

def IsArtinGaloisEqPred1218 : Prop :=
  ∀ M : ℕ, IsPrimeCoprimeNeZeroPred M → IsPrimeCoprimeNeZeroPred4 (M + 1)

def IsArtinGaloisLePred156 : Prop :=
  IsCoprimeAbsNeZeroPred2 → PrimeStruct42 abelianHeightsDef_430 → ∀ k : ℕ, 1 ≤ k → IsAbsNeZeroPred52 (1 / 83) k →
    IsPrimeCoprimeNeZeroPred4 (abelianHeightsDef_708 k + 1)

end Corollaries.AbelianHeightsNs352
