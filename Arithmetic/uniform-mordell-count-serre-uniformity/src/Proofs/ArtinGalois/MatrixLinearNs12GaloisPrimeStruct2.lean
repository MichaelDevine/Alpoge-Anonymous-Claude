module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries AbcStatement IsDedekindDomain NumberField Real Matrix
open scoped MatrixGroups Classical

def GaloisPrimeStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        σ ∈ L.fixingSubgroup ↔ ∀ T : Corollaries.SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W σ T = T

def ArtinGaloisNs180 : Prop := PrimeProdZmodStruct → GaloisPrimeStruct2

def IsMatrixPrimeZmodNePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), MatrixLinearNs2686 J →
    (g * J = J * g ∨ g * J = -(J * g)) → g ^ p = 1 → g = 1

def IsMatrixDetPrimeEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), MatrixLinearNs2686 J →
    g.det = 1 → (g * J = J * g ∨ g * J = -(J * g)) → g ^ 3 = 1 → g = 1

def PrimeSpectrumPrimeValStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → IsAbelianHeightsExistsPred46 W p → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 →
      valPrimeSpectrumDef_6 w (jInv W) < 0 → (p : ℤ) ∣ valPrimeSpectrumDef_6 w (jInv W)

def ArtinGaloisActionNs : Prop :=
  PrimeSpectrumPrimeStruct4 → PrimeProdZmodStruct → GaloisPrimeStruct2 → IsMatrixPrimeZmodNePred → PrimeSpectrumPrimeValStruct2

def PrimeSpectrumPrimeValStruct30 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (p : ℕ), p.Prime →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 → valPrimeSpectrumDef_6 w x < 0 → (p : ℤ) ∣ valPrimeSpectrumDef_6 w x) →
      IsPrimeSpectrumIdealNormIdealLtPred2 x ≤ 1 / p * ht x + log p

def PrimeSpectrumPrimeValStruct6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ (T : Corollaries.SchemesCurvesStruct92 W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      schemesCurvesDef_452 W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ valPrimeSpectrumDef_6 w (jInv W) → (12 : ℤ) ∣ valPrimeSpectrumDef_6 w W.Δ

def PrimeSpectrumPrimeValStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → IsAbelianHeightsExistsPred46 W p → p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (6 * p : F) = 1 → 0 ≤ valPrimeSpectrumDef_6 w (jInv W) → 3 ∣ valPrimeSpectrumDef_6 w W.Δ

def IsArtinGaloisEqPred874 : Prop :=
  PrimeSpectrumPrimeValStruct6 → GaloisPrimeStruct2 → IsMatrixDetPrimeEqPred → MatrixPrimeZmodStruct16 → CoreArithmeticNs1998 →
    MatrixLinearNs2628 → IsNormExistsPred78 → PrimeSpectrumPrimeValStruct12

end Arithmetic2.Variants.MatrixLinearNs12
