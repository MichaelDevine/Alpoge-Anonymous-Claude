module
public import Proofs.AbelianHeights.CorollariesMatrixCardZmod

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def IsPrimeZmodPropPred {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (P : Subgroup SL(2, ZMod p) → Prop) : Prop :=
  ∀ e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W, IsInjZmodEqZeroPred W p e → ∃ H, P H ∧
    ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, schemesCurvesDef_452 W σ (e a) = e (a ᵥ* g.1)) → g ∈ H

def MatrixPrimeZmodStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (P : Subgroup SL(2, ZMod p) → Prop), W.Δ ≠ 0 → 2 ^ 2 ^ 20 ≤ p → IsPrimeZmodDvdPred p n s k →
    IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → IsPrimeZmodPropPred W p P →
    (∀ H (M : GL (Fin 2) (ZMod p)), P H → ∃ H', P H' ∧
      ∀ g : SL(2, ZMod p), g ∈ H' ↔ ∃ h ∈ H, g.1 = M.1 * h.1 * M⁻¹.1) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)),
      φ (jInv W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
        1 < w.valuation F (jInv W) → w.valuation F (p : F) = 1 →
          zmodMatrixZmodDef_12 ρ H (matrixDef_484 κ τ) ≠ 0) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ),
      φ (jInv W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → τ ∈ ModularGroup.fd →
        log p ^ 20 ≤ τ.im → zmodMatrixZmodDef_12 ρ H (matrixDef_484 κ τ) ≠ 0) →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * valPrimeSpectrumDef_6 w (jInv W) ≤ 12 * valPrimeSpectrumDef_6 w (p : F)) →
      ht (jInv W) ≤ log p ^ 21 ∨ PrimeSpectrumNormStruct W p k

def IsAbelianHeightsEqPred408 : Prop :=
  IsMatrixPrimeZmodExistsPred6 → IsPolynomialRingsEqZeroPred4 → IsSubmoduleCoeffAbsExistsPred → IsNormExistsPred78 → MatrixPrimeZmodStruct16 → MatrixPrimeZmodStruct2

def IsAbelianHeightsEqPred1044 : Prop :=
  CoreArithmeticNs1998 → MatrixLinearNs2628 → IsMatrixPrimeZmodExistsPred6 → MatrixPrimeZmodStruct2 → IsPrimeSpectrumDiscrMatrixLePred2 → PrimeSpectrumFinrankPrimeStruct2 → IsMatrixPrimeZmodNeZeroPred2 →
    FinrankPrimeZmodStruct

end Corollaries
