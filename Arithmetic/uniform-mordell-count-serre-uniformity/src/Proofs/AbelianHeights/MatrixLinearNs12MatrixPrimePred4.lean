module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticStruct24

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def IsMatrixPrimePropPred4 {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), IsAbelianHeightsNeZeroPred52 (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * zmodMatrixZmodDef_8 ρ J (contDef_28 κ s τ) x

def AbelianHeightsNs382 : Prop :=
  IsPrimeSpectrumDiscrMatrixLePred → PrimeSpectrumFinrankPrimeStruct → IsMatrixPrimeZmodNeZeroPred → IsNormExistsPred78 → IsMatrixPrimeZmodExistsPred6 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), W.Δ ≠ 0 → abelianHeightsDef_344 ≤ p →
    2 * finrank ℚ F + 1 < p → IsAbelianHeightsExistsPred46 W p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ →
      ht (jInv W) ≤ log p ^ 21 ∨ ∃ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), τ ∈ ModularGroup.fd ∧
        IsAbelianHeightsNeZeroPred52 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ ∧
        ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), MatrixLinearNs2686 J → zmodMatrixZmodDef_8 ρ J (matrixDef_484 κ τ) ≠ 0

def ArtinGaloisNs1398 : Prop :=
  MatrixPrimeZmodStruct16 → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ →
    IsAbelianHeightsNeZeroPred52 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → IsAbelianHeightsExistsPred46 W p →
      ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
        (h_eq_hyp_6866 : L →+* ℂ) (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧ MatrixLinearNs2686 J ∧
        (∀ a : F, h_eq_hyp_6866 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, h_eq_hyp_6866 (z x) = μ ^ k * zmodMatrixZmodDef_8 ρ J (contDef_28 κ s τ) x

def IsMatrixPrimeZmodExistsPred : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → IsPrimeZmodDvdPred p n s k →
    IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * zmodMatrixZmodDef_8 ρ J (matrixDef_484 κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ matrixZmodPrimeDef p

def CombinatoricsGraphNs212 : Prop := IsMatrixPrimeZmodExistsPred6 → CoreArithmeticNs3986 → IsMatrixPrimeZmodExistsPred

def MatrixPrimeZmodStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → IsCyclotomicExtension {p} F L →
    IsMatrixPrimePropPred4 W p s k κ ρ J z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (valPrimeSpectrumDef_6 w (algebraMap F L (jInv W))) - 144 * valPrimeSpectrumDef_6 w (p : L) ≤
        valPrimeSpectrumDef_6 w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def IsAbelianHeightsEqPred542 : Prop := IsPolynomialRingsEqZeroPred4 → IsMatrixPrimeZmodExistsPred → MatrixPrimeZmodStruct

def CoreArithmeticNs1542 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), IsMatrixZmodMatrixExistsPred2 ρ →
    ∀ (σ : ℂ ≃+* ℂ) (g : SL(2, ZMod p)) (x y : ZMod p), ‖σ (ρ g x y)‖ ≤ 1

def IsPrimeNormZmodLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ), (∀ v, κ v ^ 2 ≤ 1) → τ ∈ ModularGroup.fd →
    ‖ModularForm.eta τ‖ ≤ 2 ∧ ∀ x : Fin 3 → ZMod p, ‖matrixDef_484 κ τ x‖ ≤ 1000 * (p : ℝ) ^ 2

def IsDiscrNormLePred : Prop :=
  ∀ τ : ℍ, τ ∈ ModularGroup.fd → 1 / 1000 ≤ max ‖ModularForm.discriminant τ‖ (‖ModularForm.E₄ τ‖ ^ 3)

def MatrixPrimeZmodStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    abelianHeightsDef_344 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → IsMatrixPrimePropPred4 W p s k κ ρ J z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv W))‖ ^ 3

def MatrixLinearNs2052 : Prop :=
  IsMatrixPrimeZmodExistsPred6 → IsSubmoduleCoeffAbsExistsPred → IsNormExistsPred78 → CoreArithmeticNs3986 → CoreArithmeticStruct24 → CoreArithmeticNs1542 →
    IsPrimeNormZmodLePred → IsDiscrNormLePred → MatrixPrimeZmodStruct12

def CoreArithmeticNs1456 : Prop :=
  AbelianHeightsNs382 → ArtinGaloisNs1398 → IsAbelianHeightsEqPred542 → MatrixLinearNs2052 → CombinatoricsGraphNs212 →
    IsCoreArithmeticEqPred660 → CoreArithmeticStruct24 → CoreArithmeticNs1542 → IsPrimeNormZmodLePred → IsDiscrNormLePred →
      IsAbelianHeightsEqPred276

end Arithmetic2.Variants.MatrixLinearNs12
