module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixPrimePred4

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def zmodMatrixPrimeDef {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ S, matrixZmodDef_28 ρ g φ

def IsMatrixPrimePropPred {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), IsAbelianHeightsNeZeroPred52 (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * zmodMatrixPrimeDef ρ S (contDef_28 κ s τ) x

def ArtinGaloisNs684 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (ι : AlgebraicClosure F →+* ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), IsMatrixZmodMatrixExistsPred2 ρ → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = matrixZmodDef_28 ρ g (fun y => ι (f y)) x) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h_eq_hyp_6866 : L →+* ℂ)
        (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧
        (∀ a : F, h_eq_hyp_6866 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, h_eq_hyp_6866 (z x) = zmodMatrixPrimeDef ρ (Finset.univ.filter (· ∈ H)) (fun y => ι (f y)) x

def IsMatrixPrimeZmodExistsPred10 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ →
    IsMatrixZmodMatrixExistsPred2 ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * zmodMatrixPrimeDef ρ S (matrixDef_484 κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ matrixZmodPrimeDef p

def IsAbelianHeightsEqPred1200 : Prop := IsMatrixPrimeZmodExistsPred6 → CoreArithmeticNs3986 → IsMatrixPrimeZmodExistsPred10

def MatrixPrimeZmodStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → IsCyclotomicExtension {p} F L →
    IsMatrixPrimePropPred W p s k κ ρ S z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (valPrimeSpectrumDef_6 w (algebraMap F L (jInv W))) - 144 * valPrimeSpectrumDef_6 w (p : L) ≤
        valPrimeSpectrumDef_6 w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def IsAbelianHeightsEqPred78 : Prop := IsPolynomialRingsEqZeroPred4 → IsMatrixPrimeZmodExistsPred10 → MatrixPrimeZmodStruct18

def MatrixPrimeZmodStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    abelianHeightsDef_344 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → IsMatrixPrimePropPred W p s k κ ρ S z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv W))‖ ^ 3

def CombinatoricsGraphNs940 : Prop :=
  IsMatrixPrimeZmodExistsPred6 → IsSubmoduleCoeffAbsExistsPred → IsNormExistsPred78 → CoreArithmeticNs3986 → CoreArithmeticStruct24 → CoreArithmeticNs1542 →
    IsPrimeNormZmodLePred → IsDiscrNormLePred → MatrixPrimeZmodStruct8

def IsMatrixPrimeZmodNeZeroPred4 : Prop :=
  IsMatrixPrimeZmodExistsPred6 → IsPolynomialRingsEqZeroPred4 → IsSubmoduleCoeffAbsExistsPred → IsNormExistsPred78 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (H : Subgroup SL(2, ZMod p))
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), W.Δ ≠ 0 → abelianHeightsDef_344 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ →
    IsAbelianHeightsNeZeroPred52 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
    (∀ x, ι (f x) = μ ^ k * contDef_28 κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = matrixZmodDef_28 ρ g (fun y => ι (f y)) x) →
    zmodMatrixPrimeDef ρ (Finset.univ.filter (· ∈ H)) (matrixDef_484 κ τ) ≠ 0 → PrimeSpectrumNormStruct W p k

def CoreArithmeticNs3026 : Prop :=
  ArtinGaloisNs684 → IsAbelianHeightsEqPred1200 → IsAbelianHeightsEqPred78 → CombinatoricsGraphNs940 → IsCoreArithmeticEqPred660 →
    CoreArithmeticStruct24 → CoreArithmeticNs1542 → IsPrimeNormZmodLePred → IsDiscrNormLePred → IsMatrixPrimeZmodNeZeroPred4

end Arithmetic2.Variants.MatrixLinearNs12
