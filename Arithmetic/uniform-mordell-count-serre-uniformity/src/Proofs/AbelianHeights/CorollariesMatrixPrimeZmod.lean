module
public import Proofs.AbelianHeights.CorollariesPrimeZmod
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def MatrixPrimeZmodStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W)
    (f : (Fin 3 → ZMod p) → AlgebraicClosure F) (ζ : AlgebraicClosure F)
    (H : Subgroup SL(2, ZMod p)) (x : Fin 3 → ZMod p),
    W.Δ ≠ 0 → abelianHeightsDef_344 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ →
    IsAbelianHeightsNeZeroPred52 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → IsInjZmodEqZeroPred W p e →
    (∀ x, ι (f x) = μ ^ k * contDef_28 κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
      (∀ a, schemesCurvesDef_452 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
      ∀ x, ι (σ (f x)) = matrixZmodDef_28 ρ g (fun y => ι (f y)) x) →
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, schemesCurvesDef_452 W σ (e a) = e (a ᵥ* g.1)) → g ∈ H) →
    zmodMatrixZmodDef_12 ρ H (matrixDef_484 κ τ) x ≠ 0 → PrimeSpectrumNormStruct W p k

def IsAbelianHeightsEqPred320 : Prop :=
  IsMatrixPrimeZmodExistsPred6 → IsPolynomialRingsEqZeroPred4 → IsSubmoduleCoeffAbsExistsPred → IsNormExistsPred78 → MatrixPrimeZmodStruct10

def IsAbelianHeightsEqPred624 : Prop := MatrixPrimeZmodStruct20 → MatrixPrimeZmodStruct10 → MatrixPrimeZmodStruct14

end Corollaries
