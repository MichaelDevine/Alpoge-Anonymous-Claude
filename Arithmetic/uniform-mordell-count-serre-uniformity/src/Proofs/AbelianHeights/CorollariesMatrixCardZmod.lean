module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def IsMatrixCardZmodExistsPred2 (H : Subgroup SL(2, ZMod p)) : Prop :=
  (-1 : SL(2, ZMod p)) ∈ H ∧ Nat.card H ≤ 120 ∧
    ∀ g ∈ H, ∃ n ∈ Finset.Icc 1 5, g ^ n = 1 ∨ g ^ n = -1

noncomputable def zmodMatrixZmodDef_12 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ Finset.univ.filter (· ∈ H), matrixZmodDef_28 ρ g φ

def IsZmodPrimeExistsPred {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (G : Subgroup (GL (Fin 2) (ZMod p))),
    IsInjZmodEqZeroPred W p e ∧ (∀ σ, ∃ g ∈ G, ∀ v, schemesCurvesDef_452 W σ (e v) = e (g.1 *ᵥ v)) ∧
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
    ∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))

def IsPrimeCardZmodNeZeroPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (H : Subgroup SL(2, ZMod p))
    (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p)) (ν : ZMod p)
    (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → abelianHeightsDef_732 ≤ p → IsMatrixCardZmodExistsPred2 H →
    (∀ g ∈ s, g ∈ H) → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 5000 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def IsAbelianHeightsEqPred610 : Prop := CombinatoricsGraphNs78 → IsPrimeCardZmodNeZeroPred2

def IsPrimeSpectrumDiscrMatrixLePred2 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), abelianHeightsDef_732 ≤ p → IsPrimeZmodDvdPred p n s k →
    IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → IsMatrixCardZmodExistsPred2 H →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → zmodMatrixZmodDef_12 ρ H (matrixDef_484 κ τ) ≠ 0

def IsAbelianHeightsEqPred350 : Prop :=
  IsPrimeCardZmodNeZeroPred2 → IsMatrixPrimeZmodExistsPred6 → IsPolynomialRingsEqZeroPred4 → IsPrimeSpectrumDiscrMatrixLePred2

def PrimeSpectrumFinrankPrimeStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → 20 ≤ p → 120 * finrank ℚ F + 1 < p →
    IsZmodPrimeExistsPred W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * valPrimeSpectrumDef_6 w (jInv W) ≤ 12 * valPrimeSpectrumDef_6 w (p : F)

def IsAbelianHeightsEqPred154 : Prop :=
  AbelianHeightsStruct120 → AbelianHeightsStruct228 → PrimeProdZmodStruct → MatrixPrimeZmodStruct16 → CoreArithmeticNs1998 → MatrixLinearNs2628 →
    IsNormExistsPred78 → PrimeSpectrumFinrankPrimeStruct2

def IsMatrixPrimeZmodNeZeroPred2 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (τ : ℍ), abelianHeightsDef_732 ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → ρ (-1) * ρ (-1) = 1 →
    matrixZmodDef_28 ρ (-1) (matrixDef_484 κ τ) = matrixDef_484 κ τ → IsMatrixCardZmodExistsPred2 H →
    τ ∈ ModularGroup.fd → log p ^ 20 ≤ τ.im → zmodMatrixZmodDef_12 ρ H (matrixDef_484 κ τ) ≠ 0

def IsAbelianHeightsEqPred360 : Prop := IsPrimeNormAbsExistsPred → IsMatrixPrimeZmodNeZeroPred2

def IsAbelianHeightsEqPred1148 : Prop :=
  CoreArithmeticNs1998 → MatrixLinearNs2628 → IsMatrixPrimeZmodExistsPred6 → IsPolynomialRingsEqZeroPred4 → IsSubmoduleCoeffAbsExistsPred → IsNormExistsPred78 →
    MatrixPrimeZmodStruct16 → IsPrimeSpectrumDiscrMatrixLePred2 → PrimeSpectrumFinrankPrimeStruct2 → IsMatrixPrimeZmodNeZeroPred2 →
      FinrankPrimeZmodStruct

end Corollaries
