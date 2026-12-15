module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticStruct24
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticNs2520

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries IsDedekindDomain NumberField UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def matrixSumZmodDef_2 (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def IsMatrixZmodMatrixMemPred (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) : Prop :=
  R ⊆ matrixZmodMatrixDef_20 J ∧ (∀ g ∈ matrixZmodMatrixDef_20 J, g ∈ R ∨ -g ∈ R) ∧ ∀ g ∈ R, -g ∉ R

noncomputable def zmodMatrixZmodDef_14 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (R : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ R, matrixZmodDef_28 ρ g φ

def CombinatoricsGraphNs260 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (L : Subfield ℂ)
    (v : AbsoluteValue L ℝ), 5 ≤ p → IsMatrixZmodMatrixExistsPred2 ρ → IsNonarchimedean v →
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      ∀ g x y, ∃ a : L, (a : ℂ) = ρ g x y ∧ v a ≤ 1 ∧ (ρ g x y ≠ 0 → v a = 1)

def IsMatrixDetPrimeNeZeroPred4 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (L : Subfield ℂ) (v : AbsoluteValue L ℝ), abelianHeightsDef_344 ≤ p → IsPrimeZmodDvdPred p n s k →
    IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → IsMatrixZmodMatrixMemPred J R →
    IsNonarchimedean v → (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      (∀ x, ∃ a : L, (a : ℂ) = matrixZmodDef_28 ρ h (zmodMatrixZmodDef_14 ρ R (matrixSumZmodDef_2 n κ)) x ∧ v a ≤ 1) ∧
        ∃ x, ∃ a : L, (a : ℂ) = matrixZmodDef_28 ρ h (zmodMatrixZmodDef_14 ρ R (matrixSumZmodDef_2 n κ)) x ∧ v a = 1

def MatrixLinearCubeNs : Prop := IsMatrixDetPrimeNeZeroPred6 → CombinatoricsGraphNs260 → IsMatrixDetPrimeNeZeroPred4

def SchemesCurvesPointsNs4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (w : HeightOneSpectrum (𝓞 F))
    (p M : ℕ) [Fact p.Prime], w.valuation F (p : F) = 1 → 1 < w.valuation F j →
    ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧ (∀ x, φ x ∈ L) ∧
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L ∧ (∀ a : L, (a : ℂ) = φ j → 1 < v a) ∧
      (∀ a : L, (a : ℂ) = p → v a = 1) ∧ ∃ S : Finset L, M < S.card ∧
        ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1

def MatrixLinearNs2400 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (X : Type) [Fintype X] (U : Finset (X → L)),
    IsNonarchimedean v → (∀ u ∈ U, ∀ x, v (u x) ≤ 1) → (∀ u ∈ U, ∃ x, v (u x) = 1) →
    (∃ S : Finset L, U.card * Fintype.card X < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1) →
      ∃ l : X → L, (∀ x, v (l x) ≤ 1) ∧ ∀ u ∈ U, v (∑ x, l x * u x) = 1

def MatrixLinearIntegralNs : Prop :=
  IsMatrixPrimeZmodExistsPred6 → CoreArithmeticNs3986 → IsPolynomialRingsEqZeroPred4 → IsMatrixDetPrimeNeZeroPred4 → SchemesCurvesPointsNs4 → MatrixLinearNs2400 →
    IsPrimeSpectrumDiscrMatrixLePred

end Arithmetic2.Variants.MatrixLinearNs12
