module
public import Proofs.AbelianHeights.CorollariesMatrixCardZmod

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def matrixSumZmodDef_2 (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℤ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def IsPrimeSpectrumMatrixPrimeNeZeroPred2 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ →
    (∀ (γ : SL(2, ZMod p)) (K : Type) [Field K] (χ : matrixZmodPrimeDef p →+* K)
      (u : (Fin 3 → ZMod p) → matrixZmodPrimeDef p), χ p ≠ 0 →
      (∀ x, (u x : ℂ) = p ^ 6 * ∑ g ∈ S, matrixZmodDef_28 ρ (g * γ) (fun y => (matrixSumZmodDef_2 n κ y : ℂ)) x) →
        ∃ x, χ (u x) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → ∑ g ∈ S, matrixZmodDef_28 ρ g (matrixDef_484 κ τ) ≠ 0

def IsAbelianHeightsEqPred344 : Prop := IsMatrixPrimeZmodExistsPred6 → IsPolynomialRingsEqZeroPred4 → IsPrimeSpectrumMatrixPrimeNeZeroPred2

def IsAbelianHeightsEqPred286 : Prop :=
  IsPrimeSpectrumMatrixPrimeNeZeroPred2 → IsPrimeCardZmodNeZeroPred2 → IsMatrixPrimeZmodExistsPred6 → IsPrimeSpectrumDiscrMatrixLePred2

def IsAbelianHeightsEqPred396 : Prop := IsPrimeSpectrumMatrixPrimeNeZeroPred2 → IsMatrixPrimeCardNeZeroPred → IsMatrixPrimeZmodExistsPred6 → IsPrimeSpectrumDiscrMatrixLePred

end Corollaries
