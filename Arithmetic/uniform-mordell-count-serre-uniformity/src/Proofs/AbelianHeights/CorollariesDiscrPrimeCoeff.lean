module
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod
public import Proofs.AbelianHeights.CorollariesMatrixSumPrime

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def IsDiscrPrimeCoeffExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ e : (Fin 2 → ZMod p) → ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      (∀ a τ, a ≠ 0 → e a τ = ModularForm.discriminant τ ^ (p - 1) * discrZmodZmodDef τ a) ∧
      (∀ a (γ : SL(2, ℤ)), a ≠ 0 → ((e a : ℍ → ℂ) ∣[((12 * (p - 1) : ℕ) : ℤ)] γ) =
        e (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a i, a ≠ 0 → (p : ℂ) ^ 12 * (qExpansion p (e a)).coeff i ∈ matrixZmodPrimeDef p) ∧
      ∀ a, a ≠ 0 → (qExpansion p (e a)).coeff 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0

def IsAbelianHeightsEqPred868 : Prop := IsHasSumExistsPred → IsDiscrPrimeCoeffExistsPred

def IsPrimeSpectrumMatrixPrimeNeZeroPred4 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p)
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j x y : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ →
    c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    (∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0 →
      ∀ (K : Type) [Field K] (χ : matrixZmodPrimeDef p →+* K)
      (u : (Fin 3 → ZMod p) → matrixZmodPrimeDef p), χ p ≠ 0 →
      (∀ z, (u z : ℂ) = p ^ 6 * ∑ g ∈ S, matrixZmodDef_28 ρ (g * γ) (fun y => (matrixSumZmodDef_2 n κ y : ℂ)) z) →
        ∃ z, χ (u z) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
    φ x = discrZmodZmodDef τ a + discrZmodZmodDef τ b → φ y = discrZmodZmodDef τ a * discrZmodZmodDef τ b →
    1 < w.valuation F j → w.valuation F (p : F) = 1 → w.valuation F x < 1 →
    w.valuation F y < 1 → ∑ g ∈ S, matrixZmodDef_28 ρ g (matrixDef_484 κ τ) ≠ 0

def IsAbelianHeightsEqPred626 : Prop :=
  IsMatrixPrimeZmodExistsPred6 → IsPolynomialRingsEqZeroPred4 → IsDiscrPrimeCoeffExistsPred → IsMatrixHasSumPrimeExistsPred → IsHasSumExistsPred →
    PrimeSpectrumValStruct4 → CardSumStruct18 → IsPrimeIffPred12 → IsPrimeSpectrumMatrixPrimeNeZeroPred4

def IsAbelianHeightsEqPred16 : Prop :=
  IsPrimeSpectrumMatrixPrimeNeZeroPred4 → IsMatrixPrimeCardNeZeroPred2 → IsMatrixPrimeZmodExistsPred6 → IsPrimeSpectrumMatrixPrimeNeZeroPred

end Corollaries
