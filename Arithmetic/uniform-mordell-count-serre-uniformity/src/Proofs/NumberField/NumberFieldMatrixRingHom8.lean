module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix34
public import Proofs.NumberField.NumberFieldPowerSeriesMatrix

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def zmodPrimeComplexDef_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ e : (Fin 2 → ZMod p) → ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      (∀ a τ, a ≠ 0 → e a τ = ModularForm.discriminant τ ^ (p - 1) * zmodComplexDef_5 τ a) ∧
      (∀ a (γ : SL(2, ℤ)), a ≠ 0 → ((e a : ℍ → ℂ) ∣[((12 * (p - 1) : ℕ) : ℤ)] γ) =
        e (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a i, a ≠ 0 → (p : ℂ) ^ 12 * (qExpansion p (e a)).coeff i ∈ aux_sym_540 p) ∧
      ∀ a, a ≠ 0 → (qExpansion p (e a)).coeff 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0

def auxDef_10570 : Prop := powerSeriesComplexAnalyticDef → zmodPrimeComplexDef_11

def numberFieldMatrixRingHomDef_7 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p)
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j x y : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
    c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    (∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0 →
      ∀ (K : Type) [Field K] (χ : aux_sym_540 p →+* K)
      (u : (Fin 3 → ZMod p) → aux_sym_540 p), χ p ≠ 0 →
      (∀ z, (u z : ℂ) = p ^ 6 * ∑ g ∈ S, aux_sym_9481 ρ (g * γ) (fun y => (zmodSumDef_3 n κ y : ℂ)) z) →
        ∃ z, χ (u z) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
    φ x = zmodComplexDef_5 τ a + zmodComplexDef_5 τ b → φ y = zmodComplexDef_5 τ a * zmodComplexDef_5 τ b →
    1 < w.valuation F j → w.valuation F (p : F) = 1 → w.valuation F x < 1 →
    w.valuation F y < 1 → ∑ g ∈ S, aux_sym_9481 ρ g (aux_sym_5297 κ τ) ≠ 0

def auxDef_7320 : Prop :=
  matrixZmodPrimeDef_13 → auxDef_1951 → zmodPrimeComplexDef_11 → matrixZmodPrimeDef → powerSeriesComplexAnalyticDef →
    numberFieldRingHomSubfieldDef → cardSumDef_14 → ringHomSubfieldPrimeDef_2 → numberFieldMatrixRingHomDef_7

def auxDef_472 : Prop :=
  numberFieldMatrixRingHomDef_7 → matrixZmodPrimeDef_17 → matrixZmodPrimeDef_13 → weierstrassNumberFieldMatrixDef_5

end AuxNs3019
