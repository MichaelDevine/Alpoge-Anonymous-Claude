module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix27

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def zmodSumDef_3 (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℤ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def numberFieldMatrixRingHomDef_5 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ →
    (∀ (γ : SL(2, ZMod p)) (K : Type) [Field K] (χ : aux_sym_540 p →+* K)
      (u : (Fin 3 → ZMod p) → aux_sym_540 p), χ p ≠ 0 →
      (∀ x, (u x : ℂ) = p ^ 6 * ∑ g ∈ S, aux_sym_9481 ρ (g * γ) (fun y => (zmodSumDef_3 n κ y : ℂ)) x) →
        ∃ x, χ (u x) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → ∑ g ∈ S, aux_sym_9481 ρ g (aux_sym_5297 κ τ) ≠ 0

def auxDef_4179 : Prop := matrixZmodPrimeDef_13 → auxDef_1951 → numberFieldMatrixRingHomDef_5

def auxDef_3567 : Prop :=
  numberFieldMatrixRingHomDef_5 → subgroupZmodPrimeDef_4 → matrixZmodPrimeDef_13 → numberFieldMatrixRingHomDef_6

def auxDef_4797 : Prop := numberFieldMatrixRingHomDef_5 → matrixZmodPrimeDef_5 → matrixZmodPrimeDef_13 → numberFieldMatrixRingHomDef_3

end AuxNs3019
