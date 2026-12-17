module
public import Proofs.Matrix.MatrixRingHomZmod5
public import Proofs.Matrix.MatrixDetTrace26

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 IsDedekindDomain NumberField UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def zmodSumDef_3 (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def matrixZmodFinsetDef_5 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) : Prop :=
  R ⊆ matrixZmodFinsetDef_7 J ∧ (∀ g ∈ matrixZmodFinsetDef_7 J, g ∈ R ∨ -g ∈ R) ∧ ∀ g ∈ R, -g ∉ R

noncomputable def matrixZmodComplexDef_15 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (R : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ R, aux_sym_9481 ρ g φ

def AuxNs1886 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (L : Subfield ℂ)
    (v : AbsoluteValue L ℝ), 5 ≤ p → matrixZmodComplexDef_7 ρ → IsNonarchimedean v →
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      ∀ g x y, ∃ a : L, (a : ℂ) = ρ g x y ∧ v a ≤ 1 ∧ (ρ g x y ≠ 0 → v a = 1)

def matrixDetTraceDef_4 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (L : Subfield ℂ) (v : AbsoluteValue L ℝ), auxDef_5059 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → matrixZmodFinsetDef_5 J R →
    IsNonarchimedean v → (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      (∀ x, ∃ a : L, (a : ℂ) = aux_sym_9481 ρ h (matrixZmodComplexDef_15 ρ R (zmodSumDef_3 n κ)) x ∧ v a ≤ 1) ∧
        ∃ x, ∃ a : L, (a : ℂ) = aux_sym_9481 ρ h (matrixZmodComplexDef_15 ρ R (zmodSumDef_3 n κ)) x ∧ v a = 1

def AuxNs1943 : Prop := matrixDetTraceDef_6 → AuxNs1886 → matrixDetTraceDef_4

def AuxNs6421 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (w : HeightOneSpectrum (𝓞 F))
    (p M : ℕ) [Fact p.Prime], w.valuation F (p : F) = 1 → 1 < w.valuation F j →
    ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧ (∀ x, φ x ∈ L) ∧
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L ∧ (∀ a : L, (a : ℂ) = φ j → 1 < v a) ∧
      (∀ a : L, (a : ℂ) = p → v a = 1) ∧ ∃ S : Finset L, M < S.card ∧
        ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1

def AuxNs5730 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (X : Type) [Fintype X] (U : Finset (X → L)),
    IsNonarchimedean v → (∀ u ∈ U, ∀ x, v (u x) ≤ 1) → (∀ u ∈ U, ∃ x, v (u x) = 1) →
    (∃ S : Finset L, U.card * Fintype.card X < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1) →
      ∃ l : X → L, (∀ x, v (l x) ≤ 1) ∧ ∀ u ∈ U, v (∑ x, l x * u x) = 1

def AuxNs1783 : Prop :=
  matrixZmodPrimeDef_13 → AuxNs6855 → auxDef_1951 → matrixDetTraceDef_4 → AuxNs6421 → AuxNs5730 →
    numberFieldMatrixRingHomDef_3

end aux_sym_5167.AuxNs105.aux_sym_66
