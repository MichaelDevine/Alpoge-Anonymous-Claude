import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixTrace7
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def matrixCardDef_2 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ aux_sym_3620.E 1 R₀ ∧
  0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), aux_sym_7418 c Q χ → Q.PosDef ∧ aux_sym_7418 c' Q⁻¹ fun i => (χ i)⁻¹
def matrixCardDef_8 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ aux_sym_3620.E 2 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), aux_sym_7418 c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def auxDef_3717 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ aux_sym_3620.E 2 R₀ ∧
  0 < c' ∧ ∀ τ : aux_sym_3628 g, AuxNs143 c τ →
  aux_sym_7418 c' (aux_sym_9137 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(aux_sym_822 τ + aux_sym_209 (τ.map im)) i j| ≤ 1
def matrixTraceSubmoduleDef_2 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ aux_sym_3620.E 5 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), aux_sym_7418 c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((matrixDef_73 A)ᵀ * Q * matrixDef_73 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (matrixDef_73 A)ᵀ * Q ∈ Submodule.span ℝ (matrixDef_73 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν

end aux_sym_9078
