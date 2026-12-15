module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def IsMatrixPropPred14 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) : Prop :=
  ∀ z : Fin g → ℂ,
    sumMatrixDef_6 (matrixMatrixDef_20 γ τ) 0 0 ((matrixMatrixDef_60 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
          (matrixMatrixDef_60 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * sumMatrixDef_6 τ 0 0 z

def IsMatrixDetExistsPred6 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → CoreArithmeticNs3394 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ s : ℂ, IsMatrixPropPred14 γ τ s →
        s ^ 2 = (matrixMatrixDef_60 γ τ).det

def IsMatrixDetExistsPred48 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ ∈ symplecticGroup (Fin g) ℤ → CoreArithmeticNs3394 2 γ → ∃ c : ℂ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ s : ℂ, IsMatrixPropPred14 γ τ s →
        s ^ 2 = c * (matrixMatrixDef_60 γ τ).det

def IsMatrixDetExistsPred70 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → CoreArithmeticNs3394 K γ →
      ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ, IsMatrixPropPred14 γ τ s ∧
        s ^ 2 = (matrixMatrixDef_60 γ τ).det

def IsMatrixMemPred16 : Prop :=
  ∀ (g : ℕ) (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ₁ ∈ symplecticGroup (Fin g) ℤ → γ₂ ∈ symplecticGroup (Fin g) ℤ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ s₁ s₂ : ℂ,
        IsMatrixPropPred14 γ₁ (matrixMatrixDef_20 γ₂ τ) s₁ → IsMatrixPropPred14 γ₂ τ s₂ →
          IsMatrixPropPred14 (γ₁ * γ₂) τ (s₁ * s₂)

def IsCoreArithmeticEqPred2576 : Prop :=
  IsMatrixDetExistsPred48 → IsMatrixDetExistsPred70 → IsMatrixDetExistsPred6

end Arithmetic2.AbelianHeights

