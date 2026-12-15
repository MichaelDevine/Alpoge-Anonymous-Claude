module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetExistsPart3
public import Proofs.MatrixLinear.AbelianHeightsSumMatrix6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

def IsMatrixDetExistsPred74 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → CoreArithmeticNs3394 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
        sumMatrixDef_6 (matrixMatrixDef_20 γ τ) 0 0 ((matrixMatrixDef_60 γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
          (matrixMatrixDef_60 γ τ).det *
            exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
              (matrixMatrixDef_60 γ τ)⁻¹ᵀ) *ᵥ z)) *
            sumMatrixDef_6 τ 0 0 z ^ 2

end Arithmetic2.AbelianHeights

