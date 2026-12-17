module
public import Proofs.Matrix.MatrixDetComplex44
public import Proofs.Matrix.MatrixSubmoduleComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

def matrixDetComplexDef_72 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → AuxNs5772 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin g → ℂ,
        matrixComplexExpDef_12 (matrixComplexDef_3 γ τ) 0 0 ((matrixComplexDef_27 γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
          (matrixComplexDef_27 γ τ).det *
            exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
              (matrixComplexDef_27 γ τ)⁻¹ᵀ) *ᵥ z)) *
            matrixComplexExpDef_12 τ 0 0 z ^ 2

end aux_sym_5167.aux_sym_6953

