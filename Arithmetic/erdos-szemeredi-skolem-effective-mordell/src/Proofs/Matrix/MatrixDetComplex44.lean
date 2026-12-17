module
public import Proofs.Matrix.MatrixDetComplex31

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

def matrixDetComplexDef_17 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c = h z * aux_sym_3667 M τ z c) →
            IsUnit (matrixComplexDef_27 γ τ).det ∧ A = (matrixComplexDef_27 γ τ)⁻¹ᵀ

def matrixDetComplexDef_25 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c = h z * aux_sym_3667 M τ z c) →
            h 0 ^ 2 = (matrixComplexDef_27 γ τ).det

end aux_sym_5167.aux_sym_6953

