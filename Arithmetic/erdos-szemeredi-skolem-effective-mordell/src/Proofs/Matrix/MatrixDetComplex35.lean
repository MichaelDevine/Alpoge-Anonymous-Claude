module
public import Proofs.Matrix.MatrixDetComplex24

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixComplexExpDef_5 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) : Prop :=
  ∀ z : Fin g → ℂ,
    matrixComplexExpDef_12 (matrixComplexDef_3 γ τ) 0 0 ((matrixComplexDef_27 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
          (matrixComplexDef_27 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * matrixComplexExpDef_12 τ 0 0 z

def matrixDetComplexDef_3 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → AuxNs5772 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ s : ℂ, matrixComplexExpDef_5 γ τ s →
        s ^ 2 = (matrixComplexDef_27 γ τ).det

def matrixDetComplexDef_54 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ ∈ symplecticGroup (Fin g) ℤ → AuxNs5772 2 γ → ∃ c : ℂ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ s : ℂ, matrixComplexExpDef_5 γ τ s →
        s ^ 2 = c * (matrixComplexDef_27 γ τ).det

def matrixDetComplexDef_68 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → AuxNs5772 K γ →
      ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ s : ℂ, matrixComplexExpDef_5 γ τ s ∧
        s ^ 2 = (matrixComplexDef_27 γ τ).det

def matrixComplexDef_195 : Prop :=
  ∀ (g : ℕ) (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ₁ ∈ symplecticGroup (Fin g) ℤ → γ₂ ∈ symplecticGroup (Fin g) ℤ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ s₁ s₂ : ℂ,
        matrixComplexExpDef_5 γ₁ (matrixComplexDef_3 γ₂ τ) s₁ → matrixComplexExpDef_5 γ₂ τ s₂ →
          matrixComplexExpDef_5 (γ₁ * γ₂) τ (s₁ * s₂)

def auxDef_12080 : Prop :=
  matrixDetComplexDef_54 → matrixDetComplexDef_68 → matrixDetComplexDef_3

end aux_sym_5167.aux_sym_6953

