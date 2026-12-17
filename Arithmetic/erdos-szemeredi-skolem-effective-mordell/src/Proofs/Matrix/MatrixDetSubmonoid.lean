module
public import Proofs.Matrix.MatrixDetComplex35

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixDetZmodDef (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : ℂ :=
  if ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 then 1 else -1

def AuxNs3018 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ AuxNs5772 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

def matrixSubmonoidDef : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    AuxNs5772 2 γ → γ ∈ Submonoid.closure {δ | AuxNs3018 δ}

def matrixDetComplexDef_29 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ s : ℂ,
      matrixComplexExpDef_5 (fromBlocks 1 (2 • B) 0 1) τ s ∧
        s ^ 2 = (matrixComplexDef_27 (fromBlocks 1 (2 • B) 0 1) τ).det

def matrixDetComplexDef_9 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ s : ℂ,
      matrixComplexExpDef_5 (fromBlocks 1 0 (2 • B) 1) τ s ∧
        s ^ 2 = (matrixComplexDef_27 (fromBlocks 1 0 (2 • B) 1) τ).det

def matrixDetComplexDef_45 : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → AuxNs5772 2 U →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ s : ℂ,
      matrixComplexExpDef_5 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ s ∧
        s ^ 2 = (U.det : ℂ) * (matrixComplexDef_27 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ).det

def auxDef_12634 : Prop :=
  matrixDetComplexDef_54 → matrixComplexDef_195 → matrixSubmonoidDef →
    matrixDetComplexDef_29 → matrixDetComplexDef_9 →
      matrixDetComplexDef_45 → matrixDetComplexDef_68

end aux_sym_5167.aux_sym_6953

