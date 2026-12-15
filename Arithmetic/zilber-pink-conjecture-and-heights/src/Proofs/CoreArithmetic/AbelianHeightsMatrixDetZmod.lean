module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixPred14

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixDetZmodDef (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : ℂ :=
  if ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 then 1 else -1

def CoreArithmeticNs1756 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ CoreArithmeticNs3394 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

def IsMatrixAbsMemPred : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    CoreArithmeticNs3394 2 γ → γ ∈ Submonoid.closure {δ | CoreArithmeticNs1756 δ}

def IsMatrixDetExistsPred26 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
      IsMatrixPropPred14 (fromBlocks 1 (2 • B) 0 1) τ s ∧
        s ^ 2 = (matrixMatrixDef_60 (fromBlocks 1 (2 • B) 0 1) τ).det

def IsMatrixDetExistsPred10 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
      IsMatrixPropPred14 (fromBlocks 1 0 (2 • B) 1) τ s ∧
        s ^ 2 = (matrixMatrixDef_60 (fromBlocks 1 0 (2 • B) 1) τ).det

def IsMatrixDetExistsPred44 : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → CoreArithmeticNs3394 2 U →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
      IsMatrixPropPred14 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ s ∧
        s ^ 2 = (U.det : ℂ) * (matrixMatrixDef_60 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ).det

def IsCoreArithmeticEqPred2732 : Prop :=
  IsMatrixDetExistsPred48 → IsMatrixMemPred16 → IsMatrixAbsMemPred →
    IsMatrixDetExistsPred26 → IsMatrixDetExistsPred10 →
      IsMatrixDetExistsPred44 → IsMatrixDetExistsPred70

end Arithmetic2.AbelianHeights

