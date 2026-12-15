module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def IsMatrixExistsPred238 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), Siegel τ →
    IsMatrixExistsPred224 2 τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (2 : ℂ) • matrixMatrixDef_236 τ p q

def IsMatrixExistsPred188 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel τ →
    IsMatrixExistsPred224 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • matrixMatrixDef_236 τ p q

def IsCoreArithmeticEqPred72 : Prop :=
  IsMatrixExistsPred238 → IsMatrixNeZeroPred4 → IsMatrixExistsPred188

end Arithmetic2.AbelianHeights
