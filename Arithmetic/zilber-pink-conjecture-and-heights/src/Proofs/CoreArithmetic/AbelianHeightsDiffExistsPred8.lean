module
public import Proofs.CoreArithmetic.AbelianHeightsDiffMatrixExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def IsDiffExistsPred8 : Prop :=
  ∀ (g : ℕ) (G H : (Fin g → ℂ) → ℂ), Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    ∃ A B : (Fin g → ℂ) → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ z, G z * B z = H z * A z) ∧
      ∀ A' B' : (Fin g → ℂ) → ℂ, Differentiable ℂ A' → Differentiable ℂ B' →
        (∀ z, G z * B' z = H z * A' z) →
          ∃ C : (Fin g → ℂ) → ℂ, Differentiable ℂ C ∧ ∀ z, B' z = C z * B z

def IsCoreArithmeticEqPred96 : Prop :=
  IsDiffExistsPred8 → IsDiffMatrixExistsPred8

end Arithmetic2.AbelianHeights
