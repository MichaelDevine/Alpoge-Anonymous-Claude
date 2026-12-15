module

public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred196

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

def IsContMatrixAbsExistsPred4 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 (M * N) γ →
      ∃ (ε : CoreArithmeticNs3768 g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', IsMatrixLinearDvdPred2 M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | Siegel τ} ∧
        ContinuousOn h {x | Siegel x.1} ∧
        ∀ τ, Siegel τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * matrixDef_362 M τ z c

def IsCoreArithmeticEqPred1958 : Prop :=
  IsMatrixLtPred48 → IsMatrixExistsPred138 → IsDiffMatrixExistsPred2 → IsContMatrixExistsPred →
    IsDiffMatrixExistsPred16 → IsMatrixExistsPred136 → IsMatrixExistsPred90 →
    IsContMatrixAbsExistsPred4 → IsMatrixExistsPred202 → IsMatrixEventuallyPred6

end Arithmetic2.AbelianHeights
