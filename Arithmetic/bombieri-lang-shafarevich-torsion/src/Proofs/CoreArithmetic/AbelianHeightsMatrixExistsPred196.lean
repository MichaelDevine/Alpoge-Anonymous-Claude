module

public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred54
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred84

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def IsMatrixExistsPred196 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ),
    (∃ c, matrixDef_668 M τ c ≠ 0) → (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
      ∃ O ∈ nhds (matrixDef_232 M τ z₀), ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
        (s r : ℂ), matrixDef_34 M τ' z s r ∈ O → s ≠ 0 ∧ r ≠ 0

def IsContMatrixAbsEqPred : Prop :=
  ∀ g M : ℕ, ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
    matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2) {p | Siegel p.1}

def IsCompactMatrixExistsPred : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
      ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
        (∀ p ∈ K, Siegel p.1) ∧ ∃ O ∈ nhds (matrixDef_232 M τ z₀),
          ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel τ' →
            matrixDef_34 M τ' z s r ∈ O →
            ∃ p ∈ K, matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2 = matrixDef_34 M τ' z s r

def IsMatrixEventuallyPred6 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
      ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, Siegel p.1 →
        matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2 = matrixDef_232 M τ z₀ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, Siegel q.1 →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel τ'' ∧
            matrixDef_34 M τ'' z' s' r' = matrixDef_34 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def IsCoreArithmeticEqPred102 : Prop :=
  IsContMatrixAbsEqPred → IsCompactMatrixExistsPred → IsMatrixEventuallyPred6 →
    IsMatrixExistsPred54

def IsCoreArithmeticEqPred644 : Prop :=
  IsMatrixExistsPred182 → IsMatrixExistsPred150 → IsMatrixExistsPred136 → IsMatrixExistsPred54

end Arithmetic2.AbelianHeights
