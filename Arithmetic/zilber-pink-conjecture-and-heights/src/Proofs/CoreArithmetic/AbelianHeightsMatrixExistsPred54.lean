module
public import Proofs.PolynomialRings.AbelianHeightsMatrix220

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def IsMatrixExistsPred54 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (matrixDef_232 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel τ' →
          matrixDef_34 M τ' z s r ∈ O →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel τ'' ∧
            matrixDef_34 M τ'' z' s' r' = matrixDef_34 M τ' z s r ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def IsCoreArithmeticEqPred1282 : Prop :=
  IsPolynomialRingsExistsPred38 → IsMatrixExistsPred114 → IsMatrixExistsPred54 → IsMatrixExistsPred174

end Arithmetic2.AbelianHeights
