module
public import Proofs.PolynomialRings.AbelianHeightsMatrixMatrix138

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

def IsDiffMatrixExistsPred8 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + matrixMatrixDef_138 M Ω m) * H z = G z * H (z + matrixMatrixDef_138 M Ω m)) →
    ∃ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (A B : (Fin g → ℂ) → ℂ),
      (∀ m, Differentiable ℂ (φ m)) ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∃ z, B z ≠ 0) ∧ (∀ m z, B (z + matrixMatrixDef_138 M Ω m) = exp (φ m z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def IsDiffMatrixExistsPred14 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (B : (Fin g → ℂ) → ℂ),
    (∀ m, Differentiable ℂ (φ m)) → Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + matrixMatrixDef_138 M Ω m) = exp (φ m z) * B z) →
    ∃ (h : (Fin g → ℂ) → ℂ) (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ),
      Differentiable ℂ h ∧
      ∀ m z, exp (h (z + matrixMatrixDef_138 M Ω m)) * B (z + matrixMatrixDef_138 M Ω m) =
        exp (α m + β m ⬝ᵥ z) * (exp (h z) * B z)

def IsCoreArithmeticEqPred2574 : Prop :=
  IsDiffMatrixExistsPred8 → IsDiffMatrixExistsPred14 → IsDiffMatrixExistsPred18

end Arithmetic2.AbelianHeights
