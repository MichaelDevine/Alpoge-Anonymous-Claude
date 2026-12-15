module
public import Proofs.PolynomialRings.AbelianHeightsDiffMatrixExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixDef_126 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) (a : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let u : Fin g → ℂ := fun j => (M : ℂ) * ℓ j + (a j : ℂ) / (k * M)
    exp (Real.pi * I * k * (u ⬝ᵥ Ω *ᵥ u) + 2 * Real.pi * I * k * (u ⬝ᵥ z))

def IsDiffMatrixLtPred : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (k : ℕ), 0 < k → ∀ a : Fin g → ℤ, Differentiable ℂ (matrixDef_126 M Ω k a) ∧
      ∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
        matrixDef_126 M Ω k a (z + matrixMatrixDef_138 M Ω m) =
          matrixDef_492 M Ω k m z * matrixDef_126 M Ω k a z

def IsDiffMatrixSumExistsPred : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (k : ℕ), 0 < k → ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + matrixMatrixDef_138 M Ω m) = matrixDef_492 M Ω k m z * F z) →
    ∃ c : (Fin g → Fin (k * M ^ 2)) → ℂ,
      ∀ z, F z = ∑ a, c a * matrixDef_126 M Ω k (fun j => (a j : ℤ)) z

def IsMatrixCoeffSumExistsPred : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (e : ℕ) (c : Fin g → ℤ),
    ∃ coeff : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ, ∀ z,
      matrixDef_126 M Ω (e + 2) c z = ∑ a, ∑ b, coeff a b *
        (matrixDef_126 M Ω 1 (fun j => (a j : ℤ)) z *
          matrixDef_126 M Ω (e + 1) (fun j => (b j : ℤ)) z)

def IsCoreArithmeticEqPred148 : Prop :=
  IsDiffMatrixLtPred → IsDiffMatrixSumExistsPred → IsMatrixCoeffSumExistsPred →
    IsDiffMatrixExistsPred4

end Arithmetic2.AbelianHeights
