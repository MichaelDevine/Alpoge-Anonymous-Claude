module
public import Proofs.PolynomialRings.AbelianHeightsMatrixMatrix138

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

def IsDiffMatrixExistsPred12 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ), F (z + matrixMatrixDef_138 M Ω m) = F z) →
    ∃ c : ℂ, ∀ z, F z = c

def IsDiffMatrixSumExistsPred2 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + matrixMatrixDef_138 M Ω m) = matrixDef_492 M Ω 1 m z * F z) →
    ∃ a : CoreArithmeticNs3768 g M → ℂ, ∀ z, F z = ∑ c, a c * matrixDef_362 M Ω z c

def IsDiffMatrixExistsPred4 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + matrixMatrixDef_138 M Ω m) = matrixDef_492 M Ω (e + 2) m z * F z) →
    ∃ (n : ℕ) (A B : Fin n → (Fin g → ℂ) → ℂ), (∀ i, Differentiable ℂ (A i)) ∧
      (∀ i, Differentiable ℂ (B i)) ∧
      (∀ i m z, A i (z + matrixMatrixDef_138 M Ω m) = matrixDef_492 M Ω 1 m z * A i z) ∧
      (∀ i m z, B i (z + matrixMatrixDef_138 M Ω m) = matrixDef_492 M Ω (e + 1) m z * B i z) ∧
      ∀ z, F z = ∑ i, A i z * B i z

def IsPolynomialRingsEqPred34 : Prop :=
  IsDiffMatrixExistsPred12 → IsDiffMatrixSumExistsPred2 → IsDiffMatrixExistsPred4 → IsMvpolyPolyDiffExistsPred4

end Arithmetic2.AbelianHeights
