module
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

def IsMatrixExistsPred232 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      γ ∈ symplecticGroup (Fin g) ℤ → CoreArithmeticNs3394 (M * N) γ → Siegel τ →
        IsMatrixMatrixExistsPred16 M τ (matrixMatrixDef_20 γ τ) → IsMvpolyPolyMatrixMemPred M γ

def IsCoreArithmeticEqPred110 : Prop :=
  IsMatrixExistsPred222 → IsMatrixExistsPred202 → IsMatrixExistsPred232

def IsMatrixExistsPred218 : Prop :=
  ∀ g : ℕ, ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrixMatrixDef_20 γ τ = τ → γ = 1 ∨ γ = -1

def IsMatrixEqPred32 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), matrixMatrixDef_20 1 τ = τ

def IsDiffMatrixEqPred4 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M), Siegel τ →
    Differentiable ℂ fun z => matrixDef_362 M τ z c

def IsDiffMatrixExistsPred : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : (Fin g → ℂ) → ℂ), 0 < K → Siegel τ →
    Differentiable ℂ κ → (∀ z, κ z ≠ 0) →
    (∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • matrixMatrixDef_236 τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z) →
    ∃ (Q : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ z = Complex.exp (z ⬝ᵥ Q *ᵥ z + a ⬝ᵥ z + c)

def IsMatrixExistsPred30 : Prop :=
  ∀ (g N : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 2 ≤ N → Siegel τ →
    Siegel τ' → (∀ z, IsMatrixExistsPred224 N τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        matrixMatrixDef_128 N τ' (R *ᵥ z + b) = Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • matrixMatrixDef_128 N τ z

def IsCoreArithmeticEqPred2680 : Prop :=
  IsDiffMatrixEqPred4 → IsMatrixNeZeroPred6 → IsMatrixExistsPred136 → IsMatrixEqPred70 →
    IsDiffMatrixExistsPred → IsMatrixExistsPred30

def IsCoreArithmeticEqPred1462 : Prop :=
  IsMatrixEqPred70 → IsMatrixNeZeroPred6 → IsMatrixExistsPred30 → IsMatrixExistsPred90

end Arithmetic2.AbelianHeights
