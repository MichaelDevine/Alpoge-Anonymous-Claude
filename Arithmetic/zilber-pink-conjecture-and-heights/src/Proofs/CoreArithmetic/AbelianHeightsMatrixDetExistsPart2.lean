module
public import Proofs.PolynomialRings.AbelianHeightsMatrix34
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred84

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

def IsMatrixDetExistsPred38 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A *ᵥ z) c = h z * matrixDef_362 M τ z c) →
            h 0 ^ 2 * A.det = 1

end Arithmetic2.AbelianHeights
