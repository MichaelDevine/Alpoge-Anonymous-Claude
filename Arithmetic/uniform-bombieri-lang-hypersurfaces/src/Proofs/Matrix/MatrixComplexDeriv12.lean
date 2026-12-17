module
public import Proofs.MvPolynomial.MvpolyMatrixComplex30

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

def matrixComplexDerivDef_15 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + matrixComplexDef_85 M Ω m) * H z = G z * H (z + matrixComplexDef_85 M Ω m)) →
    ∃ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (A B : (Fin g → ℂ) → ℂ),
      (∀ m, Differentiable ℂ (φ m)) ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∃ z, B z ≠ 0) ∧ (∀ m z, B (z + matrixComplexDef_85 M Ω m) = exp (φ m z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def matrixComplexDerivDef_25 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (B : (Fin g → ℂ) → ℂ),
    (∀ m, Differentiable ℂ (φ m)) → Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + matrixComplexDef_85 M Ω m) = exp (φ m z) * B z) →
    ∃ (h : (Fin g → ℂ) → ℂ) (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ),
      Differentiable ℂ h ∧
      ∀ m z, exp (h (z + matrixComplexDef_85 M Ω m)) * B (z + matrixComplexDef_85 M Ω m) =
        exp (α m + β m ⬝ᵥ z) * (exp (h z) * B z)

def auxDef_12075 : Prop :=
  matrixComplexDerivDef_15 → matrixComplexDerivDef_25 → matrixComplexDerivDef_34

end aux_sym_5167.aux_sym_6953
