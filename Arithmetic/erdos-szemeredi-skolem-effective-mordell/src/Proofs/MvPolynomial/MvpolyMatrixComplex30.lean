module
public import Proofs.MvPolynomial.MvpolyMatrixDet65

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial Complex

variable {g : ℕ}

def matrixComplexDef_85 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m : Fin g ⊕ Fin g → ℤ) : Fin g → ℂ :=
  (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def matrixComplexExpDef_15 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (e : ℕ) (m : Fin g ⊕ Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (e * (-(Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ
      Ω *ᵥ fun j => (M : ℂ) * m (Sum.inl j))) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ z)))

def matrixComplexDerivDef_34 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + matrixComplexDef_85 M Ω m) * H z = G z * H (z + matrixComplexDef_85 M Ω m)) →
    ∃ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (A B : (Fin g → ℂ) → ℂ), Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ m z, A (z + matrixComplexDef_85 M Ω m) = exp (α m + β m ⬝ᵥ z) * A z) ∧
      (∀ m z, B (z + matrixComplexDef_85 M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def matrixComplexDerivDef_20 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (B : (Fin g → ℂ) → ℂ), Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + matrixComplexDef_85 M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) →
    ∃ (e : ℕ) (S : (Fin g → ℂ) → ℂ), Differentiable ℂ S ∧ (∃ z, S z ≠ 0) ∧
      ∀ m z, S (z + matrixComplexDef_85 M Ω m) * exp (α m + β m ⬝ᵥ z) = matrixComplexExpDef_15 M Ω e m z * S z

def mvpolyMatrixComplexDef_26 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + matrixComplexDef_85 M Ω m) = matrixComplexExpDef_15 M Ω e m z * F z) →
    ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ, P.IsHomogeneous e ∧
      ∀ z, F z = eval (fun c => aux_sym_3667 M Ω z c) P

def auxDef_6561 : Prop :=
  matrixComplexDerivDef_34 → matrixComplexDerivDef_20 → mvpolyMatrixComplexDef_26 → mvpolyMatrixComplexDef_21

end aux_sym_5167.aux_sym_6953
