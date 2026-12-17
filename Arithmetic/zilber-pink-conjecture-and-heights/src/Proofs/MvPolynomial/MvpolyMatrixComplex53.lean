module
public import Proofs.MvPolynomial.MvpolyMatrixComplex30

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial Complex

variable {g : ℕ}

def matrixComplexDerivDef_21 : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ), F (z + matrixComplexDef_85 M Ω m) = F z) →
    ∃ c : ℂ, ∀ z, F z = c

def matrixComplexDerivDef_9 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + matrixComplexDef_85 M Ω m) = matrixComplexExpDef_15 M Ω 1 m z * F z) →
    ∃ a : aux_sym_10374 g M → ℂ, ∀ z, F z = ∑ c, a c * aux_sym_3667 M Ω z c

def matrixComplexDerivDef_12 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + matrixComplexDef_85 M Ω m) = matrixComplexExpDef_15 M Ω (e + 2) m z * F z) →
    ∃ (n : ℕ) (A B : Fin n → (Fin g → ℂ) → ℂ), (∀ i, Differentiable ℂ (A i)) ∧
      (∀ i, Differentiable ℂ (B i)) ∧
      (∀ i m z, A i (z + matrixComplexDef_85 M Ω m) = matrixComplexExpDef_15 M Ω 1 m z * A i z) ∧
      (∀ i m z, B i (z + matrixComplexDef_85 M Ω m) = matrixComplexExpDef_15 M Ω (e + 1) m z * B i z) ∧
      ∀ z, F z = ∑ i, A i z * B i z

def auxDef_533 : Prop :=
  matrixComplexDerivDef_21 → matrixComplexDerivDef_9 → matrixComplexDerivDef_12 → mvpolyMatrixComplexDef_26

end aux_sym_5167.aux_sym_6953
