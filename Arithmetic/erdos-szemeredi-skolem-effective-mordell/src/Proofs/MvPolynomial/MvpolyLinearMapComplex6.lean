module

public import Proofs.MvPolynomial.MvpolyMatrixRingHom23

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

def mvpolyLinearMapComplexDef_8 (g M : ℕ) : Prop :=
  0 < M → ∀ (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M),
    ∃ (ι : Type) (ℓ : ι → (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ ×
        MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) →ₗ[ℂ] ℂ),
      (∀ i m, ℓ i (monomial m 1, 0) ∈ subfieldComplexDef M ∧
        ℓ i (0, monomial m 1) ∈ subfieldComplexDef M) ∧
      ∀ A B, mvpolyMatrixComplexDef_6 M I b A B ↔ ∀ i, ℓ i (A, B) = 0

def auxDef_3571 : Prop :=
  ∀ g M : ℕ, mvpolyMatrixComplexDef_18 g M → matrixDef_301 g M → matrixComplexNormDef_13 g →
    mvpolyLinearMapComplexDef_8 g M

end aux_sym_5167.aux_sym_6953
