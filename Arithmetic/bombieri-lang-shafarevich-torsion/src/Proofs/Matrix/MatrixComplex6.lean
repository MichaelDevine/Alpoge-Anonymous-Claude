module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def matrixComplexDef_188 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), AuxNs1421 τ →
    matrixComplexDef_174 2 τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (2 : ℂ) • aux_sym_8733 τ p q

def matrixComplexDef_144 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 0 < N → 2 ∣ N → AuxNs1421 τ →
    matrixComplexDef_174 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • aux_sym_8733 τ p q

def auxDef_492 : Prop :=
  matrixComplexDef_188 → matrixComplexDef_55 → matrixComplexDef_144

end aux_sym_5167.aux_sym_6953
