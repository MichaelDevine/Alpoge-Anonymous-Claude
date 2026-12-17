module
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

def matrixComplexDef_185 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      γ ∈ symplecticGroup (Fin g) ℤ → AuxNs5772 (M * N) γ → AuxNs1421 τ →
        matrixComplexDef_166 M τ (matrixComplexDef_3 γ τ) → matrixDef_304 M γ

def auxDef_690 : Prop :=
  matrixComplexDef_173 → matrixComplexDef_154 → matrixComplexDef_185

def matrixComplexDef_167 : Prop :=
  ∀ g : ℕ, ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrixComplexDef_3 γ τ = τ → γ = 1 ∨ γ = -1

def matrixComplexDef_70 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), matrixComplexDef_3 1 τ = τ

def matrixComplexDerivDef_33 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M), AuxNs1421 τ →
    Differentiable ℂ fun z => aux_sym_3667 M τ z c

def matrixComplexDerivDef : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : (Fin g → ℂ) → ℂ), 0 < K → AuxNs1421 τ →
    Differentiable ℂ κ → (∀ z, κ z ≠ 0) →
    (∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • aux_sym_8733 τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z) →
    ∃ (Q : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ z = Complex.exp (z ⬝ᵥ Q *ᵥ z + a ⬝ᵥ z + c)

def matrixComplexExpDef : Prop :=
  ∀ (g N : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 2 ≤ N → AuxNs1421 τ →
    AuxNs1421 τ' → (∀ z, matrixComplexDef_174 N τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        matrixComplexDef_77 N τ' (R *ᵥ z + b) = Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • matrixComplexDef_77 N τ z

def auxDef_12457 : Prop :=
  matrixComplexDerivDef_33 → auxDef_5155 → matrixComplexDef_117 → matrixComplexExpDef_31 →
    matrixComplexDerivDef → matrixComplexExpDef

def auxDef_6909 : Prop :=
  matrixComplexExpDef_31 → auxDef_5155 → matrixComplexExpDef → matrixComplexDef_80

end aux_sym_5167.aux_sym_6953
