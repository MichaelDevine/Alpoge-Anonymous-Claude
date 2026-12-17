module
public import Proofs.MvPolynomial.MvpolyMatrixDet59
public import Proofs.MvPolynomial.MvpolyMatrixComplex33
public import Proofs.General.AuxLemmas311
public import Proofs.Matrix.MatrixDetComplex14
public import Proofs.Matrix.MatrixDetSubmonoid
public import Proofs.Matrix.MatrixDetComplex44
public import Proofs.Matrix.MatrixComplex6
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex AuxNs6654

def auxDef_1384 (g : ℕ) : ℕ :=
  AuxNs2202.aux_sym_1745 g (auxDef_3654 g)

def auxDef_3968 : Prop :=
  ∀ g M : ℕ, auxDef_1384 g ≤ M → matrixComplexOptionDef_6 g (auxDef_3654 g) M

def auxDef_6725 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → matrixComplexContinuousDef g N (2 * N)

def auxDef_5450 : Prop :=
  ∀ g : ℕ, matrixDetComplexDef_21 g 12

def auxDef_8233 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, AuxNs2202.aux_sym_1745 g c ≤ M →
    matrixComplexOptionDef_6 g c M

def matrixComplexExpDef_18 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∀ M : ℕ, 0 < M → 2 * N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 (M * N) γ → ∃ ε : aux_sym_10374 g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', auxDef_3789 M N c c' → ε c = ε c') ∧
        ∀ τ, AuxNs1421 τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
          aux_sym_3667 M (matrixComplexDef_3 γ τ) ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z) c =
            s * Complex.exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
              (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * aux_sym_3667 M τ z c

def auxDef_2811 : Prop :=
  matrixComplexExpDef_18 → auxDef_6725

def matrixDetComplexDef_12 : Prop :=
  ∀ g M : ℕ, 0 < M → 6 ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c = h z * aux_sym_3667 M τ z c) →
            IsUnit (matrixComplexDef_27 γ τ).det ∧ A = (matrixComplexDef_27 γ τ)⁻¹ᵀ

def auxDef_2395 : Prop :=
  matrixComplexDef_144 → matrixComplexDef_55 → matrixDetComplexDef_12

def matrixDetComplexDef_75 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    AuxNs5772 4 γ → ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ s : ℂ,
      matrixComplexExpDef_5 γ τ s ∧ s ^ 2 = (matrixComplexDef_27 γ τ).det

def auxDef_3861 : Prop :=
  matrixDetComplexDef_54 → matrixComplexDef_195 → matrixSubmonoidDef →
    matrixDetComplexDef_29 → matrixDetComplexDef_9 →
      matrixDetComplexDef_45 → matrixDetComplexDef_75

def matrixDetComplexDef_16 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    AuxNs5772 4 γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin g → ℂ,
      matrixComplexExpDef_12 (matrixComplexDef_3 γ τ) 0 0 ((matrixComplexDef_27 γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
        (matrixComplexDef_27 γ τ).det *
          Complex.exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
            (matrixComplexDef_27 γ τ)⁻¹ᵀ) *ᵥ z)) *
          matrixComplexExpDef_12 τ 0 0 z ^ 2

def auxDef_5914 : Prop :=
  matrixDetComplexDef_54 → matrixDetComplexDef_75 → matrixDetComplexDef_16

def matrixDetComplexDef_18 : Prop :=
  matrixDetComplexDef_12 → matrixDetComplexDef_16 →
    ∀ g M : ℕ, 0 < M → 12 ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        AuxNs5772 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
          ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
            (∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c =
              h z * aux_sym_3667 M τ z c) →
              h 0 ^ 2 = (matrixComplexDef_27 γ τ).det

end aux_sym_5167.aux_sym_6953
