module
public import Proofs.General.AuxLemmas106
public import Proofs.Matrix.MatrixComplex6
public import Proofs.Matrix.MatrixComplexDeriv15

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial Complex

def mvpolyMatrixComplexDef_24 : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ y : aux_sym_10374 g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (aux_sym_10374 g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (matrixComplexDef_77 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • matrixComplexDef_77 2 τ z

def matrixComplexDef_207 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs1421 τ' →
      (∀ p q, matrixComplexDef_174 2 τ τ' (aux_sym_728 τ M p q) (aux_sym_728 τ' M p q)) →
        ∀ z, ∃ z', matrixComplexDef_174 2 τ τ' z z'

def auxDef_3477 : Prop :=
  mvpolyMatrixComplexDef_50 → matrixComplexDef_55 → mvpolyMatrixComplexDef_24 → matrixComplexDef_207

def matrixComplexDef_5 : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → AuxNs1421 τ' →
    (∀ z, ∃ z', matrixComplexDef_174 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, matrixComplexDef_174 2 τ τ' z (R *ᵥ z + b)

def matrixComplexExpDef_14 : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), AuxNs1421 τ → AuxNs1421 τ' →
    (∀ z, matrixComplexDef_174 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        matrixComplexDef_77 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • matrixComplexDef_77 2 τ z

def auxDef_13179 : Prop :=
  matrixComplexDerivDef_33 → matrixComplexDef_55 → matrixComplexDef_188 →
    matrixComplexExpDef_31 → matrixComplexDerivDef → matrixComplexExpDef_14

def matrixComplexDef_101 : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → AuxNs1421 τ → AuxNs1421 τ' →
    (∀ z, matrixComplexDef_174 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ aux_sym_728 τ M p q + b = aux_sym_728 τ' M p q + ((2 : ℕ) : ℂ) • aux_sym_8733 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      AuxNs5772 (M * 2) γ ∧ τ' = matrixComplexDef_3 γ τ

def auxDef_13898 : Prop :=
  matrixComplexExpDef_31 → matrixComplexDef_55 → matrixComplexExpDef_14 →
    matrixComplexDef_101

def matrixComplexDef_63 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M), 0 < M → 2 ∣ M →
    AuxNs1421 τ → ∃ c', auxDef_3789 M 2 c c' ∧ matrixComplexDef_138 M τ c' ≠ 0

def auxDef_6371 : Prop :=
  matrixComplexDef_55 → matrixComplexDef_63

def matrixComplexDef_31 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs1421 τ' → matrixComplexDef_166 M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        AuxNs5772 (M * 2) γ ∧ τ' = matrixComplexDef_3 γ τ

def auxDef_6887 : Prop :=
  matrixComplexDef_192 → matrixComplexDef_207 → matrixComplexDef_5 →
    matrixComplexDef_188 → matrixComplexDef_101 → matrixComplexDef_31

def auxDef_10159 : Prop :=
  matrixComplexDef_31 → matrixComplexDef_74 → matrixComplexDef_63 →
    matrixComplexDef_125

def auxDef_10751 : Prop :=
  matrixComplexDef_31 → matrixComplexDef_74 → matrixComplexDef_63 →
    matrixComplexDef_55 → matrixComplexDef_144 → matrixDetComplexDef_38 →
      matrixComplexOptionDef_14

def auxDef_335 : Prop :=
  matrixComplexDef_31 → matrixComplexDef_144 → matrixComplexContinuousDef_5 →
    matrixComplexDef_63 → matrixComplexEventuallyDef_4

def auxDef_3429 : Prop :=
  matrixComplexDef_144 → matrixComplexDef_55 → matrixDetComplexDef_17

def auxDef_13495 : Prop :=
  complexFinsetEvalDef → matrixComplexFinsetDef → coprimeFinsetDef → matrixComplexDef_55 →
    matrixComplexDef_125 → normDef_21 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      matrixRingHomCoprimeDef_3 g M hM → matrixRingHomCoprimeDef g M hM

def auxDef_10397 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → mvpolyPolyMatrixDef_8 g M

end aux_sym_5167.aux_sym_6953
