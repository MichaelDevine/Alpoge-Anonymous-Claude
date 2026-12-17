module
public import Proofs.Measure.MeasureIntermediateFieldNumberField
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

abbrev auxDef_912 (g M : ℕ) : Type :=
  (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ⊕ (aux_sym_10374 g M × Fin g)

def matrixComplexDerivDef_23 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : aux_sym_10374 g M) (j : Fin g) : ℂ :=
  fderiv ℂ (fun w => aux_sym_3667 M τ w c) z (Pi.single j 1) / (2 * Real.pi * Complex.I)

def matrixComplexDef_38 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    auxDef_912 g M → ℂ :=
  Sum.elim (matrixComplexDef_45 M τ z) fun p => matrixComplexDerivDef_23 M τ z p.1 p.2

def matrixComplexDef_153 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ) (z : Fin g → ℂ) :
    auxDef_912 g M → ℂ :=
  Sum.elim (matrixComplexDef_12 M τ σ ε z) fun p => ε p.1 * matrixComplexDerivDef_23 M τ z (σ p.1) p.2

def mvpolyMatrixRingHomDef_18 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ Q : MvPolynomial (auxDef_912 g M) ℂ,
      (∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z, eval (matrixComplexDef_38 M τ z) Q = 0) →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ' → ∀ z : Fin g → ℂ,
        eval (matrixComplexDef_153 M τ' σ (complexExpSumDef_5 M k) z) (Q.map (φ : ℂ →+* ℂ)) = 0

def auxDef_1035 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), mvpolyMatrixRingHomDef_18 g M hM → mvpolyMatrixRingHomDef_26 g M hM

def auxDef_9345 : auxDef_912 g M → aux_sym_10374 g M :=
  Sum.elim (Sum.elim id id) Prod.fst

def auxDef_14093 : auxDef_912 g M → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) fun _ => true

abbrev auxDef_1101 (m : auxDef_912 g M →₀ ℕ) : Type :=
  Σ x : auxDef_912 g M, Fin (m x)

def auxDef_6545 {m : auxDef_912 g M →₀ ℕ} (n : auxDef_1101 m → Fin g → ℤ) (s : auxDef_1101 m) :
    Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((auxDef_9345 s.1).1 j : ℕ) : ℚ) / M

def matrixSumDef_15 {m : auxDef_912 g M →₀ ℕ} (n : auxDef_1101 m → Fin g → ℤ) :
    Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => auxDef_6545 n s j * auxDef_6545 n s k

def sumDef_133 {m : auxDef_912 g M →₀ ℕ} (n : auxDef_1101 m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if auxDef_14093 s.1 then auxDef_6545 n s else 0

def prodDef_79 {m : auxDef_912 g M →₀ ℕ} (n : auxDef_1101 m → Fin g → ℤ) : ℚ :=
  ∏ s, Sum.elim (fun _ => (1 : ℚ)) (fun p : aux_sym_10374 g M × Fin g => auxDef_6545 n s p.2) s.1

def complexExpSumDef_9 {m : auxDef_912 g M →₀ ℕ} (n : auxDef_1101 m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, auxDef_6545 n s j * (((auxDef_9345 s.1).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def matrixComplexSumDef_15 (m : auxDef_912 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : auxDef_1101 m → Fin g → ℤ // matrixSumDef_15 n = A ∧ sumDef_133 n = v},
    (prodDef_79 n.1 : ℂ) * complexExpSumDef_9 n.1

def mvpolyMatrixComplexDef_41 (Q : MvPolynomial (auxDef_912 g M) ℂ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * matrixComplexSumDef_15 m A v

def mvpolyMatrixComplexDef_18 (g M : ℕ) : Prop :=
  0 < M → ∀ (Q : MvPolynomial (auxDef_912 g M) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), AuxNs1421 τ →
    Summable (fun aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖mvpolyMatrixComplexDef_41 Q aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z‖) ∧
      HasSum (fun aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          mvpolyMatrixComplexDef_41 Q aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z)
        (eval (matrixComplexDef_38 M τ z) Q)

def matrixDef_301 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : auxDef_912 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
    matrixComplexSumDef_15 m A v ∈ subfieldComplexDef M ∧
      (matrixComplexSumDef_15 m A v ≠ 0 → A.IsSymm ∧
        (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧ ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def mvpolyMatrixRingHomDef_12 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ (Q : MvPolynomial (auxDef_912 g M) ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ), AuxNs1421 τ' →
      HasSum (fun aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          φ (mvpolyMatrixComplexDef_41 Q aux_sym_3574.1 aux_sym_3574.2) * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ' z)
        (eval (matrixComplexDef_153 M τ' σ (complexExpSumDef_5 M k) z) (Q.map (φ : ℂ →+* ℂ)))

def auxDef_8278 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), mvpolyMatrixComplexDef_18 g M → matrixDef_301 g M →
    matrixComplexNormDef_13 g → mvpolyMatrixRingHomDef_12 g M hM → mvpolyMatrixRingHomDef_18 g M hM

end aux_sym_5167.aux_sym_6953
