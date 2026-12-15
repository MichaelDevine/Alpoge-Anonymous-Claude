module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

abbrev MatrixStruct6 (g M : ℕ) : Type :=
  (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ⊕ (CoreArithmeticNs3768 g M × Fin g)

def matrixDef_652 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) (j : Fin g) : ℂ :=
  fderiv ℂ (fun w => matrixDef_362 M τ w c) z (Pi.single j 1) / (2 * Real.pi * Complex.I)

def matrixDef_202 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    MatrixStruct6 g M → ℂ :=
  Sum.elim (matrixDef_232 M τ z) fun p => matrixDef_652 M τ z p.1 p.2

def matrixDef_706 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ) (z : Fin g → ℂ) :
    MatrixStruct6 g M → ℂ :=
  Sum.elim (matrixDef_64 M τ σ ε z) fun p => ε p.1 * matrixDef_652 M τ z (σ p.1) p.2

def IsMvpolyPolyMatrixEqZeroPred2 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ Q : MvPolynomial (MatrixStruct6 g M) ℂ,
      (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z, eval (matrixDef_202 M τ z) Q = 0) →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ' → ∀ z : Fin g → ℂ,
        eval (matrixDef_706 M τ' σ (IsSumLtPred22 M k) z) (Q.map (φ : ℂ →+* ℂ)) = 0

def IsPolynomialRingsLtPred12 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixEqZeroPred2 g M hM → IsMvpolyPolyMatrixMemPred2 g M hM

def polynomialRingsDef_840 : MatrixStruct6 g M → CoreArithmeticNs3768 g M :=
  Sum.elim (Sum.elim id id) Prod.fst

def polynomialRingsDef_1232 : MatrixStruct6 g M → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) fun _ => true

abbrev PolynomialRingsStruct42 (m : MatrixStruct6 g M →₀ ℕ) : Type :=
  Σ x : MatrixStruct6 g M, Fin (m x)

def polynomialRingsDef_588 {m : MatrixStruct6 g M →₀ ℕ} (n : PolynomialRingsStruct42 m → Fin g → ℤ) (s : PolynomialRingsStruct42 m) :
    Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((polynomialRingsDef_840 s.1).1 j : ℕ) : ℚ) / M

def matrixDef_694 {m : MatrixStruct6 g M →₀ ℕ} (n : PolynomialRingsStruct42 m → Fin g → ℤ) :
    Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => polynomialRingsDef_588 n s j * polynomialRingsDef_588 n s k

def sumDef_350 {m : MatrixStruct6 g M →₀ ℕ} (n : PolynomialRingsStruct42 m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if polynomialRingsDef_1232 s.1 then polynomialRingsDef_588 n s else 0

def prodDef_162 {m : MatrixStruct6 g M →₀ ℕ} (n : PolynomialRingsStruct42 m → Fin g → ℤ) : ℚ :=
  ∏ s, Sum.elim (fun _ => (1 : ℚ)) (fun p : CoreArithmeticNs3768 g M × Fin g => polynomialRingsDef_588 n s p.2) s.1

def matrixSumDef_34 {m : MatrixStruct6 g M →₀ ℕ} (n : PolynomialRingsStruct42 m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, polynomialRingsDef_588 n s j * (((polynomialRingsDef_840 s.1).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def matrixDef_720 (m : MatrixStruct6 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : PolynomialRingsStruct42 m → Fin g → ℤ // matrixDef_694 n = A ∧ sumDef_350 n = v},
    (prodDef_162 n.1 : ℂ) * matrixSumDef_34 n.1

def mvpolyPolyDef_1172 (Q : MvPolynomial (MatrixStruct6 g M) ℂ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * matrixDef_720 m A v

def IsMvpolyPolyMatrixLtPred6 (g M : ℕ) : Prop :=
  0 < M → ∀ (Q : MvPolynomial (MatrixStruct6 g M) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), Siegel τ →
    Summable (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖mvpolyPolyDef_1172 Q MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z‖) ∧
      HasSum (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          mvpolyPolyDef_1172 Q MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z)
        (eval (matrixDef_202 M τ z) Q)

def IsMatrixNeZeroPred14 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : MatrixStruct6 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
    matrixDef_720 m A v ∈ mvpolyPolyDef_190 M ∧
      (matrixDef_720 m A v ≠ 0 → A.IsSymm ∧
        (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧ ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def IsMvpolyPolyMatrixEqPred8 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ (Q : MvPolynomial (MatrixStruct6 g M) ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ), Siegel τ' →
      HasSum (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          φ (mvpolyPolyDef_1172 Q MatrixLinearOneNs2.1 MatrixLinearOneNs2.2) * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ' z)
        (eval (matrixDef_706 M τ' σ (IsSumLtPred22 M k) z) (Q.map (φ : ℂ →+* ℂ)))

def IsPolynomialRingsLtPred106 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixLtPred6 g M → IsMatrixNeZeroPred14 g M →
    IsMatrixHasSumNormNeZeroPred g → IsMvpolyPolyMatrixEqPred8 g M hM → IsMvpolyPolyMatrixEqZeroPred2 g M hM

end Arithmetic2.AbelianHeights
