module
public import Proofs.NumberField.NumberFieldMvpolyMatrix32
public import Proofs.MvPolynomial.MvpolyMatrixDet47
public import Proofs.MvPolynomial.MvpolyMatrixDet64
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

def subfieldComplexDef (M : ℕ) : Subfield ℂ :=
  Subfield.closure {complexExpDef_8 M 1}

def mvpolyAlgHomComplexDef_3 (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ) :
    MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ →ₐ[ℂ]
      MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def matrixRingHomComplexDef (φ : ℂ ≃+* ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ :=
  Sum.elim (fun c => φ (matrixComplexDef_138 M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (aux_sym_3667 M τ z (σ.symm c)) / ε (σ.symm c))

def mvpolySubmoduleComplexDef_8 (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ mvpolyIdealComplexDef_17 g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ |
      Q ∈ mvpolyIdealComplexDef_17 g M ∧ ∀ m, Q.coeff m ∈ subfieldComplexDef M}

def mvpolyRingHomCoprimeDef (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ,
      (∀ m, P.coeff m ∈ subfieldComplexDef M) →
      (P ∈ mvpolyIdealComplexDef_17 g M ↔
        mvpolyAlgHomComplexDef_3 σ (complexExpSumDef_5 M k) (P.map (φ : ℂ →+* ℂ)) ∈ mvpolyIdealComplexDef_17 g M)

def ringHomComplexDef_72 : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ subfieldComplexDef M → ψ x ∈ subfieldComplexDef M) ∧
      ∀ (k : ℕ) (c : aux_sym_10374 g M), complexExpSumDef_5 M k c ∈ subfieldComplexDef M

def matrixRingHomCoprimeDef_3 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ mvpolyIdealComplexDef_17 g M, eval (matrixRingHomComplexDef φ σ (complexExpSumDef_5 M k) τ z) P = 0

def auxDef_13873 : Prop :=
  ringHomComplexDef_72 → ∀ (g M : ℕ) (hM : 0 < M), mvpolySubmoduleComplexDef_8 g M →
    mvpolyRingHomCoprimeDef g M hM → matrixRingHomCoprimeDef_3 g M hM

def coprimeFinsetDef : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T → finsetDef_323 M (T.map σ.toEmbedding)

def matrixComplexDef_125 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ₁ → AuxNs1421 τ₂ → matrixComplexDef_166 M τ₁ τ₂ →
      ∀ z, ∃ z', matrixComplexDef_174 M τ₁ τ₂ z z'

def matrixRingHomCoprimeDef (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), AuxNs1421 τ' ∧
        (fun c => complexExpSumDef_5 M k c * matrixComplexDef_138 M τ' (σ c)) = κ • (φ ∘ matrixComplexDef_138 M τ) ∧
        ∀ z : Fin g → ℂ, ∃ (r : ℂ) (z' : Fin g → ℂ),
          (fun c => φ (aux_sym_3667 M τ z c)) =
            r • fun c => complexExpSumDef_5 M k c * aux_sym_3667 M τ' z' (σ c)

def auxDef_7404 : Prop :=
  complexFinsetEvalDef → matrixComplexFinsetDef → coprimeFinsetDef → auxDef_5155 →
    matrixComplexDef_125 → normDef_21 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      matrixRingHomCoprimeDef_3 g M hM → matrixRingHomCoprimeDef g M hM

def mvpolyMatrixComplexDef_42 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ), 1 ≤ g → 0 < M → AuxNs1421 τ →
    ∀ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      (∀ z, eval (fun c => ε c * aux_sym_3667 M τ z (σ c)) P = 0) →
      ∀ (t : ℂ) (z : Fin g → ℂ), eval (t • fun c => ε c * aux_sym_3667 M τ z (σ c)) P = 0

def mvpolyIdealRingHomDef_21 : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ),
    (∃ v : Fin n → MvPolynomial ι ℂ ⧸ I, AlgebraicIndependent ℂ v) →
      ∃ v : Fin n → MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I,
        AlgebraicIndependent ℂ v

def auxDef_1606 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), mvpolyMatrixRingHomDef 0 M hM

def auxDef_1760 : Prop :=
  mvpolyMatrixComplexDef_42 → matrixRingHomComplexDef_2 → mvpolyMatrixRingHomDef_27 → mvpolyIdealComplexDef_52 →
    mvpolyIdealRingHomDef_21 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      matrixRingHomCoprimeDef g M hM → mvpolyMatrixRingHomDef g M hM

def auxDef_13945 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → mvpolyMatrixRingHomDef g M hM

end aux_sym_5167.aux_sym_6953
