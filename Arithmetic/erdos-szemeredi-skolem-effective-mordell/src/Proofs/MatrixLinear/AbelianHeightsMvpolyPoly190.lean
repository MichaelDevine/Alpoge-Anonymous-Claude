module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt
public import Proofs.PolynomialRings.AbelianHeightsMatrix878
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def mvpolyPolyDef_190 (M : ℕ) : Subfield ℂ :=
  Subfield.closure {IsPolynomialRingsLtPred52 M 1}

def mvpolyPolyDef_406 (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ →ₐ[ℂ]
      MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def matrixDef_54 (φ : ℂ ≃+* ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  Sum.elim (fun c => φ (matrixDef_668 M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (matrixDef_362 M τ z (σ.symm c)) / ε (σ.symm c))

def IsMvpolyPolySubmoduleLtPred (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ mvpolyPolyIdealDef_52 g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ |
      Q ∈ mvpolyPolyIdealDef_52 g M ∧ ∀ m, Q.coeff m ∈ mvpolyPolyDef_190 M}

def IsMvpolyPolyCoprimeIffPred (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ,
      (∀ m, P.coeff m ∈ mvpolyPolyDef_190 M) →
      (P ∈ mvpolyPolyIdealDef_52 g M ↔
        mvpolyPolyDef_406 σ (IsSumLtPred22 M k) (P.map (φ : ℂ →+* ℂ)) ∈ mvpolyPolyIdealDef_52 g M)

def IsMatrixLinearLtPred74 : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ mvpolyPolyDef_190 M → ψ x ∈ mvpolyPolyDef_190 M) ∧
      ∀ (k : ℕ) (c : CoreArithmeticNs3768 g M), IsSumLtPred22 M k c ∈ mvpolyPolyDef_190 M

def IsMatrixCoprimeEqZeroPred (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ mvpolyPolyIdealDef_52 g M, eval (matrixDef_54 φ σ (IsSumLtPred22 M k) τ z) P = 0

def IsMatrixLinearLtPred72 : Prop :=
  IsMatrixLinearLtPred74 → ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolySubmoduleLtPred g M →
    IsMvpolyPolyCoprimeIffPred g M hM → IsMatrixCoprimeEqZeroPred g M hM

def IsCoprimeLtPred2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T → IsMvpolyPolyAbsLtPred M (T.map σ.toEmbedding)

def IsMatrixExistsPred150 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, Siegel τ₁ → Siegel τ₂ → IsMatrixMatrixExistsPred16 M τ₁ τ₂ →
      ∀ z, ∃ z', IsMatrixExistsPred224 M τ₁ τ₂ z z'

def IsMatrixCoprimeExistsPred (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ' ∧
        (fun c => IsSumLtPred22 M k c * matrixDef_668 M τ' (σ c)) = κ • (φ ∘ matrixDef_668 M τ) ∧
        ∀ z : Fin g → ℂ, ∃ (r : ℂ) (z' : Fin g → ℂ),
          (fun c => φ (matrixDef_362 M τ z c)) =
            r • fun c => IsSumLtPred22 M k c * matrixDef_362 M τ' z' (σ c)

def IsMatrixLinearExistsPred310 : Prop :=
  IsPolynomialRingsExistsPred38 → IsMatrixExistsPred114 → IsCoprimeLtPred2 → IsMatrixNeZeroPred6 →
    IsMatrixExistsPred150 → IsNormLtPred2 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      IsMatrixCoprimeEqZeroPred g M hM → IsMatrixCoprimeExistsPred g M hM

def IsMvpolyPolyMatrixEqZeroPred12 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ), 1 ≤ g → 0 < M → Siegel τ →
    ∀ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      (∀ z, eval (fun c => ε c * matrixDef_362 M τ z (σ c)) P = 0) →
      ∀ (t : ℂ) (z : Fin g → ℂ), eval (t • fun c => ε c * matrixDef_362 M τ z (σ c)) P = 0

def MvpolyPolyIdealStruct70 : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ),
    (∃ v : Fin n → MvPolynomial ι ℂ ⧸ I, AlgebraicIndependent ℂ v) →
      ∃ v : Fin n → MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I,
        AlgebraicIndependent ℂ v

def IsMatrixLinearLtPred8 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixExistsPred6 0 M hM

def IsMatrixLinearLePred14 : Prop :=
  IsMvpolyPolyMatrixEqZeroPred12 → IsMatrixPrimeEqPred → IsMvpolyPolyMatrixExistsPred126 → MvpolyPolyIdealStruct134 →
    MvpolyPolyIdealStruct70 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      IsMatrixCoprimeExistsPred g M hM → IsMvpolyPolyMatrixExistsPred6 g M hM

def IsMatrixLinearExistsPred638 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM

end Arithmetic2.AbelianHeights
