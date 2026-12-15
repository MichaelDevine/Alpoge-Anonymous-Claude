module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

abbrev MatrixLinearStruct240 (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) : Type :=
  Σ x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M, Fin (m x)

def matrixLinearDef_1016 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (s : MatrixLinearStruct240 m) : CoreArithmeticNs3768 g M :=
  Sum.elim id id s.1

def matrixLinearDef_1440 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) (s : MatrixLinearStruct240 m) : Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((matrixLinearDef_1016 s).1 j : ℕ) : ℚ) / M

def matrixDef_624 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => matrixLinearDef_1440 n s j * matrixLinearDef_1440 n s k

def matrixLinearDef_1524 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if s.1.isRight then matrixLinearDef_1440 n s else 0

def matrixLinearDef_664 {m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ}
    (n : MatrixLinearStruct240 m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, matrixLinearDef_1440 n s j * (((matrixLinearDef_1016 s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def matrixDef_918 (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : MatrixLinearStruct240 m → Fin g → ℤ // matrixDef_624 n = A ∧ matrixLinearDef_1524 n = v},
    matrixLinearDef_664 n.1

def mvpolyPolyDef_1262 (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * matrixDef_918 m A v

def matrixDef_388 (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ j, ∑ k, (A j k : ℂ) * τ j k +
    2 * Real.pi * Complex.I * ∑ j, (v j : ℂ) * z j)

def matrixDef_648 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  Sum.elim (matrixDef_668 M τ) fun c => matrixDef_362 M τ z c

def sumDef_572 (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inl c)

def mvpolyPolySumDef_80 (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inr c)

def mvpolyPolyMvpolyDef_232 (d e : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ :=
  ∑ m ∈ P.support.filter (fun m => sumDef_572 m = d ∧ mvpolyPolySumDef_80 m = e),
    monomial m (P.coeff m)

def IsMvpolyPolyMatrixIffPred14 (g M : ℕ) : Prop :=
  ∀ P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ,
    P ∈ mvpolyPolyIdealDef_52 g M ↔ ∀ (d e : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      Siegel τ → eval (matrixDef_648 M τ z) (mvpolyPolyMvpolyDef_232 d e P) = 0

def IsMatrixAbsLtPred2 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ),
    Set.Finite {n : MatrixLinearStruct240 m → Fin g → ℤ | matrixDef_624 n = A}

def IsMatrixHasSumNormLtPred (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), Siegel τ →
    Summable (fun n : MatrixLinearStruct240 m → Fin g → ℤ =>
        ‖matrixLinearDef_664 n * matrixDef_388 (matrixDef_624 n) (matrixLinearDef_1524 n) τ z‖) ∧
      HasSum (fun n : MatrixLinearStruct240 m → Fin g → ℤ =>
          matrixLinearDef_664 n * matrixDef_388 (matrixDef_624 n) (matrixLinearDef_1524 n) τ z)
        (eval (matrixDef_648 M τ z) (monomial m 1))

def IsMvpolyPolyMatrixLtPred18 (g M : ℕ) : Prop :=
  0 < M → ∀ (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
    Summable (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖mvpolyPolyDef_1262 P MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z‖) ∧
      HasSum (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          mvpolyPolyDef_1262 P MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z)
        (eval (matrixDef_648 M τ z) P)

def IsMatrixLinearEqPred840 : Prop :=
  ∀ g M : ℕ, IsMatrixAbsLtPred2 g M → IsMatrixHasSumNormLtPred g M → IsMvpolyPolyMatrixLtPred18 g M

def HasSumNormSumStruct : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : (ι → ℤ) → ℂ), Summable (fun n => ‖c n‖) →
    (∀ t : ι → ℝ, HasSum (fun n => c n *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0) → c = 0

def IsMatrixHasSumNormNeZeroPred (g : ℕ) : Prop :=
  ∀ (D : ℕ) (c : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ), 0 < D →
    (∀ MatrixLinearOneNs2, c MatrixLinearOneNs2 ≠ 0 → MatrixLinearOneNs2.1.IsSymm ∧ (∀ j k, ((D : ℚ) * MatrixLinearOneNs2.1 j k).den = 1) ∧
      ∀ j, ((D : ℚ) * MatrixLinearOneNs2.2 j).den = 1) →
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
      Summable (fun MatrixLinearOneNs2 => ‖c MatrixLinearOneNs2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z‖) ∧
        HasSum (fun MatrixLinearOneNs2 => c MatrixLinearOneNs2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z) 0) →
    c = 0

def IsMatrixLinearEqPred1106 : Prop :=
  HasSumNormSumStruct → ∀ g : ℕ, IsMatrixHasSumNormNeZeroPred g

def IsSubmoduleAbsSumEqZeroPred : Prop :=
  ∀ (K : Subfield ℂ) (S ι : Type) [Fintype S] (a : ι → S → ℂ), (∀ j s, a j s ∈ K) →
    ∀ p : S → ℂ, (∀ j, ∑ s, p s * a j s = 0) →
      p ∈ Submodule.span ℂ {q : S → ℂ | (∀ s, q s ∈ K) ∧ ∀ j, ∑ s, q s * a j s = 0}

def IsMatrixNeZeroPred12 (g M : ℕ) : Prop :=
  IsMatrixAbsLtPred2 g M → 0 < M →
    ∀ (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ), matrixDef_918 m A v ∈ mvpolyPolyDef_190 M ∧
      (matrixDef_918 m A v ≠ 0 → A.IsSymm ∧ (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧
        ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def IsMatrixCoprimeSuppMemPred (g M : ℕ) (hM : 0 < M) : Prop :=
  IsMatrixAbsLtPred2 g M →
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ),
      φ (matrixDef_918 m A v) =
        (∏ x ∈ m.support, Sum.elim (IsSumLtPred22 M k) (IsSumLtPred22 M k) x ^ m x) *
          matrixDef_918 (m.mapDomain (Sum.map σ σ)) A v

def IsMvpolyPolyMatrixEqPred10 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ)
      (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
      mvpolyPolyDef_1262 (mvpolyPolyDef_406 σ (IsSumLtPred22 M k) (P.map (φ : ℂ →+* ℂ))) A v =
        φ (mvpolyPolyDef_1262 P A v)

def IsMatrixLinearLtPred44 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), IsMatrixAbsLtPred2 g M → IsMatrixCoprimeSuppMemPred g M hM →
    IsMvpolyPolyMatrixEqPred10 g M hM

def IsMvpolyPolyEqPred98 (g M : ℕ) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) (d e : ℕ),
    mvpolyPolyMvpolyDef_232 d e (mvpolyPolyDef_406 σ ε (P.map (φ : ℂ →+* ℂ))) =
      mvpolyPolyDef_406 σ ε ((mvpolyPolyMvpolyDef_232 d e P).map (φ : ℂ →+* ℂ))

def IsMatrixLinearLtPred34 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixIffPred14 g M → IsMatrixAbsLtPred2 g M →
    IsMvpolyPolyMatrixLtPred18 g M → IsMatrixHasSumNormNeZeroPred g → IsMatrixNeZeroPred12 g M →
    IsMvpolyPolyMatrixEqPred10 g M hM → IsMvpolyPolyEqPred98 g M → IsMvpolyPolyCoprimeIffPred g M hM

def IsMatrixLinearEqPred1858 : Prop :=
  ∀ g M : ℕ, IsMvpolyPolyMatrixIffPred14 g M → IsMatrixAbsLtPred2 g M →
    IsMvpolyPolyMatrixLtPred18 g M → IsMatrixHasSumNormNeZeroPred g → IsMatrixNeZeroPred12 g M →
    IsSubmoduleAbsSumEqZeroPred → IsMvpolyPolySubmoduleLtPred g M

end Arithmetic2.AbelianHeights
