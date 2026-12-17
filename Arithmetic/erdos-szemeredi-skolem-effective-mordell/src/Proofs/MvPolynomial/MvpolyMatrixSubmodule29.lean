module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

abbrev auxDef_9213 (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) : Type :=
  Σ x : aux_sym_10374 g M ⊕ aux_sym_10374 g M, Fin (m x)

def auxDef_8973 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (s : auxDef_9213 m) : aux_sym_10374 g M :=
  Sum.elim id id s.1

def auxDef_12507 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) (s : auxDef_9213 m) : Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((auxDef_8973 s).1 j : ℕ) : ℚ) / M

def matrixSumDef_12 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => auxDef_12507 n s j * auxDef_12507 n s k

def sumDef_227 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if s.1.isRight then auxDef_12507 n s else 0

def complexExpSumDef_4 {m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ}
    (n : auxDef_9213 m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, auxDef_12507 n s j * (((auxDef_8973 s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def matrixComplexSumDef_21 (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : auxDef_9213 m → Fin g → ℤ // matrixSumDef_12 n = A ∧ sumDef_227 n = v},
    complexExpSumDef_4 n.1

def mvpolyMatrixComplexDef_45 (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * matrixComplexSumDef_21 m A v

def matrixComplexExpDef_10 (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ j, ∑ k, (A j k : ℂ) * τ j k +
    2 * Real.pi * Complex.I * ∑ j, (v j : ℂ) * z j)

def matrixComplexDef_134 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ :=
  Sum.elim (matrixComplexDef_138 M τ) fun c => aux_sym_3667 M τ z c

def sumDef_212 (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inl c)

def sumDef_172 (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inr c)

def complexDef_331 (d e : ℕ) (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ :=
  ∑ m ∈ P.support.filter (fun m => sumDef_212 m = d ∧ sumDef_172 m = e),
    monomial m (P.coeff m)

def mvpolyMatrixComplexDef_48 (g M : ℕ) : Prop :=
  ∀ P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ,
    P ∈ mvpolyIdealComplexDef_17 g M ↔ ∀ (d e : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      AuxNs1421 τ → eval (matrixComplexDef_134 M τ z) (complexDef_331 d e P) = 0

def matrixDef_340 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ),
    Set.Finite {n : auxDef_9213 m → Fin g → ℤ | matrixSumDef_12 n = A}

def matrixComplexNormDef_6 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), AuxNs1421 τ →
    Summable (fun n : auxDef_9213 m → Fin g → ℤ =>
        ‖complexExpSumDef_4 n * matrixComplexExpDef_10 (matrixSumDef_12 n) (sumDef_227 n) τ z‖) ∧
      HasSum (fun n : auxDef_9213 m → Fin g → ℤ =>
          complexExpSumDef_4 n * matrixComplexExpDef_10 (matrixSumDef_12 n) (sumDef_227 n) τ z)
        (eval (matrixComplexDef_134 M τ z) (monomial m 1))

def mvpolyMatrixComplexDef_43 (g M : ℕ) : Prop :=
  0 < M → ∀ (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), AuxNs1421 τ →
    Summable (fun aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖mvpolyMatrixComplexDef_45 P aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z‖) ∧
      HasSum (fun aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          mvpolyMatrixComplexDef_45 P aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z)
        (eval (matrixComplexDef_134 M τ z) P)

def auxDef_6104 : Prop :=
  ∀ g M : ℕ, matrixDef_340 g M → matrixComplexNormDef_6 g M → mvpolyMatrixComplexDef_43 g M

def complexNormExpDef_20 : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : (ι → ℤ) → ℂ), Summable (fun n => ‖c n‖) →
    (∀ t : ι → ℝ, HasSum (fun n => c n *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0) → c = 0

def matrixComplexNormDef_13 (g : ℕ) : Prop :=
  ∀ (D : ℕ) (c : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ), 0 < D →
    (∀ aux_sym_3574, c aux_sym_3574 ≠ 0 → aux_sym_3574.1.IsSymm ∧ (∀ j k, ((D : ℚ) * aux_sym_3574.1 j k).den = 1) ∧
      ∀ j, ((D : ℚ) * aux_sym_3574.2 j).den = 1) →
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), AuxNs1421 τ →
      Summable (fun aux_sym_3574 => ‖c aux_sym_3574 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z‖) ∧
        HasSum (fun aux_sym_3574 => c aux_sym_3574 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z) 0) →
    c = 0

def auxDef_8022 : Prop :=
  complexNormExpDef_20 → ∀ g : ℕ, matrixComplexNormDef_13 g

def submoduleSubfieldComplexDef : Prop :=
  ∀ (K : Subfield ℂ) (S ι : Type) [Fintype S] (a : ι → S → ℂ), (∀ j s, a j s ∈ K) →
    ∀ p : S → ℂ, (∀ j, ∑ s, p s * a j s = 0) →
      p ∈ Submodule.span ℂ {q : S → ℂ | (∀ s, q s ∈ K) ∧ ∀ j, ∑ s, q s * a j s = 0}

def matrixDef_299 (g M : ℕ) : Prop :=
  matrixDef_340 g M → 0 < M →
    ∀ (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ), matrixComplexSumDef_21 m A v ∈ subfieldComplexDef M ∧
      (matrixComplexSumDef_21 m A v ≠ 0 → A.IsSymm ∧ (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧
        ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def matrixRingHomCoprimeDef_2 (g M : ℕ) (hM : 0 < M) : Prop :=
  matrixDef_340 g M →
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ),
      φ (matrixComplexSumDef_21 m A v) =
        (∏ x ∈ m.support, Sum.elim (complexExpSumDef_5 M k) (complexExpSumDef_5 M k) x ^ m x) *
          matrixComplexSumDef_21 (m.mapDomain (Sum.map σ σ)) A v

def mvpolyMatrixRingHomDef_17 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ)
      (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
      mvpolyMatrixComplexDef_45 (mvpolyAlgHomComplexDef_3 σ (complexExpSumDef_5 M k) (P.map (φ : ℂ →+* ℂ))) A v =
        φ (mvpolyMatrixComplexDef_45 P A v)

def auxDef_8207 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), matrixDef_340 g M → matrixRingHomCoprimeDef_2 g M hM →
    mvpolyMatrixRingHomDef_17 g M hM

def mvpolyRingHomComplexDef_5 (g M : ℕ) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) (d e : ℕ),
    complexDef_331 d e (mvpolyAlgHomComplexDef_3 σ ε (P.map (φ : ℂ →+* ℂ))) =
      mvpolyAlgHomComplexDef_3 σ ε ((complexDef_331 d e P).map (φ : ℂ →+* ℂ))

def auxDef_5402 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), mvpolyMatrixComplexDef_48 g M → matrixDef_340 g M →
    mvpolyMatrixComplexDef_43 g M → matrixComplexNormDef_13 g → matrixDef_299 g M →
    mvpolyMatrixRingHomDef_17 g M hM → mvpolyRingHomComplexDef_5 g M → mvpolyRingHomCoprimeDef g M hM

def auxDef_13144 : Prop :=
  ∀ g M : ℕ, mvpolyMatrixComplexDef_48 g M → matrixDef_340 g M →
    mvpolyMatrixComplexDef_43 g M → matrixComplexNormDef_13 g → matrixDef_299 g M →
    submoduleSubfieldComplexDef → mvpolySubmoduleComplexDef_8 g M

end aux_sym_5167.aux_sym_6953
