module
public import Proofs.SchemesCurves.AbelianHeightsMatrixExistsPred242

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

def matrixMatrixDef_128 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : CoreArithmeticNs3768 g N → ℂ :=
  fun c => matrixDef_362 N τ z c

def matrixMatrixDef_236 (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def polynomialRingsDef_88 (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • matrixMatrixDef_236 τ p q

def IsMatrixExistsPred224 (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ matrixMatrixDef_128 N τ' z' = κ • matrixMatrixDef_128 N τ z

def IsMatrixLinearDvdPred2 (M N : ℕ) (c c' : CoreArithmeticNs3768 g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def IsMatrixEqPred70 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : CoreArithmeticNs3768 g N), τ.IsSymm →
    matrixDef_362 N τ (z + matrixMatrixDef_236 τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        matrixDef_362 N τ z c

def IsMatrixLtPred48 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → IsMatrixMatrixExistsPred16 M τ τ' →
      IsMatrixExistsPred224 N τ τ' (polynomialRingsDef_88 τ M p q) (polynomialRingsDef_88 τ' M p q)

def IsMatrixNeZeroPred6 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → Siegel τ →
    matrixMatrixDef_128 N τ z ≠ 0

def IsMatrixExistsPred136 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 2 ≤ N → Siegel τ →
    IsMatrixExistsPred224 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • matrixMatrixDef_236 τ p q

def IsLinIndepMatrixDerivLePred : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → Siegel τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (matrixMatrixDef_128 N τ z) fun j c =>
        fderiv ℂ (fun w => matrixDef_362 N τ w c) z (Pi.single j 1)

def IsMatrixNeZeroPred4 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel τ →
    matrixMatrixDef_128 N τ z ≠ 0

def IsLinIndepMatrixDerivLtPred : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (matrixMatrixDef_128 N τ z) fun j c =>
        fderiv ℂ (fun w => matrixDef_362 N τ w c) z (Pi.single j 1)

def IsMvpolyPolyMatrixExistsPred148 : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ), Siegel τ →
      G.IsHomogeneous k → (∀ p q, eval (matrixMatrixDef_128 N τ (polynomialRingsDef_88 τ m p q)) G = 0) →
        ∀ z, eval (matrixMatrixDef_128 N τ z) G = 0

def IsMvpolyPolyMatrixExistsPred134 : Prop :=
  ∀ g N k : ℕ, 2 ≤ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ), Siegel τ →
      G.IsHomogeneous k → (∀ p q, eval (matrixMatrixDef_128 N τ (polynomialRingsDef_88 τ m p q)) G = 0) →
        ∀ z, eval (matrixMatrixDef_128 N τ z) G = 0

def IsMvpolyPolyMatrixExistsPred166 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ y : CoreArithmeticNs3768 g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (matrixMatrixDef_128 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • matrixMatrixDef_128 N τ z

def IsMatrixExistsPred138 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' →
      (∀ p q, IsMatrixExistsPred224 N τ τ' (polynomialRingsDef_88 τ M p q) (polynomialRingsDef_88 τ' M p q)) →
        ∀ z, ∃ z', IsMatrixExistsPred224 N τ τ' z z'

def IsMatrixLinearEqPred538 : Prop :=
  IsMvpolyPolyMatrixExistsPred134 → IsMatrixNeZeroPred6 → IsMvpolyPolyMatrixExistsPred166 → IsMatrixExistsPred138

def IsDiffMatrixExistsPred2 : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), 2 ≤ N → Siegel τ → Siegel τ' →
    (∀ z, ∃ z', IsMatrixExistsPred224 N τ τ' z z') →
      ∃ F : (Fin g → ℂ) → Fin g → ℂ, Differentiable ℂ F ∧ ∀ z, IsMatrixExistsPred224 N τ τ' z (F z)

def IsMatrixLinearEqPred1036 : Prop :=
  IsMatrixExistsPred136 → IsLinIndepMatrixDerivLePred → IsMatrixNeZeroPred6 → IsDiffMatrixExistsPred2

def IsContMatrixExistsPred : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 2 ≤ N →
    Siegel τ → Siegel τ' → Continuous F → (∀ z, IsMatrixExistsPred224 N τ τ' z (F z)) →
      ∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z,
        F (z + (N : ℂ) • matrixMatrixDef_236 τ p q) = F z + μ

def IsMatrixLinearEqPred1248 : Prop :=
  IsMatrixEqPred70 → IsMatrixExistsPred136 → IsContMatrixExistsPred

def IsDiffMatrixExistsPred16 : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 0 < K → Siegel τ →
    Differentiable ℂ F →
    (∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z, F (z + (K : ℂ) • matrixMatrixDef_236 τ p q) = F z + μ) →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, F z = R *ᵥ z + b

def IsMatrixExistsPred90 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 2 ≤ N → 0 < M → N ∣ M → Siegel τ → Siegel τ' →
    (∀ z, IsMatrixExistsPred224 N τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ polynomialRingsDef_88 τ M p q + b = polynomialRingsDef_88 τ' M p q + (N : ℂ) • matrixMatrixDef_236 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      CoreArithmeticNs3394 (M * N) γ ∧ τ' = matrixMatrixDef_20 γ τ

def IsMatrixExistsPred222 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 (M * N) γ → ∃ ε : CoreArithmeticNs3768 g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', IsMatrixLinearDvdPred2 M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ c, matrixDef_668 M (matrixMatrixDef_20 γ τ) c = κ * ε c * matrixDef_668 M τ c

def IsMatrixExistsPred202 : Prop :=
  ∀ (g N M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M), 2 ≤ N → 0 < M →
    N ∣ M → Siegel τ → ∃ c', IsMatrixLinearDvdPred2 M N c c' ∧ matrixDef_668 M τ c' ≠ 0

def IsMatrixLinearEqPred1530 : Prop :=
  IsMatrixNeZeroPred6 → IsMatrixExistsPred202

end Arithmetic2.AbelianHeights
