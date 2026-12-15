module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic2546
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred238
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred232

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial Complex

def IsMvpolyPolyMatrixExistsPred56 : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ y : CoreArithmeticNs3768 g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CoreArithmeticNs3768 g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (matrixMatrixDef_128 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • matrixMatrixDef_128 2 τ z

def IsMatrixExistsPred260 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' →
      (∀ p q, IsMatrixExistsPred224 2 τ τ' (polynomialRingsDef_88 τ M p q) (polynomialRingsDef_88 τ' M p q)) →
        ∀ z, ∃ z', IsMatrixExistsPred224 2 τ τ' z z'

def IsPolynomialRingsEqPred354 : Prop :=
  IsMvpolyPolyMatrixExistsPred148 → IsMatrixNeZeroPred4 → IsMvpolyPolyMatrixExistsPred56 → IsMatrixExistsPred260

def IsMatrixExistsPred10 : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), Siegel τ → Siegel τ' →
    (∀ z, ∃ z', IsMatrixExistsPred224 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, IsMatrixExistsPred224 2 τ τ' z (R *ᵥ z + b)

def IsMatrixExistsPred100 : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), Siegel τ → Siegel τ' →
    (∀ z, IsMatrixExistsPred224 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        matrixMatrixDef_128 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • matrixMatrixDef_128 2 τ z

def IsPolynomialRingsEqPred1564 : Prop :=
  IsDiffMatrixEqPred4 → IsMatrixNeZeroPred4 → IsMatrixExistsPred238 →
    IsMatrixEqPred70 → IsDiffMatrixExistsPred → IsMatrixExistsPred100

def IsMatrixExistsPred118 : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → Siegel τ → Siegel τ' →
    (∀ z, IsMatrixExistsPred224 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ polynomialRingsDef_88 τ M p q + b = polynomialRingsDef_88 τ' M p q + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      CoreArithmeticNs3394 (M * 2) γ ∧ τ' = matrixMatrixDef_20 γ τ

def IsPolynomialRingsEqPred1654 : Prop :=
  IsMatrixEqPred70 → IsMatrixNeZeroPred4 → IsMatrixExistsPred100 →
    IsMatrixExistsPred118

def IsMatrixExistsPred64 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M), 0 < M → 2 ∣ M →
    Siegel τ → ∃ c', IsMatrixLinearDvdPred2 M 2 c c' ∧ matrixDef_668 M τ c' ≠ 0

def IsPolynomialRingsEqPred702 : Prop :=
  IsMatrixNeZeroPred4 → IsMatrixExistsPred64

def IsMatrixExistsPred40 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → IsMatrixMatrixExistsPred16 M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        CoreArithmeticNs3394 (M * 2) γ ∧ τ' = matrixMatrixDef_20 γ τ

def IsPolynomialRingsEqPred768 : Prop :=
  IsMatrixLtPred48 → IsMatrixExistsPred260 → IsMatrixExistsPred10 →
    IsMatrixExistsPred238 → IsMatrixExistsPred118 → IsMatrixExistsPred40

def IsPolynomialRingsEqPred1198 : Prop :=
  IsMatrixExistsPred40 → IsMatrixExistsPred84 → IsMatrixExistsPred64 →
    IsMatrixExistsPred150

def IsPolynomialRingsEqPred1260 : Prop :=
  IsMatrixExistsPred40 → IsMatrixExistsPred84 → IsMatrixExistsPred64 →
    IsMatrixNeZeroPred4 → IsMatrixExistsPred188 → IsMatrixDetExistsPred38 →
      IsMatrixExistsPred234

def IsPolynomialRingsEqPred12 : Prop :=
  IsMatrixExistsPred40 → IsMatrixExistsPred188 → IsContMatrixAbsExistsPred4 →
    IsMatrixExistsPred64 → IsMatrixEventuallyPred6

def IsPolynomialRingsEqPred346 : Prop :=
  IsMatrixExistsPred188 → IsMatrixNeZeroPred4 → IsMatrixDetExistsPred16

def IsPolynomialRingsExistsPred488 : Prop :=
  IsPolynomialRingsExistsPred38 → IsMatrixExistsPred114 → IsCoprimeLtPred2 → IsMatrixNeZeroPred4 →
    IsMatrixExistsPred150 → IsNormLtPred2 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      IsMatrixCoprimeEqZeroPred g M hM → IsMatrixCoprimeExistsPred g M hM

def IsPolynomialRingsExistsPred380 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMvpolyPolyMatrixExistsPred94 g M

end Arithmetic2.AbelianHeights
