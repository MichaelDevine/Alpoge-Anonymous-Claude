module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField

def IsMatrixExistsPred48 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      IsMvpolyPolyMatrixMemPred M γ → Siegel τ →
        mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) (matrixMatrixDef_20 γ τ) M = mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M

def PolynomialRingsStruct94 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (x : ℂ),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → φ x = x) → x ∈ Set.range i

def MvpolyPolyIdealStruct184 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (ι : Type) [Fintype ι]
    (I : Ideal (MvPolynomial ι ℂ)),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) →
      I ≤ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I)

def IsPolynomialRingsEqPred198 : Prop :=
  PolynomialRingsStruct94 → MvpolyPolyIdealStruct184

def IsMatrixExistsPred78 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → matrixDef_668 M τ ≠ 0

def IsPolynomialRingsEqPred778 : Prop :=
  IsMatrixExistsPred202 → IsMatrixExistsPred78

def IsPolynomialRingsExistsPred306 : Prop :=
  IsMatrixExistsPred78 →
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM) →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMatrixExistsPred242 g M) →
    IsMatrixExistsPred48 → MvpolyPolyIdealStruct184 → IsMatrixLinearExistsPred394

end Arithmetic2.AbelianHeights
