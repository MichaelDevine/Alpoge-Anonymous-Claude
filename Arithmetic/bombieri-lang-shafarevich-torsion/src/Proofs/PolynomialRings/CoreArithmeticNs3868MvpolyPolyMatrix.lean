module
public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred54
public import Proofs.PolynomialRings.CoreArithmeticNs3868MatrixEqPred14

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open MvPolynomial

variable {g M : ℕ}

def IsMvpolyPolyMatrixExistsPred14 (g M D : ℕ) : Prop :=
  ∀ I : Option (Fin g) → CoreArithmeticNs3768 g M,
    ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      (∀ (k : ℕ) (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ),
        ((q.coeff k).coeff m).den ∣ D) ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), Siegel τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * matrixDef_668 M τ c)
            (fun c => (t : ℂ) * matrixDef_362 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) *
            (matrixDef_878 M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def IsPolynomialRingsLtPred148 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsMvpolyPolyMatrixExistsPred94 g M

def IsPolynomialRingsLtPred38 (L : ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    0 < D g M ∧ IsMvpolyPolyMatrixExistsPred14 g M (D g M)

def IsPolynomialRingsLtPred122 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → 0 < N g M ∧ IsMvpolyPolyMatrixExistsPred22 g M hM (N g M)

def IsPolynomialRingsLtPred146 : Prop :=
  ∀ g M D : ℕ, 0 < D → IsMvpolyPolyMatrixExistsPred14 g M D → IsMvpolyPolyWeightedHomogExistsPred4 g M D

def IsPolynomialRingsLtPred70 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsMatrixEqPred14 g M

def IsPolynomialRingsLtPred114 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsContEqPred4 g M

def IsPolynomialRingsLtPred82 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsMvpolyPolyMatrixExistsPred26 g M

def IsPolynomialRingsLtPred16 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsMvpolyPolyMatrixExistsPred158 g M

def IsPolynomialRingsLtPred144 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsMvpolyPolyMatrixExistsPred40 g M

def IsPolynomialRingsLtPred98 : Prop :=
  MvpolyPolyIdealStruct110 → MvpolyPolyIdealStruct84 → IsPrimeLtPred4 → IsMatrixExistsPred126 →
    IsAnalyticMatrixEqPred → MvpolyPolyIdealStruct40 → IsMatrixExistsPred114 →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → IsMvpolyPolyMatrixExistsPred94 g M → IsMatrixEqPred14 g M →
      IsContEqPred4 g M → IsMvpolyPolyMatrixExistsPred26 g M →
        IsMvpolyPolyMatrixExistsPred158 g M

def IsPolynomialRingsLtPred24 : Prop :=
  IsMatrixNormExistsPred8 → ∀ g M : ℕ, 0 < M → IsMatrixEqPred14 g M → IsPolynomialRingsExistsPred210 g M →
    IsMatrixExistsPred36 g M → IsContEqPred4 g M

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
