module
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart5
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

def IsMatrixDetExistsPred50 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (π : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T → IsMvpolyPolyAbsLtPred M (T.map π.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
          ∀ (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M),
            matrixDef_362 M (matrixMatrixDef_50 γ τ) (A *ᵥ z) (π c) =
              s * ζ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * matrixDef_362 M τ z c

def IsPolynomialRingsEqPred988 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixLtPred38 → IsSubmoduleMatrixLtPred → IsMatrixExistsPred62 →
    IsMatrixDetExistsPred50

def IsMatrixNormExistsPred6 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : matrixDef_580 g → ℂ, ‖t‖ < ε → Siegel (matrixSumMatrixDef_22 τ t)) ∧
    ∀ c : CoreArithmeticNs3768 g M,
      ContDiffOn ℂ 1 (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) (Metric.ball 0 ε)

def IsMatrixExistsPred162 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0

def IsMatrixExistsPred154 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    (∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0) →
      ∃ f : Frame g M, matrixDetMatrixDef_8 M (matrixMatrixDef_50 γ τ) f ≠ 0

def IsPolynomialRingsEqPred390 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixDetExistsPred50 → IsMatrixNormExistsPred6 →
    IsMatrixExistsPred154

def IsPolynomialRingsEqPred1692 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixExistsPred182 → IsMatrixExistsPred162 →
    IsMatrixExistsPred154 → IsMatrixExistsPred60

def IsMatrixExpNormExistsPred6 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      (∃ c' : CoreArithmeticNs3768 g M, δ ≤ ‖matrixDef_668 M τ c'‖) ∧
      (∀ c' : CoreArithmeticNs3768 g M, ‖matrixDef_668 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
        ‖eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def IsPolynomialRingsExistsPred450 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (IsMvpolyPolyIdealExistsPred106 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧ eval x (mvpolyPolyProdDef_52 T) ≠ 0) →
        x ∈ IsMvpolyPolyIdealExistsPred106 g M

def IsPolynomialRingsEqPred1358 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixExistsPred182 → IsMatrixDetExistsPred50 → IsMatrixNormExistsPred6 →
    IsMatrixExpNormExistsPred6 → IsPolynomialRingsExistsPred450

def IsPrimeEqPred22 : Prop :=
  ∀ g M : ℕ, (mvpolyPolyIdealDef_102 g M).IsPrime

def IsPolynomialRingsEqPred822 : Prop :=
  IsMatrixNormExistsPred6 → IsPrimeEqPred22

def IsMvpolyPolyExistsPred196 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (CoreArithmeticNs3768 g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ mvpolyPolyIdealDef_102 g M

def IsPolynomialRingsEqPred844 : Prop :=
  IsPrimeEqPred22 → IsMvpolyPolyExistsPred196 → IsMatrixExistsPred60 → IsMatrixNormExistsPred6 →
    IsPolynomialRingsExistsPred450 → MvpolyPolyIdealStruct32 → MvpolyPolyIdealStruct138 → IsMvpolyPolyIrredNeZeroPred →
      MvpolyPolyIdealStruct150 → IsMatrixLinearExistsPred200

def IsMatrixExistsPred122 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ z : Fin g → ℂ, ∃ c : CoreArithmeticNs3768 g 2, matrixDef_362 2 τ z c ≠ 0

def IsPolynomialRingsEqPred68 : Prop :=
  IsMatrixExistsPred122 → IsMatrixExistsPred114

end Arithmetic2.AbelianHeights
