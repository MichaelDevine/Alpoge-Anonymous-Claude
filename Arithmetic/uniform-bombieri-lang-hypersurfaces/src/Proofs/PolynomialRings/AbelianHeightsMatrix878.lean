module
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

def matrixDef_878 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) : ℂ :=
  (Matrix.of fun s t : Option (Fin g) =>
    t.elim (matrixDef_362 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => matrixDef_362 M τ w (I s)) z (Pi.single j 1)).det

def IsMvpolyPolyIdealExistsPred84 (g M : ℕ) : Set (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • matrixDef_484 M τ) (r • fun c => matrixDef_362 M τ z c)}

def mvpolyPolyIdealDef_52 (g M : ℕ) : Ideal (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :=
  vanishingIdeal ℂ (IsMvpolyPolyIdealExistsPred84 g M)

def IsPolynomialRingsExistsPred38 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) →
      (∃ c : CoreArithmeticNs3768 g M, x (Sum.inr c) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred84 g M

def IsMatrixNormExistsPred8 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : matrixDef_580 g → ℂ, ‖t‖ < ε → Siegel (matrixSumMatrixDef_22 τ t)) ∧
    ∀ c : CoreArithmeticNs3768 g M,
      ContDiffOn ℂ 1 (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) =>
        matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

def IsMatrixExistsPred216 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → CoreArithmeticNs3768 g M, matrixDef_878 M τ z I ≠ 0

def IsMatrixExistsPred8 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → CoreArithmeticNs3768 g M, matrixDef_878 M τ z I ≠ 0

def IsPolynomialRingsEqPred1658 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixExistsPred182 → IsMatrixDetExistsPred50 → IsMatrixNormExistsPred8 →
    IsMatrixExistsPred216 → IsMatrixExistsPred8

def IsPolynomialRingsExistsPred310 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (IsMvpolyPolyIdealExistsPred84 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) →
      (∃ c : CoreArithmeticNs3768 g M, x (Sum.inr c) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred84 g M

def IsPolynomialRingsEqPred486 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixExistsPred182 → IsMatrixDetExistsPred50 → IsMatrixNormExistsPred8 →
    IsMatrixExpNormExistsPred6 → IsMatrixExistsPred122 → IsPolynomialRingsExistsPred310

def IsPrimeEqPred18 : Prop :=
  ∀ g M : ℕ, (mvpolyPolyIdealDef_52 g M).IsPrime

def IsPolynomialRingsEqPred102 : Prop :=
  IsMatrixNormExistsPred8 → IsPrimeEqPred18

def IsMvpolyPolyExistsPred272 : Prop :=
  ∀ (g M : ℕ)
    (q : Fin (g * (g + 1) / 2 + g + 3) → MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + g + 3)) ℂ, R ≠ 0 ∧ aeval q R ∈ mvpolyPolyIdealDef_52 g M

def IsPolynomialRingsEqPred216 : Prop :=
  IsPrimeEqPred18 → IsMvpolyPolyExistsPred272 → IsMatrixExistsPred60 →
    IsMatrixExistsPred8 → IsMatrixNormExistsPred6 → IsMatrixNormExistsPred8 → IsPolynomialRingsExistsPred310 →
      MvpolyPolyIdealStruct32 → MvpolyPolyIdealStruct138 → IsMvpolyPolyIrredNeZeroPred →
        MvpolyPolyIdealStruct150 → IsPolynomialRingsExistsPred38

end Arithmetic2.AbelianHeights
