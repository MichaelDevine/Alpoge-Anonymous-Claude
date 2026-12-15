module
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrixPart4
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

def IsMvpolyPolyIdealExistsPred112 (g M : ℕ) : Set (CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
    x = Sum.elim (fun c => s * matrixDef_668 M τ c) (fun f => s ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ f)}

def mvpolyPolyIdealDef_92 (g M : ℕ) : Ideal (MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ) :=
  vanishingIdeal ℂ (IsMvpolyPolyIdealExistsPred112 g M)

def IsMatrixNormExistsPred4 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : matrixDef_580 g → ℂ, ‖t‖ < ε → Siegel (matrixSumMatrixDef_22 τ t)) ∧
    ∀ f : Frame g M,
      ContDiffOn ℂ 1 (fun t => matrixDetMatrixDef_8 M (matrixSumMatrixDef_22 τ t) f) (Metric.ball 0 ε)

def IsPrimeEqPred108 : Prop :=
  ∀ g M : ℕ, (mvpolyPolyIdealDef_92 g M).IsPrime

def IsPolynomialRingsEqPred226 : Prop :=
  IsMatrixNormExistsPred6 → IsMatrixNormExistsPred4 → IsPrimeEqPred108

def IsMvpolyPolyExistsPred282 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ mvpolyPolyIdealDef_92 g M

def IsPolynomialRingsEqPred222 : Prop :=
  IsMvpolyPolyWeightedHomogExistsPred38 → IsMvpolyPolyExistsPred282

def IsPolynomialRingsExistsPred148 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (IsMvpolyPolyIdealExistsPred112 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred112 g M

def IsPolynomialRingsEqPred1320 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixExistsPred182 → IsMatrixDetExistsPred46 → IsMatrixNormExistsPred6 →
    IsMatrixNormExistsPred4 → IsMatrixExpNormExistsPred6 → IsPolynomialRingsExistsPred148

def IsPolynomialRingsExistsPred222 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_92 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred112 g M

def IsPolynomialRingsEqPred42 : Prop :=
  IsPrimeEqPred108 → IsMvpolyPolyExistsPred282 → IsMatrixExistsPred60 →
    IsMatrixNormExistsPred6 → IsMatrixNormExistsPred4 → IsPolynomialRingsExistsPred148 → MvpolyPolyIdealStruct32 →
      MvpolyPolyIdealStruct138 → IsMvpolyPolyIrredNeZeroPred → MvpolyPolyIdealStruct150 → IsPolynomialRingsExistsPred222

def IsPolynomialRingsEqPred510 : Prop :=
  IsPolynomialRingsExistsPred222 → IsMatrixExistsPred114 → IsMvpolyPolyExistsPred244

end Arithmetic2.AbelianHeights
