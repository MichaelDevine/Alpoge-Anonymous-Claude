module
public import Proofs.PolynomialRings.RothPolynomialRingsEqPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth

def polyDef_66 (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def IsAbsNeZeroPred30 (β MatrixLinearNs766 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → PolynomialRingsNs2176 c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (polyDef_66 c).mahlerMeasure * max 1 MatrixLinearNs766 ≤ y →
      ((polyDef_66 c).mahlerMeasure * y) ^ (-sqrtDef_4 β) / 150 < |α - x / y|

def IsSqrtExistsPred4 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ MatrixLinearNs766 : ℝ, IsAbsNeZeroPred30 β MatrixLinearNs766

def IsSqrtLePred (MatrixLinearNs766 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → IsAbsNeZeroPred30 (1 / ((n : ℝ) + 1)) (MatrixLinearNs766 n)

end Arithmetic2.Roth
