module
public import Proofs.AbelianHeights.LogHeightDiscr

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

open MvPolynomial Arithmetic2.AbelianHeights

def IsMvpolyPolyCoeffExistsPred42 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (abelianHeightsDef_282 g * (q.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0

def IsPolynomialRingsEqPred774 : Prop :=
  IsMvpolyPolyCoeffExistsPred42 → IsAbelianHeightsExistsPred128

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
