import Proofs.PolynomialRings.MatrixLinearNs44CutOutIn
import Proofs.MatrixLinear.MatrixLinearNs44ConvexMeasureNs1330
import Proofs.CoreArithmetic.HMatrixLinearNs130

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open PureShimura.CombinatoricsGraphNs1064 (AbelianHeightsNs314)

def MvpolyPolyAnalyticStruct4 : Prop := ∀ (D : PolynomialRingsNs280) Γ (M : ℕ), 0 < M → D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ → Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → ∃ (r k : ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ),
  SchemesCurvesNs954 D Γ k u ∧ (∀ i, AbelianHeightsNs314 D k fun y => u y i) ∧ ∀ y, D.CombinatoricsGraphNs366 y → ∀ i j, IsAlgebraic ℚ (u y i / u y j)
def IsComplexAnalyticEqPred90 : Prop := ConvexMeasureNs1330 → CombinatoricsGraphNs1064.IsDiffAbsExistsPred → H.IsExpNormExistsPred26 → F.CoreArithmeticNs2540 → Nonempty WittSubspaceNs1120 → MvpolyPolyAnalyticStruct4

end PureShimura.MatrixLinearNs44
