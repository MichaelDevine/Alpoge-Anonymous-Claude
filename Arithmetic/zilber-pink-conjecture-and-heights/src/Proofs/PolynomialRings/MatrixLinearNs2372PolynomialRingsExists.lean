import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsPolynomialRingsExistsPred150 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' η : ℝ, c'⁻¹ ≤ CoreArithmeticNs1418.E 4 R₀ ∧
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ ConvexMeasureNs108 g c c' η

end MatrixLinearNs2372
