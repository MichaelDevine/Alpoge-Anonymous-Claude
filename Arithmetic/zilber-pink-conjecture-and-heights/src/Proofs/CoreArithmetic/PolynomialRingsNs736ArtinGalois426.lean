import Proofs.ComplexAnalytic.PolynomialRingsNs736ComplexAnalyticExists
import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs736
open PureShimura
def artinGaloisDef_426 (F : ℕ → ℕ) := ComplexAnalyticNs36 F fun D R b => ∀ x ∈ D.X, ∀ a : IsPolynomialRingsEqPred490 D.n ℤ, MatrixLinearNs806.CoreArithmeticNs3214 D x (submoduleDef_248 a) → (∀ i, |a i| ≤ R) → ∃ G q m, PolynomialRingsNs606.AbelianHeightsNs410 D a b G q m
end PureShimuraBounds.PolynomialRingsNs736
