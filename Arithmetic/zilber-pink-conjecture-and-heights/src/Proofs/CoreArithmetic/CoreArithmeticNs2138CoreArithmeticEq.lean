import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRingsEq

set_option autoImplicit false
namespace CoreArithmeticNs2138
open OptimalSubvarieties

def IsCoreArithmeticEqPred942 : Prop := IsMvpolyPolyFinrankExistsPred62 CoreArithmeticNs186
def CoreArithmeticNs2660 : Prop := IsMatrixLinearEqPred1270 ∧ IsMatrixLinearEqPred374
theorem matrix_linear_prop_lem_2282 (s : MatrixLinearStruct122) (artin_galois_ne_zero_lem_226 : IsMatrixLinearEqPred322) (ind : ComplexAnalyticStruct) (matrix_linear_prop_lem_1742 : IsMatrixLinearEqPred968) (polynomial_rings_prop_lem_254 : PolynomialRingsNs58.IsPolynomialRingsEqPred406) (a : IsCoreArithmeticEqPred942) : CoreArithmeticNs2660 :=
  have z := artin_galois_ne_zero_lem_226 _ s (ind _ s a)
  ⟨matrix_linear_prop_lem_1742 z, polynomial_rings_prop_lem_254 z⟩
end CoreArithmeticNs2138
