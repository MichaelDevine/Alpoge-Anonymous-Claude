import Proofs.ComplexAnalytic.PolynomialRingsNs120CombinatoricsGraphNs978
import Proofs.CombinatoricsGraph.MatrixLinearNs434SumNeZero

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs434

theorem combinatorics_graph_eq_zero_of_mvpoly_poly_lem : IsPolySeparableInjExistsPred := fun a _ _ _ P p hA hD => (InjMvpolyPolyStruct a P p hA hD).imp fun _ h =>
  ⟨fun w m => (h w m).1, fun w m => ⟨(h w m).2.1, Set.ext_iff.1 (h w m).2.2⟩⟩

end PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs434
