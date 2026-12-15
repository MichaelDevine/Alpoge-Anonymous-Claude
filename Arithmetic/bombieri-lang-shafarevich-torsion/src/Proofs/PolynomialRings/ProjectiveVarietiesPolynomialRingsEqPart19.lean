import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.MatrixLinear.MatrixLinearNs1014SumNeZero

set_option autoImplicit false
namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_6744 : ConvexMeasureNs280 := fun _ _ _ _ G κ x h0 d =>
  ⟨MatrixLinearNs1014.mvpoly_poly_ideal_eq_zero_lem_10 G κ x h0 fun z => d (((MvPolynomial.eval x).map_det _).trans z), MatrixLinearNs1014.matrix_linear_exists_of_mvpoly_poly_lem_62 x⟩

end ProjectiveVarieties
