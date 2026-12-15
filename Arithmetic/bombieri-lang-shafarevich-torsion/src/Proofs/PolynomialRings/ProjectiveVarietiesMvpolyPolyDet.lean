import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.MatrixLinear.MatrixLinearNs1014SumNeZero

set_option autoImplicit false
namespace ProjectiveVarieties

theorem mvpoly_poly_det_eq_lem_2 : ConvexMeasureNs280 → IsIdealPrimeIffPred2 := fun h N c k _ G κ x h0 d =>
  MatrixLinearNs1014.prime_eventually_lem G κ x h0 (fun z => d (((MvPolynomial.eval x).map_det _).trans z)) (h N c k G κ x h0 d).1 ((h N c k G κ x h0 d).2 _)

end ProjectiveVarieties
