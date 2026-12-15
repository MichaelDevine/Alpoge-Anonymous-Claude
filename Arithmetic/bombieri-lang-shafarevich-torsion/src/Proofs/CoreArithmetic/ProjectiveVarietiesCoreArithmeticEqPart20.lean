import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.PolynomialRings.PolynomialRingsNs2052PolyEq2

namespace ProjectiveVarieties

theorem core_arithmetic_eq_lem_5250 : CoreArithmeticNs14 → IsMvpolyPolyAbsNeZeroPred := fun _ _ w r Δ => PolynomialRingsNs2052.abs_ne_zero_of_mvpoly_poly_lem_22 Metric.isOpen_ball (convex_ball w r) Δ

end ProjectiveVarieties
