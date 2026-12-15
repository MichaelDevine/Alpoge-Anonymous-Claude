import Proofs.PolynomialRings.PolynomialRingsNs334LeMvpolyPoly
import Proofs.PolynomialRings.PolynomialRingsNs334TotDegLe

namespace Arithmetic2.Hyperbolic

theorem core_arithmetic_eq_lem_3316 : MvpolyPolyIrredStruct2 := by
  intro k K _ _ _ n j ξ w hξ
  constructor
  · exact PolynomialRingsNs334.mvpoly_poly_irred_eq_zero_lem_2 ξ w hξ
  · rintro ⟨Q, hQ, -, hw, hb⟩
    exact PolynomialRingsNs334.polynomial_rings_eq_of_mvpoly_poly_lem_680 ξ w Q hQ hw hb

end Arithmetic2.Hyperbolic
