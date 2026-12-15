import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660
import Proofs.MatrixLinear.MatrixLinearNs718PolynomialRingsEq
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412
theorem matrix_linear_eq_lem_8048 (k : Type) [Field k] [CharZero k] : MatrixLinearNs84 k := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (MatrixLinearNs718.J.prod_le_of_mvpoly_poly_lem_16 (MatrixLinearNs718.polynomial_rings_eq_lem_48 k) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
end MatrixLinearNs2160.MatrixLinearNs2412
