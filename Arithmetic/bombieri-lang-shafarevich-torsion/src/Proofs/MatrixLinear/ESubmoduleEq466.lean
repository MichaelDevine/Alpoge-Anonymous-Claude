import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.MatrixLinearNs1458MvpolyPolyEq
set_option autoImplicit false

namespace ProjectiveVarieties.E

theorem submodule_eq_lem_466 : CoreArithmeticNs14 → PolynomialRingsStruct458 → CoreArithmeticNs2422 := fun _ _ _ _ _ _ _ _ hd h =>
  ⟨MatrixLinearNs1458.mvpoly_poly_eq_lem_20 hd (MatrixLinearNs1458.le h), fun β => MatrixLinearNs1458.convex_measure_mem_lem_12 hd h β fun z => Submodule.subset_span ⟨z, rfl⟩⟩

end ProjectiveVarieties.E
