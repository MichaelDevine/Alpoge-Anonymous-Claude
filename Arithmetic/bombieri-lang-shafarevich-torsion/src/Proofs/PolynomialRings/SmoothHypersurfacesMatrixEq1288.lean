import Proofs.PolynomialRings.SmoothHypersurfacesDefsConvexMeasureNs88
import Proofs.PolynomialRings.MatrixLinearNs2MvpolyPolyEq
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial
theorem matrix_eq_lem_1288 : IsMvpolyPolyEqPred100 := fun _ A _ F =>
  ⟨MatrixLinearNs2.mvpoly_poly_eq_lem F, fun g h => MatrixLinearNs2.mul g h F, fun g _ => MatrixLinearNs2.hom g F, fun a g _ => MatrixLinearNs2.submodule_eq_lem_242 g F a, MatrixLinearNs2.has_deriv_deriv_eq_lem_10 F,
    fun _ _ f => ⟨fun g => MatrixLinearNs2.witt_subspace_eq_lem_6 g F f, fun Y => MatrixLinearNs2.matrix_deriv_eq_lem_10 Y F f, fun I => Matrix.ext fun q r => MatrixLinearNs2.mvpoly_poly_matrix_eq_lem_62 F f r.1 r.2 (I q), MatrixLinearNs2.coeff_sum_eq_of_mvpoly_poly_lem_6 F f, MatrixLinearNs2.deriv_eq_lem_856 F f⟩,
    fun Y I q => MatrixLinearNs2.co Y F (I q), fun g x j => MatrixLinearNs2.deriv_sum_eq_lem_62 g F (RingHom.id A) x j, fun S g => MatrixLinearNs2.core_arithmetic_prop_lem_12 g F S,
    fun _ _ _ D => ⟨MatrixLinearNs2.supp_coeff_eq_lem_16 F D, fun _ H α o => H fun z => o ((MatrixLinearNs2.supp_coeff_eq_lem_16 F D α).trans (by rw [z, map_zero])), fun g => MatrixLinearNs2.deriv_sum_eq_of_coeff_lem g F D fun p => MatrixLinearNs2.supp_coeff_eq_lem_16 p D,
      fun g => (MatrixLinearNs2.deriv_sum_eq_of_coeff_lem g.val F D (Δ := coeff_abs_eq_lem_2 D) fun p => MatrixLinearNs2.supp_coeff_eq_lem_16 p D).trans (congrArg _ (by
        rw [arithmeticAction, MatrixLinearNs2.ac, Units.mul_inv_cancel_left]
        rfl))⟩⟩
end SmoothHypersurfaces
