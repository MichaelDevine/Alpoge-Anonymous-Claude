import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.WPolynomialRingsMvpoly
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs1190.W

theorem artin_galois_eq_lem_4852 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred) : UniformPoints2.W.MatrixLinearStruct122 := fun _ _ _ _ _ _ fg _ _ _ _ _ δ ⟨_, _, _, d, m⟩ =>
  ⟨fun R a t h x _ => (polynomial_rings_prop_of_mvpoly_poly_lem_976 matrixLinearDef_1116 val_abs_ne_zero_lem_4 deriv_sum_eq_of_coeff_lem fg d δ fun j n => (h _ (h _ (a _ (m j n))).2).1).1 R t h x,
    fun β matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 a => (polynomial_rings_prop_of_mvpoly_poly_lem_976 matrixLinearDef_1116 val_abs_ne_zero_lem_4 deriv_sum_eq_of_coeff_lem fg d δ fun j n => a _ (m j n)).2 β matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986⟩

end UniformPoints2.CoreArithmeticNs1190.W
