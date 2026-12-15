import Proofs.MatrixLinear.CoreArithmeticNs3662Ground

namespace Arithmetic2.CoreArithmeticNs3662.Local2

theorem polynomial_rings_eq_lem_56 (h1 : IsMatrixLinearEqPred166) (h2 : IsMatrixLinearEqPred604) (h3 : IsMatrixLinearEqPred626) (h4 : IsMatrixLinearEqPred1484) (h5 : IsMatrixLinearEqPred1600) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqPred1602)
    (h7 : IsMatrixLinearEqPred1240) (h_dvd_hyp_98 : PolynomialRingsNs836) (h_eq_hyp_32 : WittSubspaceNs530) (h_step_hyp_48100 : IsMatrixLinearEqPred1060) (h_step_hyp_13094 : IsMatrixLinearEqPred1456) (h12 : IsMatrixLinearEqPred816) (h13 : ArtinGaloisNs1700)
    (h_step_hyp_27294 : IsWittSubspaceEqPred1406) (h_norm_lt_hyp_10 : IsMatrixLinearEqPred1746) (h_norm_lt_hyp_22 : IsWittSubspaceEqPred564) (h_le_hyp_4630 : IsMatrixLinearEqPred1018) (h_step_hyp_41014 : IsMatrixLinearEqPred198) (h_eq_hyp_1574 : IsMatrixLinearEqPred1922)
    (h_le_hyp_11598 : IsMatrixLinearEqPred700) (h21 : IsMatrixLinearEqPred606) (h_step_hyp_13280 : IsMatrixLinearEqPred368) (G : Ground) : CoreArithmeticNs2030 :=
  have sk := h2 G.polynomial_rings_mem_of_has_deriv_deriv_lem (h1 G.polynomial_rings_mem_of_has_deriv_deriv_lem)
  have polynomial_rings_eq_of_inj_prod_lem := h4 G
  have matrix_linear_exists_lem_470 := h5 G polynomial_rings_eq_of_inj_prod_lem
  have co := h7 G
  have cl := h_dvd_hyp_98 G co
  have un := h_eq_hyp_32 G polynomial_rings_eq_of_inj_prod_lem co cl
  have fa := h_step_hyp_48100 G polynomial_rings_eq_of_inj_prod_lem co cl un
  have la := h_step_hyp_13094 G h3 polynomial_rings_eq_of_inj_prod_lem co fa
  have va := h12 G co la
  have ge := h_eq_hyp_1574 G sk co cl matrix_linear_exists_lem_470.1 matrix_linear_exists_lem_470.2
  have de := h_le_hyp_11598 G sk polynomial_rings_eq_of_inj_prod_lem ge.1 ge.2
  ⟨sk, h3, matrix_linear_exists_lem_470.2, co, fa, h_step_hyp_27294 G co la va, h_norm_lt_hyp_10 G co cl fa, h_le_hyp_4630 G co fa va (h_norm_lt_hyp_22 G co fa), h_step_hyp_41014 G co cl fa, de,
    h21 G sk polynomial_rings_eq_of_inj_prod_lem (core_arithmetic_eq_lem_23628 G polynomial_rings_eq_of_inj_prod_lem) va (h13 G co cl fa) de, h_step_hyp_13280 G.polynomial_rings_mem_of_has_deriv_deriv_lem, ge.2, polynomial_rings_eq_of_inj_prod_lem, matrix_linear_exists_lem_470.1, cl, un, ge.1⟩

end Arithmetic2.CoreArithmeticNs3662.Local2
