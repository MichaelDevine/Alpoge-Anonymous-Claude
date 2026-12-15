import Proofs.MatrixLinear.EffectiveFormPolynomialRingsEq
namespace Arithmetic2.EffectiveForm

theorem core_arithmetic_eq_lem_23576 : IsMatrixLinearEqPred1054 := fun val_fld_4704 hD hT h_eq_hyp_4996 h_finite_hyp_38 h_step_hyp_56208 core_arithmetic_eq_lem_21646 hK =>
  { toMatrixLinearStruct204 := hK
    val_fld_1770 := fun hC => PolynomialRingsNs414.polynomial_rings_le_lem_1234 h_step_hyp_56208 hC
    zero := fun hC => PolynomialRingsNs414.polynomial_rings_eq_lem_4240 hT hK hC
    one := fun hC => PolynomialRingsNs414.core_arithmetic_eq_lem_12084 hT hK hC
    nat := fun hC mkPlacedTensor => PolynomialRingsNs414.polynomial_rings_eq_lem_4682 hT hK hC mkPlacedTensor
    sub := fun hC hφ hψ => PolynomialRingsNs414.polynomial_rings_eq_lem_2054 hT hK hC hφ hψ
    div := fun hC hφ hψ => PolynomialRingsNs414.polynomial_rings_eq_lem_1412 hT hK hC hφ hψ
    smul := fun hC ha hφ => PolynomialRingsNs414.polynomial_rings_eq_lem_7238 hT hK hC ha hφ
    pow := fun hC hφ mkPlacedTensor => PolynomialRingsNs414.polynomial_rings_eq_lem_562 hD hT hK h_eq_hyp_4996 hC hφ mkPlacedTensor
    zpow := fun hC hφ mkPlacedTensor => PolynomialRingsNs414.polynomial_rings_eq_lem_1760 hD hT hK h_eq_hyp_4996 hC hφ mkPlacedTensor
    sum := fun hC matrix_eq_zero_lem_168 hφ => PolynomialRingsNs414.sum_eq_lem_320 hD hT hK h_eq_hyp_4996 hC matrix_eq_zero_lem_168 hφ
    prod := fun hC matrix_eq_zero_lem_168 hφ => PolynomialRingsNs414.prod_eq_lem_242 hD hT hK h_eq_hyp_4996 hC matrix_eq_zero_lem_168 hφ
    matrix_linear_eq_of_mvpoly_poly_lem_274 := fun hC coreArithmeticDef_2268 hφ hψ hy => PolynomialRingsNs414.polynomial_rings_eq_lem_3966 hD hT hK h_eq_hyp_4996 hC coreArithmeticDef_2268 hφ hψ hy
    prop_fld_454 := fun e hC core_arithmetic_eq_lem_17194 hb h => PolynomialRingsNs414.polynomial_rings_exists_lem_328 hK e hC core_arithmetic_eq_lem_17194 hb h
    prop_fld_2034 := fun e hC core_arithmetic_eq_lem_17194 hb h => PolynomialRingsNs414.polynomial_rings_eq_lem_2334 hD hK e hC core_arithmetic_eq_lem_17194 hb h
    deriv_sum_eq_of_coeff_lem := fun hC hX hφ => PolynomialRingsNs414.matrix_linear_eq_lem_9708 hD hT hK h_eq_hyp_4996 h_finite_hyp_38 h_step_hyp_56208 core_arithmetic_eq_lem_21646 hC hX hφ
    prop_fld_1716 := fun e hC core_arithmetic_eq_lem_17194 hb h => PolynomialRingsNs414.matrix_linear_exists_lem_436 hD hK val_fld_4704 h_finite_hyp_38 e hC core_arithmetic_eq_lem_17194 hb h
    indep := fun hC matrix_eq_zero_lem_168 hφ => PolynomialRingsNs414.lin_indep_eq_lem_80 hD hT hK h_eq_hyp_4996 hC matrix_eq_zero_lem_168 hφ
    span := fun hC matrix_eq_zero_lem_168 hφ hψ => PolynomialRingsNs414.submodule_mem_lem_70 hD hT hK h_eq_hyp_4996 hC matrix_eq_zero_lem_168 hφ hψ }

end Arithmetic2.EffectiveForm

