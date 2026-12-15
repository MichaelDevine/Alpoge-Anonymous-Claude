import Proofs.MatrixLinear.MatrixLinearNs206MatrixLinearLe
import Proofs.ComplexAnalytic.MatrixLinearNs206NatDegExists
import Proofs.MatrixLinear.HMatrixLinear906
import Proofs.MatrixLinear.MatrixLinearNs206Add
import Proofs.MatrixLinear.MatrixLinearNs206MatrixLinearEq
import Proofs.PolynomialRings.MatrixLinearNs206ArtinGaloisNs1868
import Proofs.WittSubspace.HWittSubspaceEq
import Proofs.PolynomialRings.PolynomialRingsNs840DiffOnDiff
import Proofs.PolynomialRings.MatrixLinearNs206PolynomialRings576
import Proofs.AbelianHeights.MatrixLinearNs206SumMem2072

set_option autoImplicit false
namespace ArtinGaloisNs298.MatrixLinearNs206
open MatrixLinearNs2372 OptimalSubvarieties

theorem core_arithmetic_prop_lem_3428 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (ci : MatrixLinearNs1428.DerivInjStruct) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_5106 : IsMatrixLinearIffPred6)
    (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (h0 : MatrixLinearNs1842.CardStruct) (good : IsWittSubspaceEqPred1046) (go : IsMatrixExistsPred246 7) (core_arithmetic_eq_lem_14142 : IsMvpolyPolyExistsPred112) (matrixMatrixDef_250 : H.MvpolyPolyInfPlaceStruct4 (CoreArithmeticNs1418.absDef_436 20)) (matrix_linear_eq_lem_3238 : H.IsFinrankLePred28)
    (inv : H.IsMatrixLinearExistsPred482) : IsMvpolyPolyFinrankLePred4 :=
  top h0 coreArithmeticDef_2492 go H.matrix_linear_le_lem_1748 H.matrix_linear_eq_lem_3982 H.matrix_le_lem_196 H.matrix_linear_eq_lem_9862 (H.mvpoly_poly_eq_lem_2600 val_fld_5106) matrix_linear_eq_lem_3238 inv (polynomial_rings_prop_lem_576 sqrtNormIntegralDef core_arithmetic_eq_lem_9840 h_step_hyp_16924 prop_fld_68 ci log_sum_prod_exists_lem abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 good core_arithmetic_eq_lem_14142)
    (matrix_linear_prop_of_matrix_lem matrixMatrixDef_250 (PolynomialRingsNs840.matrix_linear_eq_lem_5332 (complex_analytic_le_lem_48 c0 abelian_heights_exists_lem_14)) polynomial_rings_exists_lem_526 polynomial_rings_mem_lem_296 (polynomial_rings_eq_lem_1062 (complex_analytic_le_lem_28 CurveReduction.ArtinGaloisNs678.core_arithmetic_ne_zero_lem_70 abelian_heights_exists_lem_14)) matrix_linear_eq_lem_13264 artin_galois_eq_lem_4852)

end ArtinGaloisNs298.MatrixLinearNs206
