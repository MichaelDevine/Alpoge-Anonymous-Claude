import Proofs.MatrixLinear.GMatrixLinearEqPart3
import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232
import Proofs.MatrixLinear.TStatementTypeBridge
set_option autoImplicit false

namespace OptimalSubvarieties.G
open MatrixLinearNs2372
theorem core_arithmetic_eq_lem_25806 (G : PolynomialRingsStruct232) : TendstoIntegralStruct := schemes_curves_eq_lem_2 G.f.val_fld_574 G.f.val_fld_4024
theorem core_arithmetic_eq_lem_24388 (G : PolynomialRingsStruct232) (F : coreArithmeticDef_1042) (h : MvpolyPolyIdealStruct148) (b : WittSubspaceNs1172) : IsTensorLiouvilleExistsPred28 := core_arithmetic_eq_lem_5294 G.f.val_fld_574 F.val_fld_1226 h b
theorem core_arithmetic_eq_lem_17038 (G : PolynomialRingsStruct232) (F : coreArithmeticDef_1042) (b : WittSubspaceNs1172) : IsMatrixExistsPred112 := core_arithmetic_eq_lem_22682 G.f.val_fld_574 G.f.val_fld_4024 F.val_fld_346 F.val_fld_1226 F.val_fld_366 b
theorem core_arithmetic_eq_lem_3718 (G : PolynomialRingsStruct232) (F : coreArithmeticDef_1042) (h : MvpolyPolyIdealStruct148) (b : WittSubspaceNs1172) : IsComplexAnalyticExistsPred44 := core_arithmetic_eq_lem_4658 G.f.val_fld_574 G.f.val_fld_4024 F.val_fld_346 F.val_fld_1226 h b
theorem core_arithmetic_eq_lem_22264 (G : PolynomialRingsStruct232) (F : coreArithmeticDef_1042) (h : MvpolyPolyIdealStruct148) (b : WittSubspaceNs1172) : IsTensorLiouvilleMemPred4 :=
  matrix_linear_prop_lem_778 G.f.val_fld_574 G.f.val_fld_4024 G.f.val_fld_4196 G.f.val_fld_2752 G.f.val_fld_6048 G.polynomial_rings_eq_lem_2960
    (MatrixLinearNs1854.T.matrix_linear_eq_lem_266 G.f.val_fld_574 G.f.val_fld_5222 G.f.val_fld_4196 G.f.val_fld_1194 G.f.val_fld_1554 G.f.val_fld_2752 G.f.val_fld_6634) G.conj F.val_fld_388 F.val_fld_346 F.val_fld_1226 F.val_fld_5166 F.val_fld_3830 F.val_fld_1450 F.val_fld_4914
    h b (core_arithmetic_eq_lem_24388 G F h b) (core_arithmetic_eq_lem_3718 G F h b) (core_arithmetic_eq_lem_17038 G F b)
theorem core_arithmetic_eq_lem_10682 (G : PolynomialRingsStruct232) (F : coreArithmeticDef_1042) (h : MvpolyPolyIdealStruct148) (b : WittSubspaceNs1172) : IsComplexAnalyticExistsPred40 := poly_analytic_eq_lem G.f.val_fld_574 b (core_arithmetic_eq_lem_24388 G F h b)
end OptimalSubvarieties.G
