import Proofs.MatrixLinear.CMatrixLinear412
import Proofs.MatrixLinear.CDegAbsEq

set_option autoImplicit false
namespace OptimalSubvarieties.C

theorem core_arithmetic_prop_of_matrix_lem (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (good : IsAbelianHeightsLtPred4) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (val_lt_lem_128 : IsTensorLiouvilleMemPred4) (gc : IsComplexAnalyticExistsPred40) :
    IsDiffOnDiffNormExistsPred ∧ IsAbsMemPred40 ∧ CoreArithmeticNs2082 ∧ ArtinGaloisStruct8 ∧ IsTensorLiouvilleMemPred10 ∧ IsMatrixEventuallyPred2 ∧ AbsStruct78 ∧ IsFinrankLePred20 ∧ IsMvpolyPolyAbsExistsPred10 :=
  have mvpolyPolyIdealDef_142 := matrix_linear_eq_lem_1136 G l k mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 val_lt_lem_128 gc
  have artin_galois_eq_lem_5126 := core_arithmetic_eq_lem_13912 G l k mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 mvpolyPolyIdealDef_142
  have cl := mvpoly_poly_mem_lem_44 G l k mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 mvpolyPolyIdealDef_142 artin_galois_eq_lem_5126
  have core_arithmetic_eq_lem_23704 := matrix_linear_eq_lem_5204 G l k mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 artin_galois_eq_lem_5126
  ⟨mvpolyPolyIdealDef_142, artin_galois_eq_lem_5126, cl, polynomial_rings_eq_lem_3536 G l coreArithmeticDef_2492 cl, matrix_linear_eq_lem_13210 G l mvpoly_poly_eq_lem_1986 good coreArithmeticDef_2492 cl, matrix_linear_eq_lem_2972 l mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492, core_arithmetic_eq_lem_23704,
    matrix_linear_eq_lem_8392 G l mvpoly_poly_eq_lem_1986 good coreArithmeticDef_2492 val_lt_lem_128 gc artin_galois_eq_lem_5126 cl core_arithmetic_eq_lem_23704, matrix_linear_eq_lem_12682 G l mvpoly_poly_eq_lem_1986 good coreArithmeticDef_2492 gc cl⟩

end OptimalSubvarieties.C
