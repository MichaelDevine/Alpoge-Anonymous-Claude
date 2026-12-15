import Proofs.CoreArithmetic.CoreArithmeticNs186AbelianHeights4
import Proofs.ComplexAnalytic.TorusFourierNs12ArtinGaloisLe
import Proofs.MatrixLinear.CoreArithmeticNs1252MatrixLinearExists
import Proofs.ComplexAnalytic.ComplexAnalyticNs172MatrixLinearNs1452
import Proofs.CoreArithmetic.MatrixLinearNs1050MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs1412SumProdEq
import Proofs.CoreArithmetic.CoreArithmeticNs634MatrixSumEq
import Proofs.PolynomialRings.PolynomialRingsNs1358MatrixDetSum
import Proofs.PolynomialRings.PolynomialRingsNs2016PolynomialRingsEq
import Proofs.MatrixLinear.PolynomialRingsNs2342DetLe16
import Proofs.MatrixLinear.MatrixLinearNs2458MvpolyPolySupp
import Proofs.PolynomialRings.ArtinGaloisNs1958NormSumEq
import Proofs.CoreArithmetic.PolynomialRingsNs1194AbsPred12
import Proofs.ArtinGalois.MatrixLinearNs352CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs186Abs12

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs186
open CoreArithmeticNs2088 PolynomialRingsNs1194
variable (o : SchemesCurvesNs36)
include o
theorem matrix_linear_exists_lem_1406 : AbsStruct106 := PolynomialRingsNs2342.matrix_linear_exists_lem_1406 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o)
theorem mid : IsComplexAnalyticExistsPred62 := PolynomialRingsNs2342.mid (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_4616 o) (core_arithmetic_eq_lem_17994 o)
theorem core_arithmetic_eq_lem_21458 : IsAbsExistsPred346 := MatrixLinearNs2458.core_arithmetic_eq_lem_21458 (core_arithmetic_eq_lem_4558 o) (matrix_linear_exists_lem_1406 o) (mid o)
theorem top : PolynomialRingsNs120.IsMatrixLinearEqPred862 :=
  have k := MatrixLinearNs1050.linear_recurrence_eq_lem_486 (core_arithmetic_eq_lem_20232 o) (core_arithmetic_eq_lem_2328 o)
  PolynomialRingsNs120.PolynomialRingsNs2016.top (core_arithmetic_eq_lem_21152 o) abelianHeightsDef_4 CoreArithmeticNs1398.submodule_mem_lem_284
    (TorusFourierNs12.lift (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_8142 o) (core_arithmetic_eq_lem_1102 o) fun D => ⟨(core_arithmetic_eq_lem_2328 o D).2.2.1, (core_arithmetic_eq_lem_2328 o D).1⟩) CoreArithmeticNs1252.threeSiteGhzOrWittVar
    (ComplexAnalyticNs172.matrix_linear_not_lem ⟨core_arithmetic_eq_lem_21966 o, core_arithmetic_eq_lem_8152 o, PureShimura.N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762, core_arithmetic_eq_lem_21152 o⟩)
    (CoreArithmeticNs634.abelian_heights_le_lem_94 k MatrixLinearNs1050.idealDef_4 (MatrixLinearNs1050.log_height_finrank_le_lem k (core_arithmetic_eq_lem_21458 o)) (MatrixLinearNs1412.combinatorics_graph_exists_lem_2 (core_arithmetic_eq_lem_21458 o) k MatrixLinearNs1050.idealDef_4)) core_arithmetic_eq_lem_24680 artin_galois_exists_lem_220
    (PolynomialRingsNs1358.polynomial_rings_mem_lem_350 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_17930 o) MatrixLinearNs1412.sum_prod_eq_lem_184)
theorem core_arithmetic_eq_lem_2030 (a : IsPolynomialRingsLePred46) : ExplicitConstantsForm := Nonempty.elim (core_arithmetic_eq_lem_7308 o) fun S =>
  F.MatrixLinearNs352.artin_galois_exists_lem_574 (F.CoreArithmeticNs186.coreArithmeticDef_62 o) (F.CoreArithmeticNs186.matrix_linear_exists_lem o) (F.PolynomialRingsNs632.artin_galois_eq_lem_3436 (core_arithmetic_eq_lem_24960 o) (F.CoreArithmeticNs186.absDef_12 o)) (F.CoreArithmeticNs186.finrankDef_12 o) ⟨S, F.CoreArithmeticNs186.artinGaloisDef_132 o S⟩
    (PolynomialRingsNs1194.polynomial_rings_eq_lem_6120 (top o) MatrixLinearNs248.mvpoly_poly_norm_exists_lem_22 a (core_arithmetic_eq_lem_21458 o) (MatrixLinearNs2458.polynomial_rings_exists_lem_738 (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_16498 o)
      (core_arithmetic_eq_lem_5844 o) (core_arithmetic_eq_lem_16222 o) (core_arithmetic_eq_lem_16704 o) (core_arithmetic_eq_lem_11280 o) (core_arithmetic_eq_lem_19102 o)
      (core_arithmetic_eq_lem_21458 o)) (F.CoreArithmeticNs186.linear_recurrence_eq_of_computable_lem o) (core_arithmetic_eq_lem_1330 o))
end PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs186
