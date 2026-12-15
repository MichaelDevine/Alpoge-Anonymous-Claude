import Proofs.ArtinGalois.XAbelianHeightsNs490
import Proofs.CombinatoricsGraph.YSumProdLe
import Proofs.ArtinGalois.YMatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticNs1206DiffCont2
import Proofs.PolynomialRings.SchemesCurvesNs650DetEqMatrix

set_option autoImplicit false
namespace PureShimura.PolynomialRingsNs1568.H.X

theorem core_arithmetic_eq_lem_1464 (fr : IsMvpolyPolyFinrankIffPred2) (IsMvpolyPolyCoeffNeZeroPred : IsMvpolyPolyEqPred132) (tendstoDef_18 : IsPolynomialRingsEqPred762) : IsPolynomialRingsEqPred254 := fun bs polynomial_rings_prop_lem_342 pr deriv_norm_integral_le_lem_2 derivDef_58 sc IsDerivExistsPred14 absDef_436 tb separable_eq_lem_16 ld ch =>
  tendstoDef_18 polynomial_rings_prop_lem_342 IsDerivExistsPred14 (det_eq_lem_278 polynomial_rings_prop_lem_342 derivDef_58 (W.CombinatoricsGraphNs1096.abelian_heights_le_lem MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 separable_eq_lem_16 tb) (IsMvpolyPolyCoeffNeZeroPred polynomial_rings_prop_lem_342) (Y.convexMeasureDef_606 ld tb)
    (SchemesCurvesNs650.matrix_linear_eq_lem_10868 bs polynomial_rings_prop_lem_342 pr deriv_norm_integral_le_lem_2 absDef_436 ch (IsMvpolyPolyCoeffNeZeroPred polynomial_rings_prop_lem_342) (CoreArithmeticNs1206.sum_eq_of_diff_lem polynomial_rings_prop_lem_342 pr sc) (Y.matrixLinearDef_900 fr)))

end PureShimura.PolynomialRingsNs1568.H.X
