import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.CoreArithmetic.PCount2
import Proofs.CoreArithmetic.FinitelyGeneratedOfDegreTendstoNormEventually

set_option autoImplicit false
namespace PureShimura.CombinatoricsGraphNs1064.P
variable (cn : IsDiffAbsExistsPred) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (hc : Lie.IsFinrankClosedConvexExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (lv : F.CanonicalHeights)
include cn ch artinGaloisDef_260 hc matrix_linear_le_lem_368 lv
theorem core_arithmetic_eq_lem_13766 : MatrixLinearNs1270 := mvpoly_poly_card_ne_zero_lem_12 ⟨cn, ch, artinGaloisDef_260, hc, matrix_linear_le_lem_368, lv⟩
theorem core_arithmetic_eq_lem_6330 : FinitelyGeneratedOfDegree.IsTendstoNormEventuallyPred := tendsto_norm_eventually_lem ⟨cn, ch, artinGaloisDef_260, hc, matrix_linear_le_lem_368, lv⟩
theorem core_arithmetic_eq_lem_5556 : IsDetEventuallyPred := combinatorics_graph_eq_lem_4636 ⟨cn, ch, artinGaloisDef_260, hc, matrix_linear_le_lem_368, lv⟩
end PureShimura.CombinatoricsGraphNs1064.P
