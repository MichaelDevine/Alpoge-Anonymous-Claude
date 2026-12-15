import Proofs.MatrixLinear.MatrixLinearNs1342MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1342AbsMem166
import Proofs.LinearRecurrence.MatrixLinearNs1342SubmoduleProdExists
import Proofs.CoreArithmetic.TCoreArithmeticEqPart3
import Proofs.ArtinGalois.AArtinGaloisExists
import Proofs.ArtinGalois.ACoreArithmeticEq
import Proofs.MatrixLinear.SMatrixLinearMem
import Proofs.MatrixLinear.SMatrixLinear158
import Proofs.MatrixLinear.SMatrixLinearExists
import Proofs.MatrixLinear.SCardLt42
import Proofs.MatrixLinear.SCoreArithmeticExists
import Proofs.ArtinGalois.APolynomialRingsEq

namespace PureShimura.MatrixLinearNs1342
theorem core_arithmetic_eq_lem_18830 (a : MatrixLinearNs2372.F.IsAbsExistsPred170) : IsSumExistsPred122 := matrix_linear_eq_lem_5930 PureShimura.LT.A.move PureShimura.MatrixLinearNs1342.T.mvpoly_poly_nat_deg_le_lem convex_measure_le_lem_54 IsAbsExistsPred256 IsSuppAbsLePred (S.polynomial_rings_exists_lem_154 convex_measure_le_lem_54) (LT.A.core_arithmetic_prop_lem_2 a) (LT.A.core_arithmetic_prop_lem_12 a)
  (S.matrix_linear_eq_lem_11710 (LT.A.cen a) (LT.A.core_arithmetic_prop_lem_2 a)) S.core_arithmetic_prop_lem_290 S.gen S.threeSiteGhzOrWittVar
theorem core_arithmetic_eq_lem_18136 (a : MatrixLinearNs2372.F.IsAbsExistsPred170) : CoreArithmeticNs3740.IsMatrixLinearExistsPred224 := absDef_2 (core_arithmetic_eq_lem_18830 a)
end PureShimura.MatrixLinearNs1342
