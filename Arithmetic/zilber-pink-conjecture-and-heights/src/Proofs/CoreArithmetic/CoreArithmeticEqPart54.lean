import Proofs.ArtinGalois.MatrixLinearNs44MatrixLinearEq
import Proofs.CoreArithmetic.PolynomialRingsNs1214ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2796LinearRecurrenceLe

theorem PureShimura.MatrixLinearNs44.core_arithmetic_eq_lem_24812 (v : PureShimura.MatrixLinearNs44.ConvexMeasureNs1330) (cn : PureShimura.CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_det_prod_eq_lem_42 : PureShimura.H.IsExpNormExistsPred26) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540) (s : Nonempty PureShimura.WittSubspaceNs1120) : PureShimura.WittSubspaceNs60 :=
  PureShimura.MatrixLinearNs44.nat_deg_ne_zero_of_coeff_lem v (PureShimura.MatrixLinearNs44.PolynomialRingsNs1214.convex_measure_eq_lem_2560 v.lv v.fr v.ho) (PureShimura.MatrixLinearNs44.CoreArithmeticNs2796.linear_recurrence_le_lem v cn matrix_det_prod_eq_lem_42 matrix_linear_eq_lem_12148 s)
