import Proofs.CoreArithmetic.CoreArithmeticNs3994TensorLiouville6
import Proofs.PolynomialRings.HPolynomialRingsEqPart3
import Proofs.CoreArithmetic.AbelianHeightsNs516DerivNormIntegral
import Proofs.CombinatoricsGraph.MatrixLinearNs1050PolynomialRings952

set_option autoImplicit false
namespace CoreArithmeticNs3994
open PureShimuraBounds PureShimuraBounds.J CoreArithmeticNs2088
theorem matrixDef_584 (h : ZetaLSeriesNs22.CoreArithmeticNs2660) : Heights :=
  have o := core_arithmetic_eq_lem_15082 h
  Q.H.matrixDef_584 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_18500 o) (deriv_norm_integral_le_lem o) (core_arithmetic_eq_lem_14176 o) (core_arithmetic_eq_lem_58 h)
theorem prime_exists_lem (h : ZetaLSeriesNs22.CoreArithmeticNs2660) : WittSubspaceNs138 :=
  have o := core_arithmetic_eq_lem_15082 h
  tensorLiouvilleDef_6 h fun F k => AbelianHeightsNs516.core_arithmetic_prop_lem_3244 o (AbelianHeightsNs516.MatrixLinearNs1050.polynomial_rings_prop_lem_952 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_18500 o) (core_arithmetic_eq_lem_22304 o) (deriv_norm_integral_le_lem o) (AbelianHeightsNs516.norm_sum_eq_lem_28 o)) F (k 0 (by decide)).1.matrixLinearDef_1292.1
    (core_arithmetic_le_lem_3670 F ▸ (k 3 (by decide)).2.1) (core_arithmetic_le_lem_3792 F ▸ (k 4 (by decide)).2.1) (core_arithmetic_le_lem_3792 F ▸ (k 4 (by decide)).1)
end CoreArithmeticNs3994
