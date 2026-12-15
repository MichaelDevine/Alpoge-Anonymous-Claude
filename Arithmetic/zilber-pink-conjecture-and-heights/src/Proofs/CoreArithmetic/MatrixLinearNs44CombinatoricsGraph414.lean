import Proofs.CoreArithmetic.MatrixLinearNs44CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs44PolynomialRingsEq
import Proofs.PolynomialRings.CoreArithmeticNs2796ConvexMeasureEq
import Proofs.PolynomialRings.CoreArithmeticNs2084AbsSumLe
import Proofs.PolynomialRings.PolynomialRingsNs1214NormIntegralEq
import Proofs.CoreArithmetic.PolynomialRingsNs1214ConvexMeasureEq
import Proofs.MatrixLinear.PolynomialRingsNs1214PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2084PolynomialRingsNs1076
import Proofs.MatrixLinear.PolynomialRingsNs1214PolynomialRingsNs1928
import Proofs.PolynomialRings.CoreArithmeticNs2796FinrankLe280
import Proofs.CoreArithmetic.MatrixLinearNs44CoreArithmeticEq
import Proofs.CoreArithmetic.PolynomialRingsNs1214AbsExists212

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs44

theorem combinatoricsGraphDef_414 (v : ConvexMeasureNs1330) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (zp : ZilberPink) (artinGaloisDef_132 : ∃ S, IsArtinGaloisEqPred1432 S) : IsDiscrEqPred :=
  all v (CoreArithmeticNs2796.convex_measure_eq_lem_120 v.linear_recurrence_eq_lem_486 v.linear_recurrence_eq_lem_500 v.tensorKronecker) (CoreArithmeticNs2084.diff_on_diff_eq_lem_22 v.artinGaloisDef_260 v.a2 v.n1 v.tensorKronecker v.linear_recurrence_eq_lem_320 v.p2 v.core_arithmetic_ne_zero_lem_70 v.matrix_linear_eq_lem_10522) (CoreArithmeticNs2084.polynomial_rings_iff_lem_290 v.n1) (PolynomialRingsNs1214.norm_integral_eq_of_measurable_lem v.lv v.ho v.nu)
    (PolynomialRingsNs1214.convex_measure_eq_lem_2560 v.lv v.fr v.ho) PolynomialRingsNs1214.core_arithmetic_eq_lem_7616 (PolynomialRingsNs1214.card_le_lem_176 v.core_arithmetic_le_lem_6338 v.val_fld_3436 v.val_fld_3346 v.val_fld_5530 v.prod_mem_of_submodule_lem_12 v.matrix_linear_le_lem_2338) (CoreArithmeticNs2084.mvpolyPolySuppDef_10 v (AbelianHeightsNs16.matrix_linear_eq_lem_12474 v.lv ch v.ho v.nu))
    (CoreArithmeticNs2796.deg_ne_lem v) (core_arithmetic_eq_lem_14654 v.n1) (PolynomialRingsNs1214.core_arithmetic_eq_lem_13212 v (PolynomialRingsNs1214.convex_measure_eq_lem_2560 v.lv v.fr v.ho)) zp artinGaloisDef_132
theorem finiteness (v : ConvexMeasureNs1330) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (zp : ZilberPink) (artinGaloisDef_132 : ∃ S, IsArtinGaloisEqPred1432 S) : IsPolynomialRingsExistsPred12 := fun n L J Γ m a =>
  ⟨artinGaloisDef_132.elim fun _ => core_arithmetic_eq_lem_4336 (D := ⟨n, L, J, m⟩) v a (PolynomialRingsNs1214.norm_integral_eq_of_measurable_lem v.lv v.ho v.nu) (PolynomialRingsNs1214.convex_measure_eq_lem_2560 v.lv v.fr v.ho) PolynomialRingsNs1214.matrix_linear_eq_lem_12430,
    core_arithmetic_eq_lem_22174 (D := ⟨n, L, J, m⟩) v a (combinatoricsGraphDef_414 v ch zp artinGaloisDef_132 n L J Γ m a).2.2.2.1,
    matrix_linear_eq_lem_9666 v zp (polynomial_rings_prop_lem_952 (D := ⟨n, L, J, m⟩) v a)⟩

end PureShimura.MatrixLinearNs44
