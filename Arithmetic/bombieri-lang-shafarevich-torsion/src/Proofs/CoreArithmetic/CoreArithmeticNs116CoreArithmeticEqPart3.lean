import Proofs.ComplexAnalytic.ComplexAnalyticNs120CoeffEq328
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs600CoeffNormNe
import Proofs.CoreArithmetic.CoreArithmeticNs2328NormProdLe
import Proofs.CoreArithmetic.CoreArithmeticNs1938CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticBasicNsBasicPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNormsNs2NormsCoeffEq864
import Proofs.CoreArithmetic.CoreArithmeticNs1136DegNe
import Proofs.MatrixLinear.MatrixLinearNs2694LinIndepFinrank
import Proofs.CombinatoricsGraph.ConvexMeasureNs28WittPolyCoeff
import Proofs.TensorLiouville.TensorLiouvilleNs196TensorLiouville170
import Proofs.TensorLiouville.TensorLiouvilleJoinNsJoinTendstoEq416
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs510AbsSumNe
import Proofs.LinearRecurrence.LinearRecurrenceNs42TensorLiouville40
import Proofs.TensorLiouville.TensorLiouvilleNs116TensorLiouville176
import Proofs.TensorLiouville.FTensorLiouvilleEq
import Proofs.PolynomialRings.PolynomialRingsNs598PolynomialRings562
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs112PolyDegSum
import Proofs.MatrixLinear.MatrixLinearNs2688TendstoCont2
import Proofs.MatrixLinear.MatrixLinearNs2796MatrixLinearNs2072
import Proofs.MatrixLinear.MatrixLinearNs2594MatrixLinearMatrix
import Proofs.PolynomialRings.PolynomialRingsNs814PolynomialRingsEventually
import Proofs.MatrixLinear.MatrixLinearFrameNs4FrameSumEq1742
import Proofs.TensorLiouville.TensorLiouvilleNs40TensorLiouvilleEq
import Proofs.MatrixLinear.MatrixLinearNs1054SumEq1630
import Proofs.ComplexAnalytic.ComplexAnalyticNs150LinearRecurrence114
import Proofs.TensorLiouville.TensorLiouvilleDerivNsDerivTensorLiouville190

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.CoreArithmeticNs116

theorem core_arithmetic_eq_lem_13946 : TensorLiouvilleNs66.F.IsTendstoInjExistsPred := by
  have val_fld_70 := TensorLiouvilleNs66.B.CombinatoricsGraphNs600.coeff_eq_lem_892
  have val_fld_2510 := TensorLiouvilleNs66.B.CombinatoricsGraphNs600.coeff_norm_sum_le_lem
  have val_fld_6240 := TensorLiouvilleNs66.B.CombinatoricsGraphNs600.combinatorics_graph_eq_lem_1136
  have complex_analytic_eq_lem_526 := TensorLiouvilleNs66.B.CombinatoricsGraphNs600.coeff_norm_eq_lem_10
  have h_eq_hyp_5766 := TensorLiouvilleNs66.B.CombinatoricsGraphNs600.combinatorics_graph_lt_lem_244
  have h_eq_hyp_4788 := TensorLiouvilleNs66.B.CombinatoricsGraphNs600.combinatorics_graph_eq_lem_4834
  have h_eq_hyp_1188 := TensorLiouvilleNs66.B.CombinatoricsGraphNs600.tendsto_eq_lem_338
  have val_fld_4210 := TensorLiouvilleNs66.B.CoreArithmeticNs2328.coeff_norm_prod_exists_lem
  have val_fld_5112 := TensorLiouvilleNs66.B.CoreArithmeticNs2328.core_arithmetic_eq_lem_16516
  have h_eq_hyp_238 := TensorLiouvilleNs66.B.CoreArithmeticNs2328.supp_coeff_norm_subset_lem
  have h_eq_hyp_5428 := TensorLiouvilleNs66.B.CoreArithmeticNs1938.core_arithmetic_eq_lem_18498
  have polynomial_rings_exists_lem_690 := TensorLiouvilleNs66.B.CoreArithmeticBasicNs.core_arithmetic_eq_lem_12466
  have h_eq_hyp_9482 := TensorLiouvilleNs66.B.CoreArithmeticBasicNs.core_arithmetic_eq_lem_15874
  have h_eq_hyp_1046 := TensorLiouvilleNs66.B.CoreArithmeticBasicNs.core_arithmetic_eq_lem_23018
  have h_eq_hyp_4168 := TensorLiouvilleNs66.B.MatrixLinearNormsNs2.matrix_linear_eq_lem_8612 val_fld_70 val_fld_2510 val_fld_6240 polynomial_rings_exists_lem_690
  have h_eq_hyp_3884 := TensorLiouvilleNs66.B.MatrixLinearNormsNs2.matrix_linear_eq_lem_4264 val_fld_70 val_fld_2510 val_fld_6240 polynomial_rings_exists_lem_690
  have val_fld_2352 := TensorLiouvilleNs66.B.MatrixLinearNormsNs2.matrix_linear_eq_lem_4220 val_fld_70 val_fld_2510 val_fld_6240 val_fld_5112 h_eq_hyp_4168 h_eq_hyp_3884
  have h_eq_hyp_6982 := TensorLiouvilleNs66.B.core_arithmetic_eq_lem_10384
  have h_eq_hyp_1708 := TensorLiouvilleNs66.B.MatrixLinearNs2694.det_eq_zero_lem_26
  have polynomialRingsDef_124 := TensorLiouvilleNs66.B.ConvexMeasureNs28.combinatorics_graph_eq_lem_2632
  obtain ⟨deg_eventually_lem, MvpolyPolyStruct26, sumDef_528, h_step_hyp_30458, -⟩ := TensorLiouvilleNs66.B.matrix_linear_eq_lem_704 val_fld_70 val_fld_2510 val_fld_6240 complex_analytic_eq_lem_526 h_eq_hyp_5766 h_eq_hyp_4788 h_eq_hyp_1188 val_fld_4210 val_fld_5112 h_eq_hyp_238 h_eq_hyp_5428
    polynomial_rings_exists_lem_690 h_eq_hyp_9482 h_eq_hyp_1046 h_eq_hyp_4168 h_eq_hyp_3884 val_fld_2352 h_eq_hyp_6982 h_eq_hyp_1708 polynomialRingsDef_124
  have h_step_hyp_25928 : TensorLiouvilleNs66.F.IsComplexAnalyticEqPred250 := ⟨deg_eventually_lem, MvpolyPolyStruct26, sumDef_528, h_step_hyp_30458⟩
  have pf := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_214
  have pc := TensorLiouvilleNs66.F.TensorLiouvilleNs196.card_exists_lem_110
  have h_eq_hyp_1910 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_488
  have h_eq_hyp_6886 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_364
  have h_eq_hyp_160 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_308
  have h_eq_hyp_9110 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_890
  have h_eq_hyp_7490 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eventually_lem_16
  have h_eq_hyp_7276 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_588
  have h_eq_hyp_570 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_438
  have h_eq_hyp_3732 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_124
  have h_eq_hyp_7760 := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_596
  have h_eq_hyp_7322 := TensorLiouvilleNs66.F.TensorLiouvilleJoinNs.norm_eventually_lem_24
  have h_eq_hyp_2264 := TensorLiouvilleNs66.F.TensorLiouvilleJoinNs.tendsto_eq_lem_418
  have h_eq_hyp_8260 := TensorLiouvilleNs66.F.TensorLiouvilleJoinNs.tensor_liouville_eventually_lem_78
  have h_eq_hyp_46 := TensorLiouvilleNs66.F.TensorLiouvilleJoinNs.tensor_liouville_eq_lem_744
  have h_eq_hyp_5136 := TensorLiouvilleNs66.F.TensorLiouvilleJoinNs.tensor_liouville_eq_lem_406
  have h_eq_hyp_1878 := TensorLiouvilleNs66.F.complex_analytic_eq_lem_748
  have f2 := TensorLiouvilleNs66.F.mvpoly_poly_surj_iff_lem
  have h_eq_hyp_1266 := TensorLiouvilleNs66.F.LinearRecurrenceNs42.linear_recurrence_eq_lem_984 deg_eventually_lem
  have h_eq_hyp_2078 := TensorLiouvilleNs66.F.LinearRecurrenceNs42.linear_recurrence_eq_lem_354 deg_eventually_lem
  have norm : TensorLiouvilleNs66.F.IsMatrixLinearIffPred134 := TensorLiouvilleNs66.F.combinatorics_graph_eq_lem_2002 f2 h_eq_hyp_1910 h_eq_hyp_7490 h_eq_hyp_7760 pf
  have val_fld_2226 := TensorLiouvilleNs66.F.TensorLiouvilleNs116.tensor_liouville_eq_lem_530 f2 h_eq_hyp_1266 h_eq_hyp_2078 norm h_step_hyp_25928
  have ga := TensorLiouvilleNs66.F.tensor_liouville_eq_lem_658
  have gb := TensorLiouvilleNs66.F.tensor_liouville_eq_lem_226
  have sqrtNormIntegralDef := TensorLiouvilleNs66.F.PolynomialRingsNs598.polynomial_rings_eq_lem_4340 h_eq_hyp_1266
  have h_eq_hyp_7364 := TensorLiouvilleNs66.F.CombinatoricsGraphNs112.IsArtinGaloisEqPred1888 h_eq_hyp_2078
  have h_eq_hyp_3890 := TensorLiouvilleNs66.F.CombinatoricsGraphNs112.combinatorics_graph_eq_lem_1598 h_eq_hyp_2078
  have tower := TensorLiouvilleNs66.F.matrix_linear_eq_lem_704 h_step_hyp_25928 pf pc h_eq_hyp_1910 h_eq_hyp_6886 h_eq_hyp_160 h_eq_hyp_9110 h_eq_hyp_7490 h_eq_hyp_7276 h_eq_hyp_570 h_eq_hyp_3732
    h_eq_hyp_7322 h_eq_hyp_2264 h_eq_hyp_8260 h_eq_hyp_46 h_eq_hyp_5136 h_eq_hyp_1878 val_fld_2226 ga gb sqrtNormIntegralDef h_eq_hyp_7364 h_eq_hyp_3890
  exact tower

end TensorLiouvilleNs66.CoreArithmeticNs116
