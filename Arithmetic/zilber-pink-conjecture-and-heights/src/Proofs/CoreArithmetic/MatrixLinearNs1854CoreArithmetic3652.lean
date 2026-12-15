import Proofs.CoreArithmetic.MatrixLinearNs1854MatrixLinearNs2264
import Proofs.MatrixLinear.MatrixLinearNs790MatrixLinearEq
import Proofs.MatrixLinear.TSurjEq
import Proofs.MatrixLinear.TZmodZmod
import Proofs.MatrixLinear.TMatrix710
import Proofs.MatrixLinear.TMatrixLinearEq
import Proofs.MatrixLinear.TCount2
import Proofs.MatrixLinear.TStatementTypeBridge
import Proofs.MatrixLinear.ZSumZmodEq
import Proofs.CoreArithmetic.MatrixLinearNs790TensorLiouvilleEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs790DiffProdMem
import Proofs.CoreArithmetic.MatrixLinearNs790ExpNormEq
import Proofs.MatrixLinear.MatrixLinearNs790MatrixLinear720
import Proofs.ComplexAnalytic.MatrixLinearNs790ComplexAnalyticEq
import Proofs.CoreArithmetic.MatrixLinearNs790TowerCardAbsExists
import Proofs.MatrixLinear.MatrixLinearNs790LinIndepAbs
import Proofs.TensorLiouville.MatrixLinearNs790EuclidEq8
import Proofs.ArtinGalois.MatrixLinearNs790NormGaloisProd
import Proofs.MatrixLinear.MatrixLinearNs790DetNormLe
import Proofs.CoreArithmetic.MatrixLinearNs790CoreArithmeticEqPart3
import Proofs.PolynomialRings.MatrixLinearNs790PolynomialRingsEq
import Proofs.CoreArithmetic.MatrixLinearNs790TensorLiouvilleEq
import Proofs.ArtinGalois.MatrixLinearNs790BasicTensorLiouvilleEq
import Proofs.MatrixLinear.MatrixLinearNs790CardExists42
import Proofs.ArtinGalois.MatrixLinearNs790ArtinGaloisEq
import Proofs.CoreArithmetic.MatrixLinearNs790LogLe944Part2
import Proofs.MatrixLinear.MatrixLinearNs790Submodule64
import Proofs.MatrixLinear.MatrixLinearNs790TensorLiouvilleEq
import Proofs.CoreArithmetic.MatrixLinearNs790CoreArithmeticEq
import Proofs.CombinatoricsGraph.MatrixLinearNs1854CombinatoricsGraphEq
import Proofs.CombinatoricsGraph.DCombinatoricsGraphEq
import Proofs.CombinatoricsGraph.MatrixLinearNs790CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs790CardAbsLe
import Proofs.MatrixLinear.MatrixLinearNs790MatrixLinearNs98
import Proofs.PolynomialRings.MatrixLinearNs790PolynomialRingsEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExistsPart2

set_option autoImplicit false
namespace MatrixLinearNs2372.MatrixLinearNs1854

theorem core_arithmetic_prop_lem_3652 : MatrixLinearNs2264 where
  hA1 := MatrixLinearNs790.matrix_linear_le_lem_136
  hA2 := MatrixLinearNs790.core_arithmetic_le_lem_1154
  val_fld_2980 := MatrixLinearNs790.norm_exists_lem_150
  val_fld_5760 := MatrixLinearNs790.convex_measure_eq_zero_lem_822
  val_fld_918 := MatrixLinearNs790.submodule_eq_lem_282
  hB1 := MatrixLinearNs790.core_arithmetic_le_lem_3112
  val_fld_2436 := MatrixLinearNs790.matrix_linear_eq_lem_9426
  val_fld_5392 := MatrixLinearNs790.euclid_eq_lem_8
  val_fld_3474 := MatrixLinearNs790.core_arithmetic_eq_lem_12466
  val_fld_2448 := MatrixLinearNs790.matrix_linear_eq_lem_3074
  val_fld_5594 := MatrixLinearNs790.polynomial_rings_eq_lem_1542
  val_fld_5610 := MatrixLinearNs790.polynomial_rings_eq_lem_3572
  val_fld_4204 := MatrixLinearNs790.IsComplexAnalyticEqPred178
  val_fld_6038 := MatrixLinearNs790.IsComplexAnalyticEqPred190
  val_fld_5548 := MatrixLinearNs790.matrix_linear_eq_lem_5544
  val_fld_1540 := MatrixLinearNs790.matrix_linear_mem_lem_802
  val_fld_1626 := MatrixLinearNs790.core_arithmetic_eq_lem_9286
  val_fld_4990 := MatrixLinearNs790.matrix_linear_eq_lem_5062
  val_fld_3622 := MatrixLinearNs790.matrix_linear_eq_lem_13562
  val_fld_4946 := MatrixLinearNs790.core_arithmetic_eq_lem_2088
  hD0 _ := MatrixLinearNs790.convex_measure_eq_zero_lem_18
  val_fld_3162 := MatrixLinearNs790.D.combinatorics_graph_eq_lem_46
  val_fld_802 := MatrixLinearNs790.combinatorics_graph_eq_lem_3330
  hR1 := MatrixLinearNs790.matrixDef_4
  val_fld_588 := MatrixLinearNs790.Z.matrix_linear_mem_lem_1776
  hZ2 := MatrixLinearNs790.Z.matrix_linear_ne_zero_lem_38
  hK0 _ := MatrixLinearNs790.linear_recurrence_eq_lem_476
  val_fld_5034 := MatrixLinearNs790.matrix_linear_eq_lem_4310
  val_fld_2826 := MatrixLinearNs790.abelian_heights_eq_lem_14
  val_fld_1674 _ _ := MatrixLinearNs790.e2
  val_fld_2138 := MatrixLinearNs790.matrix_linear_eq_lem_9940
  val_fld_2596 := MatrixLinearNs790.matrix_linear_eq_lem_662
  val_fld_3886 := MatrixLinearNs790.matrix_linear_eq_lem_8308
  hF0 := MatrixLinearNs790.linear_recurrence_eq_lem_96
  val_fld_1424 := MatrixLinearNs790.linear_recurrence_eq_lem_6
  val_fld_2760 := MatrixLinearNs790.linear_recurrence_eq_lem_10
  hD1 := convexMeasureDef_34
  val_fld_3866 := abs_lt_lem_182
  val_fld_5152 := deriv_eq_lem_18
  val_fld_2938 := sum_eq_lem_26
  val_fld_4718 := coreArithmeticDef_14
  val_fld_4290 := coreArithmeticDef_2204
  val_fld_2790 := artin_galois_eq_lem_10278
  val_fld_3692 := artin_galois_eq_lem_1364
  val_fld_5570 := artin_galois_eq_lem_4184
  val_fld_5206 := finrank_eq_lem_10
  val_fld_4214 := T.matrix_linear_eq_lem_266
  val_fld_650 := T.matrix_linear_eq_lem_11610
  val_fld_5822 := T.lin_indep_iff_of_mvpoly_poly_lem
  hK1 := T.linear_recurrence_eq_lem_486
  val_fld_6406 := T.matrix_linear_iff_of_mvpoly_poly_lem_2
  val_fld_6008 := T.matrix_linear_prop_lem_494
  val_fld_3382 := T.matrix_linear_eq_lem_8186
  val_fld_5644 := T.matrix_linear_le_lem_2088
  val_fld_1524 := T.matrix_linear_lt_lem_352
  val_fld_5458 := T.matrix_linear_eq_lem_12402
  val_fld_1694 := T.matrix_linear_prop_lem_1706
  val_fld_2930 := matrix_linear_eq_lem_12988
  val_fld_3008 := matrix_linear_eq_lem_5450
  hCX := finrank_exists_lem_66

theorem core_arithmetic_eq_lem_22472 (f : Frame) : IsPolynomialRingsEqPred ∧ IsPolynomialRingsEqPred1576 ∧ (ComplexAnalyticNs108 → IsArtinGaloisEqPred1432) := core_arithmetic_eq_lem_224 core_arithmetic_prop_lem_3652 f

theorem core_arithmetic_eq_lem_7254 : MatrixLinearNs790.FinrankSubmoduleMatrixStruct6 := core_arithmetic_prop_lem_3652.val_fld_4946 core_arithmetic_prop_lem_3652.hA1 (core_arithmetic_prop_lem_3652.val_fld_1540 core_arithmetic_prop_lem_3652.hA1 (core_arithmetic_prop_lem_3652.val_fld_2980 core_arithmetic_prop_lem_3652.hA2)
  (core_arithmetic_prop_lem_3652.val_fld_2448 core_arithmetic_prop_lem_3652.hB1 core_arithmetic_prop_lem_3652.val_fld_2436 core_arithmetic_prop_lem_3652.val_fld_5392 core_arithmetic_prop_lem_3652.val_fld_3474) core_arithmetic_prop_lem_3652.val_fld_5610 (core_arithmetic_prop_lem_3652.val_fld_4204 core_arithmetic_prop_lem_3652.hA1)
  (core_arithmetic_prop_lem_3652.val_fld_6038 core_arithmetic_prop_lem_3652.val_fld_5594 (core_arithmetic_prop_lem_3652.val_fld_4204 core_arithmetic_prop_lem_3652.hA1)) core_arithmetic_prop_lem_3652.val_fld_5548) core_arithmetic_prop_lem_3652.val_fld_1626
  (core_arithmetic_prop_lem_3652.val_fld_4990 core_arithmetic_prop_lem_3652.hA1 (core_arithmetic_prop_lem_3652.val_fld_918 core_arithmetic_prop_lem_3652.val_fld_5760)) (core_arithmetic_prop_lem_3652.val_fld_3622 core_arithmetic_prop_lem_3652.hA1)

end MatrixLinearNs2372.MatrixLinearNs1854
