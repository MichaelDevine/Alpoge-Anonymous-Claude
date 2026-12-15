import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixLinearEqPart11
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixLinearEqPart6
import Proofs.ComplexAnalytic.MatrixLinearNs1428Congr
import Proofs.ComplexAnalytic.MatrixLinearNs1428Field
import Proofs.CoreArithmetic.MatrixLinearNs1428Mono
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Core : Prop where
  u1 : PolynomialRingsNs994
  core_arithmetic_eq_lem_20322 : IsComplexAnalyticEqPred58
  mvpolyPolyDef_950 : ConvexMeasureNs1344
  core_arithmetic_eq_lem_9840 : CoreArithmeticNs820
  complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred224
  prop_fld_68 : core_arithmetic_eq_lem_11398
  prop_fld_1064 : IsComplexAnalyticEqPred50
  matrix_det_le_of_cont_lem : IsComplexAnalyticEqPred330
  hsum : IsMatrixExistsPred12
  core_arithmetic_le_lem_2092 : MatrixInjStruct
  linear_recurrence_eq_lem_486 : artin_galois_eq_lem_4496
  val_fld_560 : DiffDerivBijStruct
  linear_recurrence_eq_lem_500 : IsComplexAnalyticEqPred110
  val_fld_2502 : IsDiffOnDiffNormLePred8
  linear_recurrence_eq_lem_320 : artin_galois_prop_lem_3006
  c0 : CoreArithmeticNs100
  val_fld_2152 : DerivInjStruct
  val_fld_6290 : IsComplexAnalyticEqPred98
  val_fld_1714 : IsMvpolyPolyCompactEventuallyPred
  val_fld_1340 : IsComplexAnalyticEqPred8
  c1 : IsComplexAnalyticEqPred4
  val_fld_4472 : MvpolyPolyAbsStruct10
  val_fld_4870 : IsComplexAnalyticEqPred178
  core_arithmetic_eq_lem_7086 : IsComplexAnalyticEqPred190
  val_fld_3594 : IsComplexAnalyticEqPred226
  complex_analytic_eq_lem_944 : IsComplexAnalyticEqPred244
  analytic_eq_lem_38 : IsComplexAnalyticEqPred238
  val_fld_6520 : ContStruct10
  val_fld_6444 : convex_measure_eq_lem_3546
  val_fld_4228 : IsComplexAnalyticEqPred268
  val_fld_5036 : IsComplexAnalyticEqPred254
  val_fld_1522 : IsMvpolyPolyContEventuallyPred
  val_fld_236 : IsComplexAnalyticEqPred82
  val_fld_5704 : IsDiffOnDiffCompactExistsPred2
  val_fld_3308 : IsDiffOnDiffCompactExistsPred
  val_fld_2452 : IsComplexAnalyticIffPred10
  val_fld_6094 : IsComplexAnalyticMemPred20
  a3 : MatrixLinearNs2338
  val_fld_3018 : IsFinrankContSubmoduleMemPred
  val_fld_5562 : IsComplexAnalyticEqPred222
  polynomial_rings_le_lem_1056 : PolynomialRingsNs1828
  n0 : MatrixLinearNs996
  n1 : WittSubspaceWeightNs10
  val_fld_1828 : IsComplexAnalyticEqPred24
  val_fld_1404 : IsComplexAnalyticEqPred272
  val_fld_4862 : ComplexAnalyticStruct24
  val_fld_6506 : MvpolyPolyStruct14
  polynomial_rings_le_lem_1608 : IsComplexAnalyticEqPred170
  polynomial_rings_le_lem_1756 : IsComplexAnalyticEqPred294
  val_fld_2420 : IsComplexAnalyticEqPred258
  val_fld_6470 : IsComplexAnalyticEqPred280
  val_fld_2770 : IsComplexAnalyticEqPred100
  val_fld_6070 : IsComplexAnalyticEqPred18
  matrix_linear_eq_lem_4104 : constantZero
  val_fld_70 : IsMatrixLinearEqPred1404
  val_fld_2510 : IsMatrixLinearEqPred920
  val_fld_6240 : IsMatrixLinearEqPred410
  mvpoly_poly_eq_lem_1986 : IsMatrixLinearEqPred500
  polynomial_rings_eq_lem_4406 : IsMatrixLinearEqPred1596
  val_fld_4210 : IsComplexAnalyticEqPred262
  val_fld_5112 : SumStruct94
  t1 : IsComplexAnalyticEqPred260
  t2 : MatrixLinearNs352
  matrix_linear_le_lem_2088 : core_arithmetic_eq_lem_13350
structure ArtinGaloisNs80 : Prop where
  val_fld_114 : HasSumDerivExpStruct
  val_fld_3414 : IsComplexAnalyticEqPred182
  val_fld_3542 : IsComplexAnalyticEqPred188
  val_fld_2598 : AnalyticStruct2
  val_fld_78 : IsComplexAnalyticEqPred334
  val_fld_878 : IsComplexAnalyticEqPred174
  val_fld_3160 : IsComplexAnalyticLtPred
  val_fld_6122 : IsComplexAnalyticEqPred302
  val_fld_1732 : IsComplexAnalyticEqPred166
  val_fld_2680 : IsComplexAnalyticEqPred112
  val_fld_4528 : IsComplexAnalyticEqPred232
  abelian_heights_eq_lem_2914 : IsComplexAnalyticEqPred324
  log_sum_prod_exists_lem : IsCoreArithmeticEqPred1496
  full : IsComplexAnalyticEqPred186
  val_fld_1970 : IsComplexAnalyticEqPred72
  f1 : PolynomialRingsNs1186
  f2 : MatrixLinearNs1124
  linear_recurrence_eq_lem_228 : IsComplexAnalyticEqPred80
  linear_recurrence_eq_lem_360 : PolynomialRingsNs692
  linear_recurrence_iff_lem_14 : IsPolynomialRingsEqPred926

theorem Core.prod_eq_lem_2 (r : Core) : IsMatrixLinearNeZeroPred52 :=
  complex_analytic_prop_lem_64 r.u1 r.core_arithmetic_eq_lem_20322 r.mvpolyPolyDef_950 r.core_arithmetic_eq_lem_9840 r.complex_analytic_mem_lem_50 r.prop_fld_68 r.prop_fld_1064 r.matrix_det_le_of_cont_lem r.hsum r.core_arithmetic_le_lem_2092 r.linear_recurrence_eq_lem_486 r.val_fld_560 r.linear_recurrence_eq_lem_500 r.val_fld_2502 r.linear_recurrence_eq_lem_320 r.val_fld_4472 r.core_arithmetic_eq_lem_7086 r.val_fld_3594
    r.complex_analytic_eq_lem_944 r.analytic_eq_lem_38 r.val_fld_6520 r.val_fld_6444 r.val_fld_4228 r.val_fld_5036 r.val_fld_1522 r.val_fld_236 matrix_linear_eq_lem_9420 matrix_linear_eq_lem_4400 r.val_fld_5704 r.val_fld_3308 r.val_fld_2452 matrix_linear_eq_lem_7616
theorem Core.core_arithmetic_eq_lem_15440 (r : Core) : IsMatrixLinearEventuallyPred34 :=
  matrix_linear_prop_lem_842 r.prod_eq_lem_2 r.u1 r.core_arithmetic_eq_lem_20322 r.mvpolyPolyDef_950 r.core_arithmetic_eq_lem_9840 r.complex_analytic_mem_lem_50 r.prop_fld_68 r.c0 r.val_fld_2152 r.val_fld_6290 r.val_fld_1714 r.val_fld_1340 r.c1 r.val_fld_4870 r.val_fld_3594 r.val_fld_2452 r.val_fld_6094 r.a3
    r.val_fld_3018 r.val_fld_5562 r.n0 r.n1 r.val_fld_1828 r.val_fld_1404 r.val_fld_4862 r.val_fld_6506 r.polynomial_rings_le_lem_1608 r.polynomial_rings_le_lem_1756 r.val_fld_2420 r.val_fld_6470 r.val_fld_2770 r.val_fld_6070 r.matrix_linear_eq_lem_4104 r.val_fld_70 r.val_fld_2510 r.val_fld_6240 r.mvpoly_poly_eq_lem_1986
    r.polynomial_rings_eq_lem_4406 r.val_fld_4210 r.val_fld_5112 r.t1 r.t2 r.matrix_linear_le_lem_2088 matrix_linear_eq_lem_12918 matrix_linear_eq_lem_2130 matrix_linear_eq_lem_12706
theorem Core.matrix_linear_eq_zero_lem_1696 (r : Core) : IsMvpolyPolyLePred62 :=
  have prop_fld_68 := r.prop_fld_68 r.u1 r.mvpolyPolyDef_950 r.core_arithmetic_eq_lem_9840
  matrix_linear_eq_lem_8734 r.mvpolyPolyDef_950 prop_fld_68 (r.prop_fld_1064 r.u1 r.mvpolyPolyDef_950 prop_fld_68) (r.val_fld_236 prop_fld_68 (r.val_fld_3594 (r.complex_analytic_mem_lem_50 r.u1))) r.val_fld_6094 r.val_fld_3018 r.polynomial_rings_le_lem_1056

theorem matrix_linear_exists_lem_400 (r : Core) (s : ArtinGaloisNs80) (galois_mem_lem_4 : IsArtinGaloisMemPred24) (polynomial_rings_prop_lem_952 : IsMatrixLinearExistsPred50) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (a7 : PolynomialRingsNs2220) (loc : IsCompactNormExistsPred) (fill : MvpolyPolyIdealStruct116) :
    MatrixLinearNs2372.MatrixLinearNs1428 ∧ MatrixLinearNs2372.WittSubspaceNs26 :=
  have prop_fld_68 := r.prop_fld_68 r.u1 r.mvpolyPolyDef_950 r.core_arithmetic_eq_lem_9840
  have h_step_hyp_16924 := r.complex_analytic_mem_lem_50 r.u1
  have val_fld_6290 := r.val_fld_6290 r.c0 r.val_fld_2152
  have c := complex_analytic_prop_lem_32 galois_mem_lem_4 polynomial_rings_prop_lem_952 a2 a7 loc r.u1 r.mvpolyPolyDef_950 r.core_arithmetic_eq_lem_9840 h_step_hyp_16924 prop_fld_68 r.val_fld_5704 r.val_fld_3308 (r.val_fld_5562 r.mvpolyPolyDef_950) r.n0 s.val_fld_114 s.val_fld_3414 s.val_fld_3542
    s.val_fld_2598 s.val_fld_78 s.val_fld_878 s.val_fld_3160 s.val_fld_6122 s.val_fld_1732 s.val_fld_2680 s.val_fld_4528 s.abelian_heights_eq_lem_2914 s.log_sum_prod_exists_lem s.full complex_analytic_exists_lem_84 core_arithmetic_eq_lem_20016 complex_analytic_eq_lem_722
    det_eventually_lem complex_analytic_exists_lem_120 complex_analytic_eq_lem_136 complex_analytic_eq_lem_870
  ⟨complex_analytic_eq_lem_628 polynomial_rings_prop_lem_952 r.core_arithmetic_eq_lem_9840 r.val_fld_6094 (r.matrix_linear_le_lem_2088 r.mvpolyPolyDef_950 prop_fld_68 r.val_fld_3018) c.1 r.core_arithmetic_eq_lem_15440,
    polynomial_rings_prop_lem_2032 polynomial_rings_prop_lem_952 fill r.core_arithmetic_eq_lem_9840 h_step_hyp_16924 c.2.2 c.2.1 r.prod_eq_lem_2 r.matrix_linear_eq_zero_lem_1696 r.val_fld_4862 r.val_fld_6506 (r.c1 h_step_hyp_16924 val_fld_6290 (r.val_fld_1340 val_fld_6290 r.val_fld_1714))
      (r.val_fld_1340 val_fld_6290 r.val_fld_1714) r.val_fld_4472 (r.val_fld_4870 h_step_hyp_16924) (r.val_fld_3594 h_step_hyp_16924) s.val_fld_1970 s.f1 s.f2 s.linear_recurrence_eq_lem_228 complex_analytic_eq_lem_960 matrix_linear_eq_lem_4032 s.linear_recurrence_eq_lem_360 s.linear_recurrence_iff_lem_14
      matrix_linear_eq_lem_4786⟩

end MatrixLinearNs2372.MatrixLinearNs1428
