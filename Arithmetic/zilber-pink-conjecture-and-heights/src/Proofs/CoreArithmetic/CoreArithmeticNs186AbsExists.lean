import Proofs.MatrixLinear.SchemesCurvesNs116FinrankLogExists
import Proofs.MatrixLinear.MatrixLinearNs2224MatrixLinearExists
import Proofs.WittSubspace.AbMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs220Gen
import Proofs.MatrixLinear.XMatrixLinearExists
import Proofs.ArtinGalois.AArtinGaloisIffPart2
import Proofs.MatrixLinear.WSubmodule248
import Proofs.LinearRecurrence.WMatrix
import Proofs.TensorLiouville.WMatrixLinearEq
import Proofs.MatrixLinear.BinaryPolynomialMatrixLinearEqPart3
import Proofs.CoreArithmetic.BinaryPolynomialCoreArithmeticEqPart2
import Proofs.LinearRecurrence.BinaryPolynomialAutLinearRecurrenceEq
import Proofs.MatrixLinear.BinaryPolynomialMatrixMatrix32
import Proofs.MatrixLinear.MatrixLinearNs2568ArtinGaloisNs2632
import Proofs.ArtinGalois.BinaryPolynomialIdealNormLe
import Proofs.MatrixLinear.BinaryPolynomialMatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs90CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart5
import Proofs.CoreArithmetic.MatrixLinearNs1270SubmoduleAbsLe

set_option autoImplicit false
namespace PureShimura.BinaryPolynomial.CoreArithmeticNs186

theorem abs_exists_lem (dyn : Lie.IsMatrixLePred18) (tensor_liouville_eq_lem_910 : Lie.IsMatrixExistsPred228) (finrankDef_12 : Lie.ArtinGaloisStruct8) : FinrankStruct108 := W.finrank_abs_eq_lem_2 linear_recurrence_eq_lem_422 (X.matrix_linear_eq_lem_6864 W.convexMeasureDef_324 W.linear_recurrence_eq_lem_508 dyn tensor_liouville_eq_lem_910 finrankDef_12)
theorem norm_le_lem_740 {S : WittSubspaceNs1120} (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : MatrixLinearNs2372.ConvexMeasureNs386) (h_step_hyp_8294 : MatrixLinearNs2372.MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2372.MatrixLinearNs2856) (h_step_hyp_48106 : MatrixLinearNs2372.PolynomialRingsNs1912) (val_fld_5530 : MatrixLinearNs2372.ArtinGaloisNs2432)
    (complex_analytic_eq_lem_634 : MatrixLinearNs2372.PolynomialRingsNs2336) (polyIdealPrimeDef : MatrixLinearNs2372.CardStruct106) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (a1 : MatrixLinearNs2372.IsArtinGaloisExistsPred268) (core_arithmetic_eq_lem_17688 : MatrixLinearNs2372.IsArtinGaloisEqPred1432) (cont_sum_eq_lem_2 : MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred32) (val_fld_4870 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186)
    (dyn : Lie.IsMatrixLePred18) (tensor_liouville_eq_lem_910 : Lie.IsMatrixExistsPred228) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16) (c2 : F.ArtinGaloisNs674) (matrix_linear_eq_lem_12938 : F.MatrixLinearNs1582) (polynomial_rings_eq_lem_3886 : IsZetaLseriesExistsPred) (val_lt_lem_128 : IsFinrankExistsPred106)
    (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (t1 : IsMatrixLinearEqPred1402) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (s0 : MatrixLinearNs806.IsMatrixLinearExistsPred538) (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (m0 : MatrixLinearNs806.MatrixLinearNs14) (k : MatrixLinearNs806.K) (matrix_linear_le_lem_368 : MatrixLinearNs806.IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : MatrixLinearNs806.IsMatrixLinearExistsPred392) (pc : MatrixLinearNs806.TensorLiouvilleNs122)
    (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (en : Top.IsArtinGaloisExistsPred26) (artin_galois_lt_lem_126 : TensorLiouvilleNs180.IsLinearRecurrenceExistsPred54) (sep : TensorLiouvilleNs180.IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) (fin : TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred) (tac_step_4 : TensorLiouvilleNs180.IsAbelianHeightsLtPred4) (ord : TensorLiouvilleNs180.IsContNormAbsExistsPred S)
    (val_iff_lem_160 : ArtinGaloisNs896.MvpolyPolyMatrixStruct6) (ne : PolynomialRingsNs606.IsMvpolyPolyMatrixIffPred2) (mvpoly_poly_eq_lem_1152 : ArtinGaloisNs896.IsAbelianHeightsExistsPred2) (mvpoly_poly_deriv_eq_lem_24 : E.PolynomialRingsMapsNs → ArtinGaloisNs896.FinrankSubmoduleStruct2) (h_step_hyp_24102 : ArtinGaloisNs896.IsDiscrFinrankEqPred) (core_arithmetic_le_lem_4662 : ArtinGaloisNs896.IsPrimeExistsPred94) (log : PolynomialRingsNs606.IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : ArtinGaloisNs896.IsSubmoduleSumIffPred4)
    (ideal_mem_of_mvpoly_poly_lem_26 : ArtinGaloisNs896.IsSeparableExistsPred12) (mk : ArtinGaloisNs896.IsPrimeEqPred10) (x : PolynomialRingsNs606.Ext S) (rk : PolynomialRingsNs606.IsPrimeMemPred6 S) (sum_eq_lem_1098 : E.artinGaloisDef_1054 S) (core_arithmetic_prop_of_det_lem : IsMatrixLinearEqPred1776 S) (gen : IsCoreArithmeticEqPred112 S) : Top.IsArtinGaloisEqPred986 S :=
  SchemesCurvesNs116.matrix_linear_prop_lem_536 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x a2 log h_step_hyp_59162 ideal_mem_of_mvpoly_poly_lem_26 mk W.convexMeasureDef_324 W.submodule_eq_lem_450 (abs_exists_lem dyn tensor_liouville_eq_lem_910 x.lie.2.2.1) artin_galois_eq_lem_3230 matrix_linear_eq_lem_9244 (W.matrix_linear_prop_of_matrix_det_lem_96 MatrixLinearNs2568.matrix_linear_eq_lem_11980) artin_galois_eq_lem_302
    (CoreArithmeticNs90.core_arithmetic_prop_lem_8 a2) (MatrixLinearNs1270.log_le_lem W.convexMeasureDef_324 a2 core_arithmetic_le_lem_6338 val_fld_3346) (MatrixLinearNs1270.submodule_abs_le_of_matrix_lem l1 sqrtNormIntegralDef core_arithmetic_le_lem_2090 h_step_hyp_8294 val_fld_3436 h_step_hyp_48106 val_fld_5530 complex_analytic_eq_lem_634 polyIdealPrimeDef base a1 core_arithmetic_eq_lem_17688 cont_sum_eq_lem_2 val_fld_4870 f1) polynomial_rings_eq_lem_3886 core_arithmetic_eq_lem_19620 val_lt_lem_128 matrixLinearDef_580 t1 en s0
    (A.artin_galois_le_lem_1594 artin_galois_eq_lem_3230 artin_galois_eq_lem_302 matrix_linear_lt_lem_352 artin_galois_lt_lem_126 sep artinGaloisDef_260 fin S ord) rk sum_eq_lem_1098 core_arithmetic_prop_of_det_lem
    (PureShimura.BinaryPolynomial.MatrixLinearNs2224.matrix_linear_prop_lem_1268 artin_galois_eq_lem_302 lv core_arithmetic_le_lem_6338 val_fld_3346 abs_subset_lem c2 matrix_linear_eq_lem_12938 linear_recurrence_eq_lem_228 m0 k matrix_linear_le_lem_368 complex_analytic_eq_lem_166 pc matrix_linear_lt_lem_352 prod_mem_of_submodule_lem_12 sep artinGaloisDef_260 fin tac_step_4 S) gen (ArtinGaloisNs220.artin_galois_le_lem_292 S) (matrix_linear_eq_lem_12312 S)
    (Ab.core_arithmetic_prop_lem_3956 l1 sqrtNormIntegralDef base a1 cont_sum_eq_lem_2 val_fld_4870 f1 core_arithmetic_le_lem_6338 val_fld_3346 t1 S) (core_arithmetic_eq_lem_21652 S)

end PureShimura.BinaryPolynomial.CoreArithmeticNs186
