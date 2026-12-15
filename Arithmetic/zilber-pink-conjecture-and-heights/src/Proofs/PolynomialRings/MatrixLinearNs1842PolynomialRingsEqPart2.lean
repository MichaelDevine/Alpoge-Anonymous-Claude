import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRings276
import Proofs.MatrixLinear.ComplexAnalyticNs108CardEq206
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs790CardAbsEq
import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExists
import Proofs.MatrixLinear.GMatrixLinearEqPart5
import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.MatrixLinear.MatrixLinearNs74MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1840MatrixLinear2480
import Proofs.ComplexAnalytic.MatrixLinearNs1842PolynomialRingsEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)

theorem polynomial_rings_eq_lem_7194 : PrimeCardAbsStruct := matrix_linear_eq_lem_13968 (nat_deg_exists_lem_2 mvpoly_poly_eq_lem_1530 complex_analytic_eq_zero_of_mvpoly_poly_lem_12) card_eq_lem_206

theorem polynomial_rings_prop_lem_762 (F : G.MatrixLinearNs718) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_5530 : ArtinGaloisNs2432) (u1 : MatrixLinearNs1428.PolynomialRingsNs994) (mvpolyPolyDef_950 : MatrixLinearNs1428.ConvexMeasureNs1344) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820)
    (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (matrix_det_le_of_cont_lem : MatrixLinearNs1428.IsComplexAnalyticExistsPred48) (val_fld_4472 : MatrixLinearNs1428.MvpolyPolyAbsStruct10) (core_arithmetic_eq_lem_7086 : MatrixLinearNs1428.MatrixZmodStruct) (complex_analytic_eq_lem_944 : MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4) (analytic_eq_lem_38 : MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred2) (linear_recurrence_eq_lem_844 : MatrixLinearNs1428.MatrixLinearNs2844)
    (mon : MatrixLinearNs1428.IsMatrixLinearNeZeroPred52) (val_fld_2452 : MatrixLinearNs1428.IsComplexAnalyticIffPred10) (linear_recurrence_eq_lem_96 : MatrixLinearNs790.artinGaloisDef_144) (val_fld_4138 : IsMatrixLinearIffPred74) (h_step_hyp_55196 : IsMvpolyPolyExpExistsPred) (red : IsComplexAnalyticExistsPred52) (matrix_linear_eq_lem_11546 : SubmoduleCardAbsStruct4) (ms : IsAbsExistsPred86) : IsMvpolyPolyCardExistsPred16 :=
  have l1 := F.l1
  have sqrtNormIntegralDef := F.sqrtNormIntegralDef
  have h2 := matrix_linear_eq_lem_2406 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 prop_fld_68 polynomial_rings_lt_lem_106
  have e1 := matrix_linear_le_lem_506 l1 sqrtNormIntegralDef
  have en := complex_analytic_le_lem_50 l1 sqrtNormIntegralDef
  have c := complex_analytic_eq_lem_4 core_arithmetic_eq_lem_9840 prop_fld_68 combinatorics_graph_eq_lem_5314 h2 e1
  have mvpolyPolyDef_182 := polynomial_rings_eq_lem_4294 polynomial_rings_eq_lem_3208 polynomial_rings_lt_lem_60
  have b := N.polynomial_rings_eq_lem_5490 l1 sqrtNormIntegralDef core_arithmetic_eq_lem_9840 F.log_sum_prod_exists_lem F.abelian_heights_eq_lem_2914
  have a := MatrixLinearNs1840.val_eq_lem_8 sqrtNormIntegralDef F.log_sum_prod_exists_lem F.abelian_heights_eq_lem_2914 F.val_fld_1812 F.val_fld_2816 val_fld_4138
  have card_le_of_mvpoly_poly_lem_20 := MatrixLinearNs74.matrix_linear_eq_lem_3376 matrix_linear_eq_lem_11546
  have combinatorics_graph_mem_lem_360 := G.matrix_linear_eq_lem_2898 F
  have t1 := MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_le_lem_16
  OptimalSubvarieties.MatrixLinearNs1842.complex_analytic_eq_lem_924 en l1 sqrtNormIntegralDef core_arithmetic_le_lem_6338 core_arithmetic_eq_lem_9840 prop_fld_68 h_step_hyp_16924 (MatrixLinearNs2372.CoreArithmeticNs3844.matrix_linear_eq_lem_10788 l1 core_arithmetic_eq_lem_9840 prop_fld_68 MatrixLinearNs2372.CoreArithmeticNs3844.matrix_linear_eq_lem_2044) matrix_det_le_of_cont_lem (MatrixLinearNs2372.CoreArithmeticNs3844.matrix_linear_eq_lem_13814 u1 prop_fld_68) linear_recurrence_eq_lem_844 mon val_fld_2452
    e1 c (prod_eq_lem_506 core_arithmetic_eq_lem_9840 prop_fld_68 e1 (polynomial_rings_eq_lem_5864 h2 e1) threeSiteGhzOrWittVar (MatrixLinearNs2372.ComplexAnalyticNs108.convex_measure_exists_lem_240 h2 e1)) F.log_sum_prod_exists_lem F.abelian_heights_eq_lem_2914 F.val_fld_1812 F.val_fld_146
    (complex_analytic_prop_lem_76 h_step_hyp_16924 core_arithmetic_eq_lem_7086 complex_analytic_eq_lem_944 analytic_eq_lem_38 polynomial_rings_eq_lem_3556 (polynomial_rings_ne_zero_lem_44 analytic_eq_lem_38) mvpolyPolyDef_182 (complex_analytic_le_lem_64 polynomial_rings_eq_lem_4878) (combinatorics_graph_eq_lem_5776 combinatorics_graph_eq_lem_5314)
      (polynomial_rings_ne_zero_lem_114 val_fld_4472 card_ncard_eq_lem_6 artin_galois_eq_zero_lem_700 mvpolyPolyDef_182) combinatorics_graph_eq_lem_676 (polynomial_rings_eq_lem_1744 polynomial_rings_eq_lem_3208 card_ncard_eq_lem_6) h2 e1 c polynomial_rings_eq_lem_4302
      (complex_analytic_eq_lem_424 card_ncard_eq_lem_6 CoreArithmeticNs2394.sum_exists_lem_6 CoreArithmeticNs1376.exp_le_lem_500 polynomial_rings_eq_lem_5768)) h_step_hyp_55196
    (MatrixLinearNs1840.matrix_linear_prop_lem_242 en sqrtNormIntegralDef core_arithmetic_eq_lem_9840 prop_fld_68 e1 c (polynomial_rings_eq_lem_86 h2 e1 c prod_eq_of_matrix_sum_lem) F.log_sum_prod_exists_lem F.abelian_heights_eq_lem_2914 F.val_fld_1812 F.val_fld_2816 combinatorics_graph_mem_lem_360 b (matrix_linear_eq_lem_5620 l1 sqrtNormIntegralDef linear_recurrence_eq_lem_96) a
      (MatrixLinearNs1840.matrix_linear_prop_lem_2480 core_arithmetic_eq_lem_9840 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_5530 (MatrixLinearNs1854.matrix_linear_exists_lem_66 core_arithmetic_le_lem_6338 core_arithmetic_eq_lem_24072) (MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_linear_eq_lem_8430 l1 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 t1 (MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_linear_eq_lem_7572 l1 t1))
        (CoreArithmeticNs2394.matrix_linear_eq_lem_4142 l1 en t1 CoreArithmeticNs2394.matrix_linear_eq_lem_13188) (CoreArithmeticNs2394.matrix_linear_eq_lem_5166 l1 sqrtNormIntegralDef card_eq_lem_206 t1 (matrix_linear_eq_lem_3784 t1) (MatrixLinearNs2372.ComplexAnalyticNs108.G.cont_abs_mem_lem_2 l1 sqrtNormIntegralDef t1)))
      (MatrixLinearNs1840.matrix_linear_eq_lem_2586 l1 sqrtNormIntegralDef F.log_sum_prod_exists_lem F.abelian_heights_eq_lem_2914 a card_le_of_mvpoly_poly_lem_20 (matrix_linear_eq_lem_656 l1 MatrixLinearNs790.card_abs_eq_lem_16))
      (MatrixLinearNs1840.matrix_linear_prop_lem_848 red core_arithmetic_eq_lem_9840 prop_fld_68 h2 e1 F.log_sum_prod_exists_lem F.abelian_heights_eq_lem_2914 F.val_fld_5106 F.val_fld_2816 val_fld_4138 ms combinatorics_graph_mem_lem_360 b (N.polynomial_rings_eq_lem_2852 l1 sqrtNormIntegralDef combinatorics_graph_eq_lem_3918 F.log_sum_prod_exists_lem F.abelian_heights_eq_lem_2914) (MatrixLinearNs74.matrix_linear_eq_lem_5432 F.m1 F.log_sum_prod_exists_lem) card_le_of_mvpoly_poly_lem_20)
      (MatrixLinearNs1840.matrix_linear_eq_lem_3406 sqrtNormIntegralDef F.log_sum_prod_exists_lem F.val_fld_5106 F.val_fld_2816 combinatorics_graph_mem_lem_360))

theorem polynomial_rings_eq_lem_244 (h : SubmoduleCardAbsStruct) : SubmoduleCardAbsStruct4 := fun κ _ R a b => (h κ R a b).imp fun _ x => ⟨CoreArithmeticNs1418.up x.1, x.2⟩
theorem witt_subspace_eq_lem_1000 (h : IsAbsExistsPred32) : IsAbsExistsPred86 := fun g r c h0 R a b d e => (h g r c h0 R a b d e).imp fun _ x => ⟨CoreArithmeticNs1418.up x.1, x.2⟩

end OptimalSubvarieties.MatrixLinearNs1842
