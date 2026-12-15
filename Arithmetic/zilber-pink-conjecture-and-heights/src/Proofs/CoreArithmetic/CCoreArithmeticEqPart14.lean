import Proofs.ComplexAnalytic.CComplexAnalyticEqPart2
import Proofs.MatrixLinear.PolynomialRingsNs1986CoreArithmetic12
import Proofs.PolynomialRings.MatrixLinearNs2458CombinatoricsGraphNs812
import Proofs.MatrixLinear.CMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs186AbelianHeights4
import Proofs.ComplexAnalytic.TorusFourierNs12ArtinGaloisLe
import Proofs.MatrixLinear.CoreArithmeticNs1252MatrixLinearExists
import Proofs.ComplexAnalytic.ComplexAnalyticNs172MatrixLinearNs1452
import Proofs.CoreArithmetic.MatrixLinearNs1050MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs1412SumProdEq
import Proofs.CoreArithmetic.CoreArithmeticNs634MatrixSumEq
import Proofs.CoreArithmetic.CoreArithmeticNs1438Sum340
import Proofs.CoreArithmetic.CCoreArithmeticEqPart15
import Proofs.CoreArithmetic.CoreArithmeticNs2896CoreArithmeticEq

set_option autoImplicit false
namespace MixedShimuraBounds.C
open PureShimura MixedShimura PureShimuraBounds PureShimuraBounds.PolynomialRingsNs120
open ArtinGaloisNs298.C CoreArithmeticNs1418.P in
theorem core_arithmetic_eq_lem_18838 : IsInjCardExistsPred := MixedShimuraBounds.CoreArithmeticNs2896.core_arithmetic_eq_lem_18838 core_arithmetic_iff_lem_726 (matrix_linear_mem_lem_244 core_arithmetic_iff_lem_726) polynomial_rings_eq_lem_2514 CoreArithmeticNs1418.ConvexMeasureNs2090.combinatorics_graph_eq_lem_1192 CoreArithmeticNs1418.ConvexMeasureNs2090.matrix_linear_eq_lem_9220 core_arithmetic_eq_lem_3076 PolynomialRingsMapsNs.complex_analytic_eq_lem_4 CoreArithmeticNs2176.artin_galois_eq_lem_6632 (PolynomialRingsNs300.nz CoreArithmeticNs1418.E.core_arithmetic_eq_lem_2096) CoreArithmeticNs1244.coe
  (ComplexAnalyticNs182.complex_analytic_subset_lem core_arithmetic_iff_lem_726 (matrix_linear_mem_lem_244 core_arithmetic_iff_lem_726) core_arithmetic_ne_zero_lem_612 polynomial_rings_eq_lem_2514 core_arithmetic_eq_lem_10912 CoreArithmeticNs780.exp_norm_eq_lem_26) (CoreArithmeticNs1770.core_arithmetic_lt_lem_688 CoreArithmeticNs2106.convex_measure_eq_zero_lem_20 CoreArithmeticNs2176.artin_galois_eq_lem_6632 core_arithmetic_iff_lem_726 polynomial_rings_eq_lem_2514) CombinatoricsGraphNs804.convexMeasureDef_2
variable (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (norm_le_lem_130 : K.IsNormAbsNeZeroPred) (matrixLinearDef_936 : PolynomialRingsNs120.IsAbsExistsPred346) (ac : PolynomialRingsNs1194.IsPolynomialRingsLePred46) (tac_step_4 : ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 5 g M → CoreArithmeticNs1418.CoreArithmeticNs3170 g M (CoreArithmeticNs1418.E 20 M))
  {F : ℕ → ℕ} {S : WittSubspaceNs1120} (G : ArtinGaloisStruct594 F) (ge : IsMvpolyPolyIdealExistsPred54 F) (sum_eq_lem_2258 : PolynomialRingsNs1194.IsCoprimeMemPred4 F S)
include b matrixLinearDef_936 ac tac_step_4 G ge sum_eq_lem_2258
theorem coreArithmeticDef_102 : IsPolynomialRingsEqPred1010 (IsCombinatoricsGraphLePred60 F) S :=
  have k := MatrixLinearNs1050.linear_recurrence_eq_lem_486 b.abelian_heights_le_lem_94 b.val_fld_2438
  have H : ComplexAnalyticNs172.PolynomialRingsNs2228 := ⟨b.ch, b.aut, PureShimura.N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762, b.norm_exists_lem_134⟩
  complex_analytic_prop_lem_42 H b.matrix_linear_eq_lem_3836 CoreArithmeticNs186.abelianHeightsDef_4 CoreArithmeticNs1398.submodule_mem_lem_284 (MatrixLinearNs248.combinatorics_graph_le_lem_2022) (ArtinGaloisNs2372.core_arithmetic_lt_lem_330 CoreArithmeticNs1636.mvpoly_poly_eq_lem CoreArithmeticNs1636.artin_galois_exists_lem_670)
    (TorusFourierNs12.lift b.norm_exists_lem_134 b.c2 (MatrixLinearNs826.Ab.schemes_curves_eq_zero_of_diff_on_diff_lem b.norm_exists_lem_134 b.mod) fun D => ⟨(b.val_fld_2438 D).2.2.1, (b.val_fld_2438 D).1⟩) CoreArithmeticNs1252.threeSiteGhzOrWittVar (ComplexAnalyticNs172.matrix_linear_not_lem H)
    (CoreArithmeticNs634.abelian_heights_le_lem_94 k MatrixLinearNs1050.idealDef_4 (MatrixLinearNs1050.log_height_finrank_le_lem k matrixLinearDef_936) (MatrixLinearNs1412.combinatorics_graph_exists_lem_2 matrixLinearDef_936 k MatrixLinearNs1050.idealDef_4)) MatrixLinearNs1412.sum_prod_eq_lem_184 ac CoreArithmeticNs1418.C.core_arithmetic_eq_lem_8550 ArtinGaloisNs298.C.CoreArithmeticNs1244.coe ArtinGaloisNs298.C.CoreArithmeticNs780.exp_norm_eq_lem_26
    (MatrixLinearNs2372.MatrixLinearNs1428.abs_eq_lem_268 MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_8370 MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_2860 MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_mem_lem_374) tac_step_4 F S core_arithmetic_eq_lem_18838 G ge sum_eq_lem_2258
include a norm_le_lem_130
theorem all (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (fx : IsComplexAnalyticExistsPred72) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (ms : OptimalSubvarieties.IsSubmoduleAbsIffPred2) (re : PureShimuraBounds.IsArtinGaloisExistsPred504 F) :
    IsNcardAbsExistsPred44 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) S ∧ IsMvpolyPolyLePred68 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) S ∧ IsAbsSumExistsPred20 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) S :=
  have g := core_arithmetic_eq_lem_8354 G.toPolynomialRingsNs712
  have r := coreArithmeticDef_102 b matrixLinearDef_936 ac tac_step_4 G ge sum_eq_lem_2258
  have d := matrix_linear_lt_lem_290 a ms b.core_arithmetic_le_lem_6338 G.toPolynomialRingsNs712 re (matrix_linear_le_lem_2050 a norm_le_lem_130 G.toPolynomialRingsNs712)
  have c := PolynomialRingsNs1986.complex_analytic_eq_lem_220 a b l1 combinatoricsGraphDef_88 sqrtNormIntegralDef _ S MatrixLinearNs2458.rel g r (matrix_linear_le_lem_2050 a norm_le_lem_130 g) d
  ⟨c.1, c.2, PolynomialRingsNs1986.sum_eq_zero_lem_174 a b l1 MatrixLinearNs2458.rel g combinatoricsGraphDef_88 r d fx⟩
end MixedShimuraBounds.C
