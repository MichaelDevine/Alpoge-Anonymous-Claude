import Proofs.MatrixLinear.MatrixLinearNs1062MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs1442IdealAbsExists
import Proofs.MatrixLinear.MatrixLinearNs2868TensorLiouvilleExists
import Proofs.MatrixLinear.CoreArithmeticNs2996CoreArithmeticNs2614
import Proofs.MatrixLinear.ArtinGaloisNs2478MatrixSumEq
import Proofs.MatrixLinear.MatrixLinearNs1796MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot
import Proofs.PolynomialRings.SCoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs1812CoreArithmeticLt
import Proofs.CoreArithmetic.PolynomialRingsNs1812CoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticNs304MatrixMem30
import Proofs.MatrixLinear.MatrixLinearNs624MvpolyPolyNe
import Proofs.MatrixLinear.ArtinGaloisNs2498TendstoIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3436CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs3436CoreArithmeticLe
import Proofs.ComplexAnalytic.AbAbsLe1194
import Proofs.ComplexAnalytic.ComplexAnalyticNs114ComplexAnalyticEq
import Proofs.MatrixLinear.CoreArithmeticNs1408FinrankSubmoduleMatrix
import Proofs.PolynomialRings.SLam
import Proofs.PolynomialRings.AbPolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs246MatrixLinearEq
import Proofs.PolynomialRings.CoreArithmeticNs2996PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1220CoreArithmeticLe
import Proofs.MatrixLinear.KMatrix10
import Proofs.PolynomialRings.SPolynomialRingsEqPart3
import Proofs.CombinatoricsGraph.KMatrixLinearEqPart2
import Proofs.ComplexAnalytic.SDetEqMatrix
import Proofs.PolynomialRings.SMatrixEq2784
import Proofs.ComplexAnalytic.ComplexAnalyticNs50TendstoEq626
import Proofs.CoreArithmetic.AbCoreArithmeticEventually
import Proofs.CoreArithmetic.CoreArithmeticNs1408DetEq342
import Proofs.PolynomialRings.PolynomialRingsNs1316PrimeCard
import Proofs.LinearRecurrence.PolynomialRingsNs1734LinearRecurrenceEq
import Proofs.PolynomialRings.PolynomialRingsNs392CoreArithmetic352
import Proofs.PolynomialRings.PolynomialRingsNs2070Shift
import Proofs.MatrixLinear.MatrixLinearNs1556AbelianHeights72
import Proofs.CoreArithmetic.MatrixLinearNs826CoreArithmeticExists
set_option autoImplicit false
namespace PureShimura.MatrixLinearNs826

theorem core_arithmetic_prop_lem_2614 (_ : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (_ : MatrixLinearNs2372.F.IsAbsExistsPred170) (_ : MatrixLinearNs2372.F.PolynomialRingsNs244) (_ : MatrixLinearNs2372.F.CoreArithmeticNs124) (_ : MatrixLinearNs2372.ArtinGaloisNs46) (_ : MatrixLinearNs2372.MatrixLinearNs2454) (_ : MatrixLinearNs2372.MatrixLinearNs1934) (_ : Lie.IsFinrankClosedConvexExistsPred) (_ : Lie.CoreArithmeticNs1244)
    (_ : N.PolynomialRingsMapsNs) (_ : N.IsArtinGaloisExistsPred448) (_ : N.IsAbsExistsPred366) (_ : F.CanonicalHeights) (_ : F.MatrixLinearNs992) (_ : F.PolynomialRingsNs1912) (_ : F.IsAbsMemPred16) (_ : F.ArtinGaloisNs674) (_ : F.IsCompactExistsPred) (_ : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (_ : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8)
    (_ : CombinatoricsGraphNs1064.IsDetEventuallyPred) (_ : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsMvpolyPolyLinIndepIffPred2) (_ : ComplexAnalyticNs6.IsDiffExistsPred10) (_ : ComplexAnalyticNs6.ArtinGaloisStruct8) (_ : AbelianHeightsNs16.IsMatrixLinearLtPred70) (_ : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (_ : AbelianHeightsNs16.IsComplexAnalyticEqPred316) (_ : IsArtinGaloisExistsPred504) (_ : IsConvexMeasureEqPred2) (_ : WittSubspaceNs26)
    (_ : ArtinGaloisStruct436) : IsPolynomialRingsEqPred1016 ∧ IsCoreArithmeticExistsPred406 := by
  have : ArtinGaloisStruct596 := by apply PureShimura.MatrixLinearNs826.PolynomialRingsNs1734.pow <;> assumption
  have : IsMvpolyPolyExistsPred150 := by apply PureShimura.MatrixLinearNs826.PolynomialRingsNs392.sum_ne_zero_of_abs_lem <;> assumption
  have : IsAbsExistsPred92 := by apply PureShimura.MatrixLinearNs826.PolynomialRingsNs1442.IsIdealAbsExistsPred <;> assumption
  have : IsSurjIffPred6 := by apply PureShimura.MatrixLinearNs826.ComplexAnalyticNs114.complex_analytic_eq_lem_96 <;> assumption
  have : IsInfPlaceExistsPred6 := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs2996.exp_norm_exists_lem_6 <;> assumption
  have : IsPolynomialRingsEqPred1016 := by apply PureShimura.MatrixLinearNs826.Ab.abs_le_lem_1194 <;> assumption
  have : IsDiffAnalyticSubmoduleNeZeroPred := by apply PureShimura.MatrixLinearNs826.Ab.schemes_curves_eq_zero_of_diff_on_diff_lem <;> assumption
  have : IsLogHeightSeparableExistsPred := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs1408.val_le_lem_110 <;> assumption
  have : IsArtinGaloisEqPred1432 := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs1408.artinGaloisDef_132 <;> assumption
  have : IsBijIffPred := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs1408.matrix_linear_eq_lem_9972 <;> assumption
  have : MatrixLinearNs1772 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs1796.tensor_liouville_eq_lem <;> assumption
  have : IsPolynomialRingsEventuallyPred8 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_eq_lem_10350 <;> assumption
  have : ArtinGaloisStruct484 := by apply PureShimura.MatrixLinearNs826.ArtinGaloisNs2498.polynomial_rings_exists_lem <;> assumption
  have : FinitelyGeneratedOfDegree := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs624.artin_galois_prop_of_abs_lem <;> assumption
  have : IsAbsExistsPred82 := by apply PureShimura.MatrixLinearNs826.ArtinGaloisNs2478.matrix_linear_mem_lem_1340 <;> assumption
  have : IsMatrixLinearExistsPred546 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs1062.matrix_linear_le_lem_1548 <;> assumption
  have : IsCompactNormIffPred := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs1062.matrix_linear_eq_lem_9078 <;> assumption
  have : MatrixLinearNs2868.IsTensorLiouvilleExistsPred64 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs2868.IsMvpolyPolyCardExistsPred10 <;> assumption
  have : IsMatrixExistsPred68 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs2868.matrix_linear_mem_lem_14 <;> assumption
  have : IsMvpolyPolyExistsPred36 := by apply PureShimura.MatrixLinearNs826.K.matrix_linear_mem_lem_1292 <;> assumption
  have : IsCoreArithmeticLtPred76 := by apply PureShimura.MatrixLinearNs826.S.matrix_linear_ne_zero_lem_22 <;> assumption
  have : MatrixLinearNs1980 := by apply PureShimura.MatrixLinearNs826.S.polynomial_rings_eq_lem_6128 <;> assumption
  have : IsCardExistsPred114 := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs2996.matrix_linear_eq_lem_408 <;> assumption
  have : IsFinrankExistsPred178 := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs304.matrix_norm_sum_eq_lem <;> assumption
  have : IsMatrixLinearEventuallyPred32 := by apply PureShimura.MatrixLinearNs826.S.mvpoly_poly_ideal_mem_lem_2 <;> assumption
  have : IsPolyEqPred8 := by apply PureShimura.MatrixLinearNs826.S.IsConvexMeasureLePred <;> assumption
  have : MatrixStruct100 := by apply PureShimura.MatrixLinearNs826.Ab.core_arithmetic_eq_lem_12564 <;> assumption
  have : IsPolynomialRingsExistsPred372 := by apply PureShimura.MatrixLinearNs826.Ab.log_height_finrank_exists_lem_6 <;> assumption
  have : IsPolynomialRingsExistsPred70 := by apply PureShimura.MatrixLinearNs826.S.lam <;> assumption
  have : IsAnalyticTendstoNormEventuallyPred := by apply PureShimura.MatrixLinearNs826.PolynomialRingsNs1316.polynomial_rings_eq_lem_7176 <;> assumption
  have : MvpolyPolyFinrankStruct22 := by apply PureShimura.MatrixLinearNs826.PolynomialRingsNs1316.matrixDef <;> assumption
  have : IsMatrixLinearLePred110 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs246.matrix_linear_eq_lem_1818 <;> assumption
  have : IsFinrankInjEqZeroPred := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs636.matrix_linear_eq_lem_4822 <;> assumption
  have : IsTendstoEventuallyPred6 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs2740.arg <;> assumption
  have : IsComplexAnalyticExistsPred34 := by apply PureShimura.MatrixLinearNs826.ComplexAnalyticNs50.poly_exists_lem_24 <;> assumption
  have : IsComplexAnalyticEventuallyPred4 := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs2178.convex_measure_eq_lem_4656 <;> assumption
  have : IsComplexAnalyticExistsPred4 := by apply PureShimura.MatrixLinearNs826.PolynomialRingsNs1812.tot_deg_le_lem_164 <;> assumption
  have : IsComplexAnalyticEventuallyPred8 := by apply PureShimura.MatrixLinearNs826.PolynomialRingsNs1812.matrixDef_140 <;> assumption
  have : MatrixLinearNs2598 := by apply PureShimura.MatrixLinearNs826.K.norm_integral_eq_of_measurable_lem <;> assumption
  have : IsComplexAnalyticEventuallyPred2 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs1220.matrix_linear_lt_lem_188 <;> assumption
  have : IsMatrixLinearExistsPred648 := by apply PureShimura.MatrixLinearNs826.PolynomialRingsNs2070.combinatorics_graph_eq_lem_20 <;> assumption
  have : IsComplexAnalyticExistsPred68 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs1220.matrix_linear_eq_lem_3488 <;> assumption
  have : IsSchemesCurvesExistsPred116 := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs3436.cont_mem_lem_26 <;> assumption
  have : IsPolynomialRingsIffPred40 := by apply PureShimura.MatrixLinearNs826.CoreArithmeticNs3436.core_arithmetic_eq_lem_1694 <;> assumption
  have : PolynomialRingsNs526 := by apply PureShimura.MatrixLinearNs826.MatrixLinearNs1556.matrix_linear_eq_lem_9926 <;> assumption
  exact ⟨‹_›, by apply MatrixLinearNs2068.core_arithmetic_prop_lem_3834 <;> assumption⟩

theorem core_arithmetic_eq_lem_18476 (h : IsPolynomialRingsEqPred1016 ∧ IsCoreArithmeticExistsPred406) : IsComplexAnalyticEqPred288 ∧ Nonempty WittSubspaceNs1120 :=
  ⟨MatrixLinearNs2068.abelianHeightsDef_12 h.1 h.2, ⟨⟨fun D => (MatrixLinearNs2068.abelianHeightsDef_12 h.1 h.2 D).some⟩⟩⟩

end PureShimura.MatrixLinearNs826
