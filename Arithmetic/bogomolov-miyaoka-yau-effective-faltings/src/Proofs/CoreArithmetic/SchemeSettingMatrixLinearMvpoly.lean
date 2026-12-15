import Proofs.WittSubspace.SchemeSettingComplexAnalyticMem
import Proofs.MatrixLinear.SchemeSettingArtinGaloisAbs
import Proofs.ConvexMeasure.SchemeSettingLogLe14
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart8
import Proofs.SchemesCurves.SchemeSettingCombinatoricsGraphNs314
import Proofs.SchemesCurves.SchemeSettingCoeffExists14
import Proofs.SchemesCurves.SchemeSettingFinrankMatrixEq
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart14
import Proofs.MatrixLinear.SchemeSettingSubmoduleMem284
import Proofs.MatrixLinear.SchemeSettingMatrixDetProd
import Proofs.SchemesCurves.SchemeSettingIdealEq108
import Proofs.SchemesCurves.SchemeSettingAbelianHeightsLe
import Proofs.SchemesCurves.SchemeSettingMvpolyPolyIdeal
import Proofs.MatrixLinear.SchemeSettingFlat
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesNs678
import Proofs.SchemesCurves.SchemeSettingLift
import Proofs.SchemesCurves.SchemeSettingConvexMeasureEqPart2
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart11
import Proofs.SchemesCurves.SchemeSettingComplexAnalyticExists
import Proofs.SchemesCurves.SchemeSettingArtinGaloisEq
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesNs662
import Proofs.WittSubspace.SchemeSettingMatrixLinearNs2476
import Proofs.MatrixLinear.SchemeSettingDetSumEq

namespace Arithmetic2.Parshin.SchemeSetting

theorem matrix_linear_prop_of_mvpoly_poly_lem_14 (k : ArtinGaloisNs206) : CombinatoricsGraphNs314 :=
  have int := SchemesCurvesNs218 k
  have core_arithmetic_eq_lem_12542 := SchemesCurvesNs678 k int
  have polynomial_rings_iff_lem_290 := schemes_curves_eq_lem_728 k int
  have h_eq_hyp_3270 := SchemesCurvesNs660 k
  have sec := SchemesCurvesNs84 k WittSubspaceNs106 h_eq_hyp_3270
  have polynomial_rings_ne_zero_of_matrix_abs_lem := SchemesCurvesNs380 k sec (SchemesCurvesNs196 k) (MatrixLinearNs2210 k.convex_measure_le_lem_18)
  have ind := MatrixLinearNs1972 WittSubspaceNs106
  have matrix_linear_mem_lem_1406 := schemes_curves_eq_lem_3044 k (SchemesCurvesNs392 k.convex_measure_le_lem_18) (ConvexMeasureNs420 k.convex_measure_le_lem_18)
  have h_eq_hyp_382 := SchemesCurvesNs354 k int core_arithmetic_eq_lem_12542 polynomial_rings_iff_lem_290 sec
  ⟨k, SchemesCurvesNs206 k WittSubspaceNs106, SchemesCurvesNs662 WittSubspaceNs106 matrix_linear_mem_lem_1406 (SchemesCurvesNs712 k),
    MatrixLinearNs2476 WittSubspaceNs106 polynomial_rings_ne_zero_of_matrix_abs_lem (schemes_curves_eq_lem_1152 k h_eq_hyp_3270 (MatrixLinearNs1290 k.convex_measure_le_lem_18 WittSubspaceNs106) sec) ind matrix_linear_mem_lem_1406 CombinatoricsGraphNs696 (SchemesCurvesNs712 k), h_eq_hyp_382, polynomial_rings_ne_zero_of_matrix_abs_lem, ind,
    MatrixLinearNs2640 WittSubspaceNs106 ind, matrix_linear_mem_lem_1406, CombinatoricsGraphNs696, SchemesCurvesNs782 k.convex_measure_le_lem_18, SchemesCurvesNs860 k, schemes_curves_eq_lem_2744 k int core_arithmetic_eq_lem_12542 polynomial_rings_iff_lem_290 sec polynomial_rings_ne_zero_of_matrix_abs_lem h_eq_hyp_382⟩

theorem core_arithmetic_eq_lem_11456 (k : ArtinGaloisNs206) : SectionIdentities := (matrix_linear_prop_of_mvpoly_poly_lem_14 k).core_arithmetic_eq_lem_11456

theorem core_arithmetic_eq_lem_5792 (k : ArtinGaloisNs206) : DegreeIdentities := schemes_curves_eq_lem_2804 (matrix_linear_prop_of_mvpoly_poly_lem_14 k)

theorem core_arithmetic_eq_lem_17806 (k : ArtinGaloisNs206) : IsFinrankLogLtPred := SchemesCurvesNs464 (matrix_linear_prop_of_mvpoly_poly_lem_14 k)

theorem core_arithmetic_eq_lem_18354 (k : ArtinGaloisNs206) : RankEq := finrank_lt_lem_26 (matrix_linear_prop_of_mvpoly_poly_lem_14 k)

end Arithmetic2.Parshin.SchemeSetting
