import Proofs.SchemesCurves.CompleteVarietiesLinIndepEq
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs764ProdLt38
import Proofs.SchemesCurves.CompleteVarietiesCoeffMem
import Proofs.SchemesCurves.CompleteVarietiesPolynomialRingsExists
import Proofs.SchemesCurves.CompleteVarietiesEq314
import Proofs.SchemesCurves.CompleteVarietiesIdealEq2
import Proofs.MatrixLinear.CompleteVarietiesSubmoduleIff118
import Proofs.SchemesCurves.CompleteVarietiesSumEqMatrix
import Proofs.SchemesCurves.CompleteVarietiesConstants2
import Proofs.SchemesCurves.CompleteVarietiesSchemesCurvesEqPart2
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart4
import Proofs.SchemesCurves.CompleteVarietiesSchemesCurvesEq
import Proofs.MatrixLinear.CompleteVarietiesSchemesCurvesEq
import Proofs.MatrixLinear.MatrixLinearNs1660SumMemIdeal
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart5
import Proofs.WittSubspace.CompleteVarietiesIdealNormIdeal
import Proofs.PolynomialRings.CompleteVarietiesPolynomialRingsExists
import Proofs.ArtinGalois.CompleteVarietiesArtinGaloisEq
import Proofs.CoreArithmetic.CompleteVarietiesAbsEq1114
import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves184
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart3
import Proofs.CoreArithmetic.CompleteVarietiesMvpolyPoly18
import Proofs.SchemesCurves.CompleteVarietiesSchemesCurvesIdeal
import Proofs.ArtinGalois.CompleteVarietiesLe260
import Proofs.SchemesCurves.CompleteVarietiesSchemesCurvesIff
import Proofs.CoreArithmetic.CompleteVarietiesIdealPrimeMem
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart6
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmetic2066
import Proofs.ArtinGalois.TensorLiouvilleTellNsLinearRecurrenceEq
import Proofs.MatrixLinear.PolynomialRingsNs70MatrixLinearLe
import Proofs.WittSubspace.OnePadicLe16
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEq
import Proofs.MatrixLinear.SchemeSettingSchemesCurvesEq
import Proofs.ArtinGalois.SchemeSettingArtinGaloisEq
import Proofs.SchemesCurves.SchemeSettingMatrixDetSum
import Proofs.WittSubspace.WittSubspaceNs912IdealEqFin
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart14
import Proofs.CoreArithmetic.SharpFormCoreArithmeticStruct180
import Proofs.WittSubspace.ArtinGaloisNs60FinPlaceLog

namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.Variants Arithmetic2.Variants.PolynomialRingsNs2322

theorem core_arithmetic_eq_lem_17088 : CoreArithmeticStruct180 :=
  have s := CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344
  { core_arithmetic_eq_lem_16344 := core_arithmetic_eq_lem_16344
    bounded := combinatorics_graph_eq_lem_6106
    parameters := core_arithmetic_eq_lem_13762.parameters
    card_le_lem_860 := MatrixLinearNs1664.TensorLiouvilleTellNs.IsFinPlaceIdealAbsExistsPred
    polynomial_rings_eq_lem_4394 := One.witt_subspace_eq_lem_1710
    minpoly := MatrixLinearNs768.TensorLiouvilleTellNs.artin_galois_eq_lem_6312
    infPlaceFinPlaceDef_4 := ArtinGaloisNs60.fin_place_eq_lem_34
    quot := s.height
    tangent := PolynomialRingsNs2322.PolynomialRingsNs70.det_ne_zero_lem_112
    root := s.root }

open Arithmetic2.CompleteVarieties

theorem core_arithmetic_eq_lem_10670 : CoreArithmeticStruct134 :=
  have basis := schemes_curves_eq_lem_2096 schemes_curves_eq_lem_132
  { card_le_lem_860 := core_arithmetic_eq_lem_14218
    dual := core_arithmetic_eq_lem_4984 schemes_curves_eq_lem_2596 schemes_curves_eq_lem_320 MatrixLinearNs2526.mvpoly_poly_eq_lem_608
    val_fld_3284 := fun h => h scheme_mem_lem_2 schemes_curves_eq_lem_2596 matrix_linear_eq_lem_948
      (schemes_curves_eq_lem_1236 schemes_curves_eq_lem_750 basis matrix_det_sum_eq_lem_20)
      (schemes_curves_mem_lem_332 (matrix_linear_eq_lem_2524 matrix_linear_eq_lem_1010 core_arithmetic_eq_lem_7704 matrix_linear_eq_lem_2374
        core_arithmetic_eq_lem_18352 ideal_mem_lem_118) schemes_curves_eq_lem_750 basis schemes_curves_eq_lem_142
        schemes_curves_eq_lem_2596 matrix_det_sum_eq_lem_20) }

theorem core_arithmetic_eq_lem_16328 (h : IsCoreArithmeticEqPred2234) : CoreArithmeticStruct320 ∧ FinrankStruct140 ∧ FinrankStruct38 := by
  have atlas := schemes_curves_eq_lem_3776 artin_galois_eq_lem_9918 schemes_curves_eq_lem_668 schemes_curves_eq_lem_132
    (schemes_curves_eq_lem_2096 schemes_curves_eq_lem_132)
  have poly := abs_eq_lem_1114 core_arithmetic_eq_lem_14218
  have of := core_arithmetic_eq_lem_8520 core_arithmetic_eq_lem_14218 atlas
    (core_arithmetic_eq_lem_9320 (artin_galois_eq_lem_9092 polynomial_rings_eq_lem_5108 val_le_lem_260) atlas core_arithmetic_eq_lem_10670.dual
      scheme_mem_lem_2) core_arithmetic_eq_lem_10670.dual schemes_curves_eq_lem_2596 matrix_linear_eq_lem_948 poly
    (core_arithmetic_exists_lem_432 core_arithmetic_eq_lem_14218 poly schemes_curves_eq_lem_3838) schemes_curves_eq_lem_1298 _ h.2
  have pr := core_arithmetic_eq_lem_9826 core_arithmetic_eq_lem_14218 (core_arithmetic_eq_lem_21290 core_arithmetic_eq_lem_14218) schemes_curves_eq_lem_1298
    (witt_subspace_eq_lem_1620 core_arithmetic_eq_lem_14218)
  have core_arithmetic_eq_lem_20108 := (of _).1 h.1
  exact ⟨core_arithmetic_eq_lem_20108, pr.1 core_arithmetic_eq_lem_20108⟩

end Arithmetic2.V.SharpForm
