import Proofs.ConvexMeasure.CoreArithmeticNs144IntegrableMeasurableExp

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144
open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

structure ArtinGaloisNs206 : Prop where
  derivDef_60 : IsMatrixExistsPred148
  artin_galois_prop_lem_1672 : ConvexMeasureNs814
  first : DiffSumStruct
  second : PolynomialRingsNs544

structure CoreArithmeticStruct212 : Prop extends ArtinGaloisNs206 where
  germ : IsConvexMeasureEqPred240
  mass : IsConvexMeasureEqPred86
  form : IsContMatrixAbsExistsPred2

def IsCoreArithmeticEqPred1926 : Prop := DiffSumStruct → PolynomialRingsNs544

def IsCoreArithmeticEqPred868 : Prop := ArtinGaloisNs206 → IsNormSumIntegralEqZeroPred → IsIntegrableExpNormNeZeroPred

def IsCoreArithmeticEqPred1366 : Prop := ArtinGaloisNs206 → IsIntegrableExpNormNeZeroPred → IsIntegrableExpIntegralLePred

def IsCoreArithmeticEqPred1532 : Prop := ArtinGaloisNs206 → CoreArithmeticNs2462

def IsCoreArithmeticEqPred76 : Prop := ArtinGaloisNs206 → CoreArithmeticNs2462 → IsCompactExpExistsPred

def IsCoreArithmeticEqPred2402 : Prop := ArtinGaloisNs206 → ArtinGaloisNs2524

def IsCoreArithmeticEqPred2028 : Prop := ArtinGaloisNs206 → IsDerivLogNormLePred

def IsArtinGaloisEqPred1278 : Prop := ArtinGaloisNs206 → CutOutInWeight

def IsCoreArithmeticEqPred2954 : Prop := ArtinGaloisNs206 → IsMvpolyPolyCompactExistsPred

def WittSubspaceNs850 : Prop := ArtinGaloisNs206 → IsMatrixLinearEqZeroPred26

def IsCoreArithmeticEqPred1424 : Prop := ArtinGaloisNs206 → IsConvexMeasureEqPred240

def IsCoreArithmeticEqPred2334 : Prop := IsConvexMeasureEqPred240 → IsConvexMeasureEqPred86

def IsCoreArithmeticEqPred2368 : Prop := ArtinGaloisNs206 → IsConvexMeasureEqPred240 → IsContMatrixAbsExistsPred2

def IsCoreArithmeticEqPred1488 : Prop := CoreArithmeticStruct212 → IsSumExistsPred6 → IsIntegrableExpIntegralLePred → IsIntegrableMeasurableExpLePred

def IsCoreArithmeticEqPred130 : Prop := CoreArithmeticStruct212 → MatrixLinearMapsNs2 → PolynomialRingsStruct276

def IsCoreArithmeticEqPred2702 : Prop := CoreArithmeticStruct212 → IsCompactExpExistsPred → PolynomialRingsStruct276 → IsIntegrableMeasurableExpLePred → IsMatrixLinearEqZeroPred26 → IsContIntegrableMeasurableLePred

def IsCoreArithmeticEqPred1642 : Prop := CoreArithmeticStruct212 → MatrixLinearStruct374 → IsContMeasurableNormExistsPred

def IsMatrixLinearEqPred570 : Prop := CoreArithmeticStruct212 → IsDiffOnDiffIntegrableExistsPred2 → Regular2

def IsCoreArithmeticEqPred822 : Prop := CoreArithmeticStruct212 → ArtinGaloisNs2524 → IsContIntegrableMeasurableLePred → IsContMeasurableNormExistsPred → Regular2 → IsPolynomialRingsExistsPred42

def CoreArithmeticNs2414 : Prop := CoreArithmeticStruct212 → IsLogExistsPred52 → IsDiffOnDiffNormExistsPred2

def IsCoreArithmeticEqPred2062 : Prop := CoreArithmeticStruct212 → IsLogExistsPred52 → CutOutInWeight → IsDerivLogNormLePred → ConvexMeasureNs2

def IsCoreArithmeticEqPred2876 : Prop := CoreArithmeticStruct212 → IsLogExistsPred52 → IsDerivLogNormLePred → ConvexMeasureNs2 → IsPolynomialRingsExistsPred42 → IsMeasurableNormAbsExistsPred

def IsCoreArithmeticEqPred2880 : Prop := CoreArithmeticStruct212 → IsLogExistsPred52 → IsDerivLogNormLePred → IsDiffOnDiffNormExistsPred2 → IsMeasurableNormAbsExistsPred → IsMeasurableCompactIntegralExistsPred

def IsCoreArithmeticEqPred1058 : Prop := CoreArithmeticStruct212 → PlaquetteModels → ConvexMeasureNs100

def IsCoreArithmeticEqPred1986 : Prop := CoreArithmeticStruct212 → ConvexMeasureNs100 → WittSubspaceNs58

def IsCoreArithmeticEqPred798 : Prop := CoreArithmeticStruct212 → IsMvpolyPolyCompactExistsPred → IsMeasurableCompactIntegralExistsPred → WittSubspaceNs58 → IsMvpolyPolyMeasurableExistsPred

def IsCoreArithmeticEqPred1976 : Prop := IsConvexMeasureEqPred240 → IsMvpolyPolyDerivNeZeroPred → ConvexMeasureNs414 → SchemeSetting

def IsCoreArithmeticEqPred2410 : Prop := IsLogExistsPred52 → IsMeasurableLePred

def IsSchemeEqPred8 : Prop := CoreArithmeticStruct212 → IsLogExistsPred52 → IsDerivLogNormLePred → IsLogExpNormLePred → SchemeSetting → IsMeasurableLePred → IsMvpolyPolyMeasurableExistsPred →
    ArtinGaloisDefsNs

def IsCoreArithmeticEqPred202 : Prop := IsLogExistsPred52 → IsMvpolyPolyMatrixExistsPred160 → ArtinGaloisDefsNs → IsNormExistsPred66

structure WittSubspaceNs1034 : Prop where
  combinatoricsGraphDef_614 : DiffSumStruct
  wittIdealDef_2 : IsCoreArithmeticEqPred1926
  val_fld_4756 : IsCoreArithmeticEqPred868
  val_fld_3868 : IsCoreArithmeticEqPred1366
  partition : IsSumExistsPred6
  monoSumDef_2 : IsCoreArithmeticEqPred1532
  val_fld_1342 : IsCoreArithmeticEqPred76
  val_fld_6620 : IsCoreArithmeticEqPred2402
  val_fld_5296 : IsCoreArithmeticEqPred2028
  cut : IsArtinGaloisEqPred1278
  integral_le_lem_24 : IsCoreArithmeticEqPred2954
  primePrimeDef_28 : IsLogExistsPred52
  density : IsLogExpNormLePred
  project : MatrixLinearMapsNs2
  val_fld_3196 : MatrixLinearStruct374
  diagonal : PlaquetteModels
  abelianHeightsDef_484 : WittSubspaceNs850
  val_fld_3282 : IsCoreArithmeticEqPred1424
  val_fld_1606 : IsCoreArithmeticEqPred2334
  val_fld_4122 : IsCoreArithmeticEqPred2368
  val_fld_1830 : IsCoreArithmeticEqPred1488
  decompose : IsCoreArithmeticEqPred130
  val_fld_6710 : IsCoreArithmeticEqPred2702
  val_fld_3674 : IsCoreArithmeticEqPred1642
  regular : IsMatrixLinearEqPred570
  matrixDef_922 : IsCoreArithmeticEqPred822
  combinatorics_graph_exists_lem_10 : CoreArithmeticNs2414
  convex_measure_exists_lem_262 : IsCoreArithmeticEqPred2062
  val_fld_3400 : IsCoreArithmeticEqPred2876
  val_fld_3230 : IsCoreArithmeticEqPred2880
  val_fld_1192 : IsCoreArithmeticEqPred1058
  limit : IsCoreArithmeticEqPred1986
  val_fld_260 : IsCoreArithmeticEqPred798
  core_arithmetic_le_lem_5394 : IsCoreArithmeticEqPred1976
  val_fld_6524 : IsCoreArithmeticEqPred2410
  extension : IsSchemeEqPred8
  core_arithmetic_eq_lem_19542 : IsCoreArithmeticEqPred202

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (val_fld_3118 : IsMatrixExistsPred148) (val_fld_860 : ConvexMeasureNs814)
    (val_fld_2626 : IsNormSumIntegralEqZeroPred) (val_fld_94 : IsDiffOnDiffIntegrableExistsPred2) (val_fld_2658 : IsMvpolyPolyDerivNeZeroPred) (val_fld_4658 : ConvexMeasureNs414)
    (val_fld_286 : IsMvpolyPolyMatrixExistsPred160) : ArtinGaloisDefsNs ∧ IsNormExistsPred66 := by
  have combinatoricsGraphDef_614 : DiffSumStruct := s.combinatoricsGraphDef_614
  have wittIdealDef_2 : PolynomialRingsNs544 := s.wittIdealDef_2 combinatoricsGraphDef_614
  have matrix_linear_eq_lem_7804 : ArtinGaloisNs206 := ⟨val_fld_3118, val_fld_860, combinatoricsGraphDef_614, wittIdealDef_2⟩
  have val_fld_4756 : IsIntegrableExpNormNeZeroPred := s.val_fld_4756 matrix_linear_eq_lem_7804 val_fld_2626
  have val_fld_3868 : IsIntegrableExpIntegralLePred := s.val_fld_3868 matrix_linear_eq_lem_7804 val_fld_4756
  have partition : IsSumExistsPred6 := s.partition
  have monoSumDef_2 : CoreArithmeticNs2462 := s.monoSumDef_2 matrix_linear_eq_lem_7804
  have val_fld_1342 : IsCompactExpExistsPred := s.val_fld_1342 matrix_linear_eq_lem_7804 monoSumDef_2
  have val_fld_6620 : ArtinGaloisNs2524 := s.val_fld_6620 matrix_linear_eq_lem_7804
  have val_fld_5296 : IsDerivLogNormLePred := s.val_fld_5296 matrix_linear_eq_lem_7804
  have cut : CutOutInWeight := s.cut matrix_linear_eq_lem_7804
  have integral_le_lem_24 : IsMvpolyPolyCompactExistsPred := s.integral_le_lem_24 matrix_linear_eq_lem_7804
  have primePrimeDef_28 : IsLogExistsPred52 := s.primePrimeDef_28
  have density : IsLogExpNormLePred := s.density
  have project : MatrixLinearMapsNs2 := s.project
  have val_fld_3196 : MatrixLinearStruct374 := s.val_fld_3196
  have diagonal : PlaquetteModels := s.diagonal
  have abelianHeightsDef_484 : IsMatrixLinearEqZeroPred26 := s.abelianHeightsDef_484 matrix_linear_eq_lem_7804
  have val_fld_3282 : IsConvexMeasureEqPred240 := s.val_fld_3282 matrix_linear_eq_lem_7804
  have val_fld_1606 : IsConvexMeasureEqPred86 := s.val_fld_1606 val_fld_3282
  have val_fld_4122 : IsContMatrixAbsExistsPred2 := s.val_fld_4122 matrix_linear_eq_lem_7804 val_fld_3282
  have h_step_hyp_14330 : CoreArithmeticStruct212 := ⟨matrix_linear_eq_lem_7804, val_fld_3282, val_fld_1606, val_fld_4122⟩
  have val_fld_1830 : IsIntegrableMeasurableExpLePred := s.val_fld_1830 h_step_hyp_14330 partition val_fld_3868
  have decompose : PolynomialRingsStruct276 := s.decompose h_step_hyp_14330 project
  have val_fld_6710 : IsContIntegrableMeasurableLePred := s.val_fld_6710
    h_step_hyp_14330 val_fld_1342 decompose val_fld_1830 abelianHeightsDef_484
  have val_fld_3674 : IsContMeasurableNormExistsPred := s.val_fld_3674 h_step_hyp_14330 val_fld_3196
  have regular : Regular2 := s.regular h_step_hyp_14330 val_fld_94
  have matrixDef_922 : IsPolynomialRingsExistsPred42 := s.matrixDef_922
    h_step_hyp_14330 val_fld_6620 val_fld_6710 val_fld_3674 regular
  have combinatorics_graph_exists_lem_10 : IsDiffOnDiffNormExistsPred2 := s.combinatorics_graph_exists_lem_10 h_step_hyp_14330 primePrimeDef_28
  have convex_measure_exists_lem_262 : ConvexMeasureNs2 := s.convex_measure_exists_lem_262 h_step_hyp_14330 primePrimeDef_28 cut val_fld_5296
  have val_fld_3400 : IsMeasurableNormAbsExistsPred := s.val_fld_3400
    h_step_hyp_14330 primePrimeDef_28 val_fld_5296 convex_measure_exists_lem_262 matrixDef_922
  have val_fld_3230 : IsMeasurableCompactIntegralExistsPred := s.val_fld_3230
    h_step_hyp_14330 primePrimeDef_28 val_fld_5296 combinatorics_graph_exists_lem_10 val_fld_3400
  have val_fld_1192 : ConvexMeasureNs100 := s.val_fld_1192 h_step_hyp_14330 diagonal
  have limit : WittSubspaceNs58 := s.limit h_step_hyp_14330 val_fld_1192
  have val_fld_260 : IsMvpolyPolyMeasurableExistsPred := s.val_fld_260 h_step_hyp_14330 integral_le_lem_24 val_fld_3230 limit
  have core_arithmetic_le_lem_5394 : SchemeSetting := s.core_arithmetic_le_lem_5394 val_fld_3282 val_fld_2658 val_fld_4658
  have val_fld_6524 : IsMeasurableLePred := s.val_fld_6524 primePrimeDef_28
  have extension : ArtinGaloisDefsNs := s.extension
    h_step_hyp_14330 primePrimeDef_28 val_fld_5296 density core_arithmetic_le_lem_5394 val_fld_6524 val_fld_260
  have core_arithmetic_eq_lem_19542 : IsNormExistsPred66 := s.core_arithmetic_eq_lem_19542 primePrimeDef_28 val_fld_286 extension
  exact ⟨extension, core_arithmetic_eq_lem_19542⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs144
