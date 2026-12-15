import Proofs.MatrixLinear.KDefsAbsNeZero
import Proofs.CoreArithmetic.KCoreArithmeticStruct396

namespace ProjectiveVarieties.K

structure CoreArithmeticStruct478 : Prop extends PolynomialRingsLinearNs where
  val_fld_4424 : SmoothHypersurfaces.PolynomialRingsStruct350
  schemes_curves_eq_lem_248 : SmoothHypersurfaces.CoreArithmeticNs50
  val_fld_6454 : SmoothHypersurfaces.PolynomialRingsStruct176
  val_fld_2244 : SmoothHypersurfaces.SumStruct32
  val_fld_1766 : SmoothHypersurfaces.PolynomialRingsStruct120
  matrix_linear_mem_of_val_lem : ProjectiveVarieties.ValStruct42
  val_fld_3980 : ProjectiveVarieties.IsArtinGaloisEqPred2126
  val_fld_6650 : ProjectiveVarieties.IsArtinGaloisMemPred12
  artin_galois_prop_lem_1672 : ProjectiveVarieties.ComplexAnalyticNs154
  rings : ProjectiveVarieties.SchemesCurvesNs112
  val_fld_5226 : ProjectiveVarieties.PolynomialRingsNs858
  val_fld_6236 : B.PolynomialRingsStruct306
  matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60
  val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654
  val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558
  val_exists_lem_172 : UniformBounds.IsCardValIffPred
  rel : UniformBounds.MvpolyPolyStruct108
  sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144
  pow : UniformBounds.ArtinGaloisStruct596
  eta : UniformBounds.IsPolyEqPred8
  polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2
  deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred
  core_arithmetic_eq_lem_10920 : UniformBounds.IsMatrixLinearExistsPred566
  core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850
  matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4
  core_arithmetic_eq_lem_17810 : UniformBounds.IsProdExistsPred8
  matrix_linear_eq_lem_5334 : UniformBounds.IsSumProdExistsPred12
  val_exists_lem_48 : ArtinGaloisNs928.IsValExistsPred42

structure CoreArithmeticStruct436 : Prop where
  fields : CoreArithmeticStruct478 → ArtinGaloisNs2148
  abelianHeightsDef_314 : CoreArithmeticStruct478 → IsMatrixLinearExistsPred370
  atlas : CoreArithmeticStruct478 → ArtinGaloisNs2148 → MatrixLinearNs52
  val_fld_3196 : CoreArithmeticStruct478 → MatrixLinearStruct374
  val_fld_3568 : CoreArithmeticStruct478 → ExpValStruct
  germ : CoreArithmeticStruct478 → Germ
  matrix_linear_eq_lem_10358 : CoreArithmeticStruct478 → MatrixLinearNs52 → MatrixLinearStruct374 → ExpValStruct → Germ → WittSubspaceStruct246
  positive : CoreArithmeticStruct478 → IsMvpolyPolySumNeZeroPred
  val_fld_5306 : CoreArithmeticStruct478 → IsMatrixExistsPred186
  IsAbsExistsPred204 : CoreArithmeticStruct478 → ConvexMeasureNs280
  val_fld_5310 : CoreArithmeticStruct478 → FinrankSubmoduleStruct22
  count : CoreArithmeticStruct478 → FinrankSubmoduleStruct22 → Count2
  constants : CoreArithmeticStruct478 → WittSubspaceNs54
  restrict : CoreArithmeticStruct478 → CoreArithmeticNs102
  val_fld_398 : CoreArithmeticStruct478 → IsMatrixLinearEqPred248
  val_fld_4260 : CoreArithmeticStruct478 → IsMatrixLinearExistsPred378
  val_fld_3256 : CoreArithmeticStruct478 → IsMatrixLinearExistsPred180
  polynomial_rings_eq_lem_2196 : CoreArithmeticStruct478 → IsMatrixLinearEqPred1956
  diagonal : CoreArithmeticStruct478 → IsMatrixLinearExistsPred378 → IsMatrixLinearExistsPred180 → IsMatrixLinearEqPred1956 → PlaquetteModels
  contra : CoreArithmeticStruct478 → IsMatrixLinearEqZeroPred30
  core_arithmetic_eq_lem_7042 : CoreArithmeticStruct478 → WittSubspaceStruct246 → IsMvpolyPolySumNeZeroPred → IsMatrixExistsPred186 → ConvexMeasureNs280 → Count2 → WittSubspaceNs54 → CoreArithmeticNs102 → IsMatrixLinearEqPred248 → PlaquetteModels → IsMatrixLinearEqZeroPred30 → AbsStruct40
  val_fld_5362 : CoreArithmeticStruct478 → ArtinGaloisNs2148 → IsMatrixLinearExistsPred370 → IsValAbsExistsPred10
  combinatorics_graph_eq_lem_2160 : CoreArithmeticStruct478 → ArtinGaloisNs2148 → IsMatrixLinearExistsPred370 → CombinatoricsGraphNs168
  mvpolyPolyMvpolyDef_102 : CoreArithmeticStruct478 → ArtinGaloisNs2148 → MatrixLinearStruct46
  val_fld_2316 : CoreArithmeticStruct478 → IsMatrixLinearEqPred248 → AbsStruct40 → IsValAbsExistsPred10 → CombinatoricsGraphNs168 → MatrixLinearStruct46 → MatrixValAbsStruct
  toFrame : CoreArithmeticStruct478 → MatrixValAbsStruct → ValAbsStruct4

theorem matrix_linear_prop_lem_2180 (o : CoreArithmeticStruct478) (q : CoreArithmeticStruct436) : AbsStruct40 ∧ ValAbsStruct4 :=
  have h_eq_hyp_1172 := q.fields o
  have h_eq_hyp_8158 := q.abelianHeightsDef_314 o
  have h_eq_hyp_7470 := q.atlas o h_eq_hyp_1172
  have h_eq_hyp_692 := q.val_fld_3196 o
  have h_eq_hyp_220 := q.val_fld_3568 o
  have h_eq_hyp_6574 := q.germ o
  have h_eq_hyp_4760 := q.matrix_linear_eq_lem_10358 o h_eq_hyp_7470 h_eq_hyp_692 h_eq_hyp_220 h_eq_hyp_6574
  have h_eq_hyp_2562 := q.positive o
  have h_eq_hyp_8332 := q.val_fld_5306 o
  have h_eq_hyp_6892 := q.IsAbsExistsPred204 o
  have h_eq_hyp_8052 := q.val_fld_5310 o
  have h_eq_hyp_3940 := q.count o h_eq_hyp_8052
  have h_eq_hyp_4724 := q.constants o
  have h_eq_hyp_1572 := q.restrict o
  have h_eq_hyp_8218 := q.val_fld_398 o
  have h_eq_hyp_794 := q.val_fld_4260 o
  have h_eq_hyp_4526 := q.val_fld_3256 o
  have h_eq_hyp_8242 := q.diagonal o h_eq_hyp_794 h_eq_hyp_4526 (q.polynomial_rings_eq_lem_2196 o)
  have h_eq_hyp_2842 := q.contra o
  have h_eq_hyp_5232 := q.core_arithmetic_eq_lem_7042 o h_eq_hyp_4760 h_eq_hyp_2562 h_eq_hyp_8332 h_eq_hyp_6892 h_eq_hyp_3940 h_eq_hyp_4724 h_eq_hyp_1572 h_eq_hyp_8218 h_eq_hyp_8242 h_eq_hyp_2842
  have h_eq_hyp_6004 := q.val_fld_5362 o h_eq_hyp_1172 h_eq_hyp_8158
  have h_eq_hyp_3162 := q.combinatorics_graph_eq_lem_2160 o h_eq_hyp_1172 h_eq_hyp_8158
  have h_eq_hyp_2076 := q.mvpolyPolyMvpolyDef_102 o h_eq_hyp_1172
  have h_eq_hyp_230 := q.val_fld_2316 o h_eq_hyp_8218 h_eq_hyp_5232 h_eq_hyp_6004 h_eq_hyp_3162 h_eq_hyp_2076
  have h_eq_hyp_1100 := q.toFrame o h_eq_hyp_230
  ⟨h_eq_hyp_5232, h_eq_hyp_1100⟩

end ProjectiveVarieties.K
