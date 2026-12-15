import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

namespace Arithmetic2.AllDegreesForm

structure CoreArithmeticStruct184 : Prop where
  code : InfPlaceFinrankLogStruct6
  derivAbsDef_16 : FinrankLogExpStruct4
  denominator : FinrankLogSumStruct
  finite : ExpAbsStruct8
  infinite : FinrankLogExpStruct2
  kernel : IsMatrixAbsSumExistsPred
  mvpolyPolyDef_368 : IsMvpolyPolyIdealEqPred26
  core_arithmetic_eq_lem_8050 : ExpStruct24
  extend : ExpAbsStruct
  value : FinrankExpStruct
  generators : IsWittSubspaceEqPred908
  sumDef_50 : IsWittSubspaceEqPred378
  maximal : IsMvpolyPolyIdealExistsPred28
  val_fld_206 : IsWittSubspaceEqPred116
  power : IsWittSubspaceEqPred1040
  symbol : IsWittSubspaceEqPred1416
  val_fld_1068 : IsWittSubspaceEqPred1346
  mvpoly_poly_ideal_eq_zero_lem_10 : IsWittSubspaceEqPred420
  matrix_linear_eq_lem_10358 : WittSubspaceStruct246
  presentation : IsWittSubspaceEqPred494
  data : IsWittSubspaceEqPred842

theorem core_arithmetic_eq_lem_20066 (h : CoreArithmeticStruct184) : CoreArithmeticStruct464 :=
  h.data (h.presentation (h.mvpolyPolyDef_368 h.code h.derivAbsDef_16 h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.core_arithmetic_eq_lem_8050
    (h.mvpoly_poly_ideal_eq_zero_lem_10 h.core_arithmetic_eq_lem_8050 (h.symbol h.core_arithmetic_eq_lem_8050 h.value (h.generators h.core_arithmetic_eq_lem_8050 h.value) (h.sumDef_50 h.core_arithmetic_eq_lem_8050 h.value)
      (h.power (h.val_fld_206 h.maximal))) (h.val_fld_1068 h.core_arithmetic_eq_lem_8050))
    h.matrix_linear_eq_lem_10358

end Arithmetic2.AllDegreesForm
