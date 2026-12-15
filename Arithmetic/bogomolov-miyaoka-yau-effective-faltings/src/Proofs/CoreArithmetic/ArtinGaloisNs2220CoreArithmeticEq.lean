import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticNs3974

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)

def IsCoreArithmeticEqPred512 : Prop := IsConvexMeasureEqPred240 → IsCoreArithmeticExistsPred136

def IsCoreArithmeticEqPred1580 : Prop := IsAnalyticNatDegNormEventuallyPred → IsSeparableProdEventuallyPred → IsConvexMeasureEqPred240 → IsCoreArithmeticExistsPred518

def IsCoreArithmeticEqPred2198 : Prop := ConvexMeasureNs20 → InjStruct42

def IsCoreArithmeticEqPred1896 : Prop := ConvexMeasureNs20 → IsConvexMeasureEqPred240 → CoreArithmeticNs3958 → InjStruct42 → IsCoreArithmeticExistsPred156

def IsCoreArithmeticEqPred890 : Prop := ConvexMeasureNs20 → IsCoreArithmeticExistsPred518 → IsCoreArithmeticExistsPred220

def IsMatrixLinearEqPred1590 : Prop := ConvexMeasureNs20 → IsCoreArithmeticExistsPred220 → WittSubspaceWeightsNs4

def IsCoreArithmeticEqPred8 : Prop := WittSubspaceWeightsNs4 → PolynomialRingsNs10

def IsCoreArithmeticEqPred1810 : Prop := ConvexMeasureNs20 → IsValExistsPred118

def IsCoreArithmeticEqPred1526 : Prop := ConvexMeasureNs20 → IsCoreArithmeticExistsPred494

def IsCoreArithmeticEqPred438 : Prop := IsContExistsPred10 → ConvexMeasureNs20 → IsSchemesCurvesExistsPred150 → IsConvexMeasureEqPred240 → IsCoreArithmeticExistsPred136 → IsCoreArithmeticExistsPred156 → IsCoreArithmeticExistsPred220 → WittSubspaceWeightsNs4 → PolynomialRingsNs10 → IsValExistsPred118 → IsCoreArithmeticExistsPred494 → IsPolynomialRingsLtPred78

structure WittSubspaceNs1034 : Prop where
  val_fld_1510 : IsSchemesCurvesExistsPred150
  val_fld_3282 : IsConvexMeasureEqPred240
  val_fld_2780 : IsCoreArithmeticEqPred512
  val_fld_2178 : IsCoreArithmeticEqPred1580
  val_fld_4072 : CoreArithmeticNs3958
  val_fld_2966 : IsCoreArithmeticEqPred2198
  val_fld_2896 : IsCoreArithmeticEqPred1896
  val_fld_4426 : IsCoreArithmeticEqPred890
  forms : IsMatrixLinearEqPred1590
  size : IsCoreArithmeticEqPred8
  val_fld_6384 : IsCoreArithmeticEqPred1810
  val_fld_4312 : IsCoreArithmeticEqPred1526
  core_arithmetic_prop_lem_2468 : IsCoreArithmeticEqPred438

theorem core_arithmetic_prop_lem_3932 (val_fld_4028 : IsContExistsPred10) (cells : ConvexMeasureNs20) (val_fld_896 : IsAnalyticNatDegNormEventuallyPred) (core_arithmetic_eq_lem_14054 : IsSeparableProdEventuallyPred) (h : WittSubspaceNs1034) :
    IsPolynomialRingsLtPred78 := by
  have val_fld_1510 : IsSchemesCurvesExistsPred150 := h.val_fld_1510
  have val_fld_3282 : IsConvexMeasureEqPred240 := h.val_fld_3282
  have val_fld_2780 : IsCoreArithmeticExistsPred136 := h.val_fld_2780 val_fld_3282
  have val_fld_2178 : IsCoreArithmeticExistsPred518 := h.val_fld_2178 val_fld_896 core_arithmetic_eq_lem_14054 val_fld_3282
  have val_fld_4072 : CoreArithmeticNs3958 := h.val_fld_4072
  have val_fld_2966 : InjStruct42 := h.val_fld_2966 cells
  have val_fld_2896 : IsCoreArithmeticExistsPred156 := h.val_fld_2896 cells val_fld_3282 val_fld_4072 val_fld_2966
  have val_fld_4426 : IsCoreArithmeticExistsPred220 := h.val_fld_4426 cells val_fld_2178
  have forms : WittSubspaceWeightsNs4 := h.forms cells val_fld_4426
  have size : PolynomialRingsNs10 := h.size forms
  have val_fld_6384 : IsValExistsPred118 := h.val_fld_6384 cells
  have val_fld_4312 : IsCoreArithmeticExistsPred494 := h.val_fld_4312 cells
  have core_arithmetic_prop_lem_2468 : IsPolynomialRingsLtPred78 := h.core_arithmetic_prop_lem_2468 val_fld_4028 cells val_fld_1510 val_fld_3282 val_fld_2780 val_fld_2896 val_fld_4426 forms size val_fld_6384 val_fld_4312
  exact core_arithmetic_prop_lem_2468

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
