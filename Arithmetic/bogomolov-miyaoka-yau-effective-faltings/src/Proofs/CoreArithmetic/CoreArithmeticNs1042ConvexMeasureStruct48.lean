import Proofs.CoreArithmetic.CoreArithmeticNs2162CoreArithmeticExists

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
open Genus.ArtinGaloisNs2220

structure ConvexMeasureStruct48 : Prop where
  val_fld_4028 : IsContExistsPred10
  cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20
  core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500
  val_fld_2182 : PolynomialRingsStruct124
  val_fld_1510 : IsSchemesCurvesExistsPred150
  val_fld_3282 : IsConvexMeasureEqPred240
  val_fld_2780 : IsCoreArithmeticExistsPred136
  val_fld_4072 : CoreArithmeticNs3958
  val_fld_2966 : InjStruct42
  val_fld_4426 : IsCoreArithmeticExistsPred220

def IsCoreArithmeticEqPred1364 : Prop := ConvexMeasureStruct48 → IsCoreArithmeticExistsPred86

def IsCoreArithmeticEqPred1816 : Prop := ConvexMeasureStruct48 → IsCoreArithmeticLtPred6

def IsCoreArithmeticEqPred2452 : Prop := ConvexMeasureStruct48 → IsCoreArithmeticLtPred6 → IsCoreArithmeticExistsPred440

def IsCoreArithmeticEqPred778 : Prop := ConvexMeasureStruct48 → IsCoreArithmeticExistsPred440 → IsValIffPred18

def IsCoreArithmeticEqPred1358 : Prop := ConvexMeasureStruct48 → IsValExistsPred38

def IsCoreArithmeticEqPred1792 : Prop := ConvexMeasureStruct48 → IsCoreArithmeticExistsPred224

def IsCoreArithmeticEqPred438 : Prop := ConvexMeasureStruct48 → IsCoreArithmeticExistsPred86 → IsCoreArithmeticLtPred6 → IsCoreArithmeticExistsPred440 → IsValIffPred18 → IsValExistsPred38 →
    IsCoreArithmeticExistsPred224 → IsPolynomialRingsLtPred78

structure WittSubspaceNs1034 : Prop where
  val_fld_1144 : IsCoreArithmeticEqPred1364
  val_fld_1096 : IsCoreArithmeticEqPred1816
  val_fld_1748 : IsCoreArithmeticEqPred2452
  val_fld_2764 : IsCoreArithmeticEqPred778
  val_fld_6748 : IsCoreArithmeticEqPred1358
  val_fld_3102 : IsCoreArithmeticEqPred1792
  core_arithmetic_prop_lem_2468 : IsCoreArithmeticEqPred438

theorem WittSubspaceNs1034.top (h : WittSubspaceNs1034) (mvpoly_poly_eventually_lem_40 : ConvexMeasureStruct48) : IsPolynomialRingsLtPred78 := by
  have val_fld_1144 : IsCoreArithmeticExistsPred86 := h.val_fld_1144 mvpoly_poly_eventually_lem_40
  have val_fld_1096 : IsCoreArithmeticLtPred6 := h.val_fld_1096 mvpoly_poly_eventually_lem_40
  have val_fld_1748 : IsCoreArithmeticExistsPred440 := h.val_fld_1748 mvpoly_poly_eventually_lem_40 val_fld_1096
  have val_fld_2764 : IsValIffPred18 := h.val_fld_2764 mvpoly_poly_eventually_lem_40 val_fld_1748
  have val_fld_6748 : IsValExistsPred38 := h.val_fld_6748 mvpoly_poly_eventually_lem_40
  have val_fld_3102 : IsCoreArithmeticExistsPred224 := h.val_fld_3102 mvpoly_poly_eventually_lem_40
  have core_arithmetic_prop_lem_2468 : IsPolynomialRingsLtPred78 := h.core_arithmetic_prop_lem_2468 mvpoly_poly_eventually_lem_40 val_fld_1144 val_fld_1096 val_fld_1748 val_fld_2764
    val_fld_6748 val_fld_3102
  exact core_arithmetic_prop_lem_2468

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
