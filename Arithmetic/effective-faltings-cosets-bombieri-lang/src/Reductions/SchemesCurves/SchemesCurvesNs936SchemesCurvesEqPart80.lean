import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme102
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_lem_3704 : IsIdealSchemeEqPred10.{u} := by
  repeat intro _
  rename_i h
  exact schemes_curves_prop_of_ideal_scheme_lem_56 h

def schemesCurvesDef_550 (hres : SchemesCurvesNs810.{u}) : SchemesCurvesNs706.{u} where
  prop_fld_1768 := fun T alg j =>
    SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T alg j
  prop_fld_2174 := fun T rc => schemesCurvesDef_516 schemes_curves_prop_lem_244 T rc
  prop_fld_462 := fun T rc => SchemesCurvesNs346.IsAbsLePred4 schemes_curves_prop_lem_244 T rc

def schemesCurvesDef_532 (hres : SchemesCurvesNs810.{u})
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u}) : IdealSchemeStruct58.{u} :=
  (schemesCurvesDef_550 hres).schemesCurvesDef_118 h_integral_hyp_2

theorem schemes_curves_prop_lem_1382 (hres : SchemesCurvesNs810.{u})
    (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52) (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct10.{u} (schemesCurvesDef_550 hres)) :
    SchemesCurvesNs956 (schemesCurvesDef_532 hres h_integral_hyp_2) :=
  SchemesCurvesNs706.schemes_curves_prop_lem_1036 (schemesCurvesDef_550 hres) hB h_integral_hyp_2 h_eq_hyp_2418

end SchemesCurvesNs936

end
