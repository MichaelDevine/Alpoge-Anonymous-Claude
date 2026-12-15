import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart16
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyMvpoly
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSubsetPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves920
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart71
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeStruct68
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1064
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs48
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq70
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_scheme_lem_204 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    SchemesCurvesNs48 k Y p (schemesCurvesDef_658 k Y p) := by
  have hiso : IsSchemesCurvesPropPred50 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 :=
    schemes_curves_prop_lem_1240 schemesCurvesDef_586.{u}
      schemes_curves_prop_lem_1426
  have h_step_hyp_40010 : IsSchemesCurvesPropPred46 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 :=
    schemes_curves_prop_lem_1494 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770
  have h_step_hyp_6672 : IsSchemesCurvesPropPred14 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 schemes_curves_prop_lem_1338 :=
    schemes_curves_prop_lem_824
  show SchemesCurvesNs48 k Y p
    (schemesCurvesDef_98 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 schemes_curves_prop_lem_1338 k Y p)
  exact schemes_curves_prop_lem_154 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
    schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 schemes_curves_prop_lem_1338
    (schemes_curves_prop_lem_1672 schemesCurvesDef_586.{u}
      schemes_curves_eq_lem_790 schemes_curves_eq_lem_1326 schemes_curves_eq_lem_2028
      mvpoly_poly_eq_lem_1770)
    h_step_hyp_40010
    (schemes_curves_prop_lem_600 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770)
    h_step_hyp_6672
    (schemes_curves_prop_lem_386 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770)
    (schemes_curves_prop_lem_352 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770)
    (schemes_curves_prop_lem_1090 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 hiso h_step_hyp_40010
      schemes_curves_prop_lem_1338 h_step_hyp_6672)
    (schemes_curves_prop_lem_924 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770)
    (schemes_curves_prop_lem_258 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770)
    (schemes_curves_prop_lem_364 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770)
    schemes_curves_eq_lem_2910 schemes_curves_eq_lem_3982 k Y p

theorem schemes_curves_prop_lem_1086 :
    IsSchemesCurvesExistsPred40.{u} :=
  schemes_curves_prop_of_scheme_lem_766 schemesCurvesDef_586.{u}
    schemes_curves_eq_lem_1326 schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770
    schemes_curves_eq_lem_790
    schemes_curves_prop_lem_1316
    schemes_curves_prop_lem_1338
    schemes_curves_eq_lem_1444
    schemes_curves_prop_of_scheme_lem_204

theorem schemes_curves_prop_lem_760 :
    SchemeStruct44.{u} := by
  obtain ⟨R, hR, _, _⟩ := schemes_curves_prop_lem_1086.{u}
  intro k _ _ X f _ _ _
  exact ⟨(R k X f).top, (R k X f).schemesCurvesDef_12, (hR k X f).1, (hR k X f).2.1,
    (hR k X f).2.2.1, (hR k X f).2.2.2.1⟩

end SchemesCurvesNs936
