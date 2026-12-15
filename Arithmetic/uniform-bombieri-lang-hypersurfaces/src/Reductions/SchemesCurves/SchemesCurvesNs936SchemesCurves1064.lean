import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart15
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936Lt66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1408
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart61
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme38
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart9
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme98
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqPred18
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq22
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1490
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme102
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart15
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyMvpoly
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs48

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_lem_1064 :
    (schemesCurvesDef_550 schemes_curves_eq_lem_3930.{u}).CoreArithmeticStruct52 :=
  schemes_curves_prop_lem_802 schemes_curves_eq_lem_3930

noncomputable abbrev schemesCurvesDef_586 : IdealSchemeStruct58.{u} :=
  schemesCurvesDef_532 schemes_curves_eq_lem_3930 schemes_curves_eq_lem_1328.{u}

theorem schemes_curves_prop_lem_1240 (A : IdealSchemeStruct58.{u}) (h : SchemeStruct18.{u} A) :
    IsSchemesCurvesPropPred50.{u} A schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _ i hi
  exact h k Y polynomial_rings_eq_lem_6492
    (schemeDef_188 schemes_curves_eq_lem_1326 schemes_curves_eq_lem_2028
      mvpoly_poly_eq_lem_1770 k Y polynomial_rings_eq_lem_6492) i hi

theorem schemes_curves_prop_lem_360 :
    SchemesCurvesNs368.SchemeStruct52 SchemesCurvesNs368.idealSchemeDef_98.{u} schemesCurvesDef_586.{u} := by
  have h : SchemesCurvesNs368.IsIdealSchemeMemPred.{u} = SchemesCurvesNs368.idealSchemeDef_98.{u} := by
    funext X T
    rw [SchemesCurvesNs368.ideal_scheme_eq_lem_12]
    rfl
  have h2 := SchemesCurvesNs368.schemes_curves_prop_lem_1564 schemesCurvesDef_586.{u}
  rwa [h] at h2

theorem schemes_curves_prop_lem_1426 :
    SchemeStruct18.{u} schemesCurvesDef_586.{u} :=
  SchemesCurvesNs368.schemes_curves_prop_lem_1018 SchemesCurvesNs368.irred_scheme_mem_lem.{u}
    schemes_curves_eq_lem_3930.{u} schemes_curves_prop_lem_1064 schemes_curves_eq_lem_1328.{u}
    schemes_curves_prop_lem_360.{u}

theorem schemes_curves_prop_lem_1316 :
    SchemeStruct58 schemesCurvesDef_586.{u} :=
  schemes_curves_prop_lem_354 schemesCurvesDef_586.{u}
    schemes_curves_prop_lem_1426

theorem schemes_curves_prop_lem_1338 :
    IsSchemesCurvesPropPred68 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 :=
  schemes_curves_prop_lem_916 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
    schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770
    (schemes_curves_prop_lem_1240 schemesCurvesDef_586.{u}
      schemes_curves_prop_lem_1426)
    (schemes_curves_prop_lem_414 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770)
    schemes_curves_eq_lem_3930

theorem schemes_curves_eq_lem_790 : SchemesCurvesNs956 schemesCurvesDef_586.{u} :=
  schemes_curves_prop_lem_1382 schemes_curves_eq_lem_3930 schemes_curves_prop_lem_1064
    schemes_curves_eq_lem_1328
    (schemes_curves_prop_lem_1288 (schemesCurvesDef_550 schemes_curves_eq_lem_3930) schemes_curves_prop_lem_1064)

noncomputable def schemesCurvesDef_658 : SchemesCurvesNs402.{u} :=
  schemesCurvesDef_98 schemesCurvesDef_586.{u} schemes_curves_eq_lem_1326
    schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 schemes_curves_prop_lem_1338

end SchemesCurvesNs936
