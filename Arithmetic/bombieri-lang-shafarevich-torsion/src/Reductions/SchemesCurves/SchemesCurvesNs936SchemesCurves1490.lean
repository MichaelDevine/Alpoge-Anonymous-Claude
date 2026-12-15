import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs838
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq22
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1362
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves384
import Reductions.SchemesCurves.SchemesCurvesNs358SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem schemes_curves_prop_lem_1490
    (hres : SchemesCurvesNs810.{u})
    (log_height_le_lem_26 : SchemesCurvesNs70.SchemesCurvesNs838 hres)
    (hG : SchemesCurvesNs656.{u}) :
    (schemesCurvesDef_550 hres).CoreArithmeticStruct52 where
  prop_fld_1842 := schemes_curves_le_lem_444 hres log_height_le_lem_26
  prop_fld_1280 := schemes_curves_le_lem_282 hres log_height_le_lem_26
  prop_fld_1680 := fun n A L hspec =>
    SchemesCurvesNs158.schemes_curves_le_lem_122 hG hres n A L hspec
  prop_fld_2306 := SchemesCurvesNs358.schemes_curves_le_lem_190 hres

theorem schemes_curves_prop_lem_802
    (hres : SchemesCurvesNs810.{u}) :
    (schemesCurvesDef_550 hres).CoreArithmeticStruct52 :=
  schemes_curves_prop_lem_1490 hres
    (schemes_curves_prop_lem_466 hres)
    schemes_curves_le_lem_466.{u}

end SchemesCurvesNs936
