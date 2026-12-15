import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs504

theorem surj_prop_lem_26 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h : ∃ D : SchemesCurvesNs346.SchemesCurvesNs352 T,
      SchemesCurvesNs346.IdealStruct76 T D core_arithmetic_eq_lem_15176.val_fld_6262 (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T)) :
    Surjective (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
  have hc := (schemes_curves_prop_lem_1284 T core_arithmetic_eq_lem_15176 h).covers
  rw [schemes_curves_eq_lem_2752]
  exact surj_prop_of_scheme_lem_18 T.scheme (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 hc

end SchemesCurvesNs504

end SchemesCurvesNs936
