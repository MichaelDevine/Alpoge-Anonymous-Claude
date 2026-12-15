import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_lem_376 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData) (m : ℕ) :
    IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal m =
      (schemesCurvesDef_180 T K f) ⁻¹' IsIdealAbsIdealIffPred2 T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  exact schemes_curves_eq_of_ideal_scheme_lem_880 T.schemesCurvesDef_52 (CommRingCat.ofHom f) T.ideal m

end SchemesCurvesNs936
