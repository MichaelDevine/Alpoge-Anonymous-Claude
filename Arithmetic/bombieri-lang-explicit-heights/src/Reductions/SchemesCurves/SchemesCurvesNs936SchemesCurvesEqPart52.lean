import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLe48
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_supp_lem_22
    (T : SchemesCurvesNs932.{u}) (_hT : T.CoreArithmeticModelNs) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : SchemesCurvesNs742 π Z)
    (x' : X') (hx' : x' ∉ (idealIdealSchemeDef_24 π Z).support)
    (A : T.scheme.IdealSheafData) :
    idealIdealDef_62 (A.comap π) x' = idealIdealDef_62 A (π.base x') := by
  have hx : π.base x' ∉ Z.support := by
    intro hc
    apply hx'
    rw [schemes_curves_eq_of_ideal_scheme_lem_404]
    exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hc
  have : IsIso (π.stalkMap x') := schemes_curves_prop_of_ideal_supp_lem_86 π Z hπ x' hx
  exact schemes_curves_eq_of_ideal_scheme_lem_958 π A x'

end SchemesCurvesNs936
