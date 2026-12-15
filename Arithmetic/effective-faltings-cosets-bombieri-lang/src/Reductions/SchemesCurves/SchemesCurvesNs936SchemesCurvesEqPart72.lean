import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves396
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves240
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves128
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs562
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_lem_966 : ClosedSchemeStruct.{u} := by
  intro k _ X X' q _ τ _ c h
  exact schemes_curves_prop_of_scheme_lem_556 q τ c h

theorem schemes_curves_prop_lem_752 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    SchemesCurvesStruct234.{u} := by
  intro k _ n m
  exact ⟨schemes_curves_prop_lem_544 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n m, schemes_curves_prop_lem_1252 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n m⟩

theorem schemes_curves_prop_lem_556 (WittSubspaceNs1056 : IdealSchemeStruct58.{u})
    (hAlg : SchemesCurvesNs956 WittSubspaceNs1056) (hw : SchemeStruct58 WittSubspaceNs1056) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (hcmp : ClosedSchemeStruct4.{u}) :
    (schemeDef_78 WittSubspaceNs1056 hw).SchemeStruct84 :=
  schemes_curves_prop_lem_110 WittSubspaceNs1056 hAlg hw polynomial_rings_eq_of_mvpoly_poly_lem_560 hcmp
    schemes_curves_eq_lem_966 (schemes_curves_prop_lem_752 polynomial_rings_eq_of_mvpoly_poly_lem_560)

end SchemesCurvesNs936

end
