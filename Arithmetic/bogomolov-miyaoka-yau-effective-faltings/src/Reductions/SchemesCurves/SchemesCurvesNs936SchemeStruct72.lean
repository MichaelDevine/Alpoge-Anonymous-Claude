import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10Part2
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def SchemeStruct72 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
    (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → SchemesCurvesNs108 q []

theorem schemes_curves_eq_lem_1744 : SchemeStruct72.{u} := by
  intro k _ _ A q hq
  have : AlgebraicGeometry.Smooth q := hq
  exact ideal_prop_of_scheme_lem_2 q

theorem schemes_curves_prop_lem_862 (A : IdealSchemeStruct58.{u}) (h : SchemeStruct58 A) :
    (schemeDef_78 A h).SchemeStruct26 := by
  intro k _ _ Y p _ _ _ _ D i hi
  have hi' : i < ((D.schemesCurvesDef_384 A).schemesCurvesDef_326 (h k Y p D)).schemesCurvesDef_272.length := hi
  exact SchemesCurvesNs174.schemes_curves_ne_lem_44 _ hi'

theorem schemes_curves_eq_lem_266 (A : IdealSchemeStruct58.{u}) (h : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hw : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560) :
    (schemeDef_78 A h).schemesCurvesDef_410 (schemesCurvesDef_234 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560) =
      schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 hw := by
  funext k _ _ Y p _ _ _ _
  rw [SchemesCurvesNs868.schemes_curves_eq_of_scheme_lem_980, schemes_curves_eq_of_scheme_lem_546]
  exact schemes_curves_prop_of_scheme_lem_702 A h h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 hw k Y p

end SchemesCurvesNs936

end
