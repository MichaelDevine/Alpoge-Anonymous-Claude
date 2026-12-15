import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart72
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeStruct72
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme34
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyMatrix
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeSchemeStruct
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem schemes_curves_prop_lem_918 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    ClosedSchemeStruct6.{u} :=
  schemes_curves_prop_lem_1644 polynomial_rings_eq_of_mvpoly_poly_lem_560 schemes_curves_eq_lem_2982

theorem schemes_curves_prop_lem_66
    (A : IdealSchemeStruct58.{u})
    (hAlg : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_31298 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hex : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hcmp : ClosedSchemeStruct4.{u}) (hS : ClosedSchemeStruct6.{u}) :
    SchemeStruct90 (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex) := by
  have h := schemes_curves_prop_of_scheme_lem_554 (schemeDef_78 A hw)
    (schemesCurvesDef_852 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (schemes_curves_prop_lem_556 A hAlg hw polynomial_rings_eq_of_mvpoly_poly_lem_560 hcmp)
    (schemes_curves_prop_lem_454 A hAlg hw)
    (schemes_curves_prop_lem_862 A hw) hS polynomial_rings_eq_of_mvpoly_poly_lem_560 schemes_curves_eq_lem_1744
  rw [schemes_curves_eq_lem_890,
    schemes_curves_eq_lem_266 A hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex] at h
  exact h

theorem schemes_curves_prop_lem_926
    (A : IdealSchemeStruct58.{u})
    (hAlg : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_31298 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hex : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hcmp : ClosedSchemeStruct4.{u}) (hS : ClosedSchemeStruct6.{u}) :
    SchemeStruct36 (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex) := by
  have h := schemes_curves_prop_of_scheme_lem_158 (schemeDef_78 A hw)
    (schemesCurvesDef_852 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (schemes_curves_prop_lem_556 A hAlg hw polynomial_rings_eq_of_mvpoly_poly_lem_560 hcmp)
    (schemes_curves_prop_lem_454 A hAlg hw)
    (schemes_curves_prop_lem_862 A hw) hS polynomial_rings_eq_of_mvpoly_poly_lem_560 schemes_curves_eq_lem_1744
  rw [schemes_curves_eq_lem_890,
    schemes_curves_eq_lem_266 A hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex] at h
  exact h

theorem schemes_curves_prop_lem_988 (A : IdealSchemeStruct58.{u})
    (hAlg : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_31298 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hex : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hcmp : ClosedSchemeStruct4.{u}) :
    SchemeStruct90 (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex) :=
  schemes_curves_prop_lem_66 A hAlg hw h_eq_hyp_2418 h_step_hyp_31298
    polynomial_rings_eq_of_mvpoly_poly_lem_560 hex hcmp (schemes_curves_prop_lem_918 polynomial_rings_eq_of_mvpoly_poly_lem_560)

theorem schemes_curves_prop_lem_1434 (A : IdealSchemeStruct58.{u})
    (hAlg : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_31298 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hex : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hcmp : ClosedSchemeStruct4.{u}) :
    SchemeStruct36 (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex) :=
  schemes_curves_prop_lem_926 A hAlg hw h_eq_hyp_2418 h_step_hyp_31298
    polynomial_rings_eq_of_mvpoly_poly_lem_560 hex hcmp (schemes_curves_prop_lem_918 polynomial_rings_eq_of_mvpoly_poly_lem_560)

theorem schemes_curves_prop_lem_936 (A : IdealSchemeStruct58.{u})
    (hAlg : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_31298 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hex : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hcmp : ClosedSchemeStruct4.{u}) :
    SchemeStruct76 (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex) := by
  have h := schemes_curves_prop_of_scheme_lem_78 (schemeDef_78 A hw)
    (schemesCurvesDef_852 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (schemes_curves_prop_lem_556 A hAlg hw polynomial_rings_eq_of_mvpoly_poly_lem_560 hcmp)
    (schemes_curves_prop_lem_1432 A hAlg hw) schemes_curves_eq_lem_1744
  rw [schemes_curves_eq_lem_890,
    schemes_curves_eq_lem_266 A hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex] at h
  exact h

theorem schemes_curves_prop_of_scheme_lem_232 (A : IdealSchemeStruct58.{u})
    (hAlg : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_31298 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hex : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hcmp : ClosedSchemeStruct4.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_934] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_934]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ polynomial_rings_eq_lem_6492 = polynomial_rings_eq_lem_934) :
    SchemesCurvesNs566 u (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex k V polynomial_rings_eq_lem_934)
      (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex k Y polynomial_rings_eq_lem_6492) := by
  have h := schemes_curves_prop_of_scheme_lem_294 (schemeDef_78 A hw)
    (schemesCurvesDef_852 h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (schemes_curves_prop_lem_556 A hAlg hw polynomial_rings_eq_of_mvpoly_poly_lem_560 hcmp)
    (schemes_curves_prop_lem_454 A hAlg hw)
    (schemes_curves_prop_lem_862 A hw)
    (schemes_curves_prop_lem_918 polynomial_rings_eq_of_mvpoly_poly_lem_560) polynomial_rings_eq_of_mvpoly_poly_lem_560 schemes_curves_eq_lem_1744
    k Y V polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934 u r hu
  rw [schemes_curves_eq_lem_890] at h
  rw [← schemes_curves_eq_lem_266 A hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex,
    SchemesCurvesNs868.schemes_curves_eq_of_scheme_lem_980, SchemesCurvesNs868.schemes_curves_eq_of_scheme_lem_980]
  exact h

end SchemesCurvesNs936
