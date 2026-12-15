import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart79
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs122

theorem SchemesCurvesNs648.schemes_curves_prop_of_ideal_scheme_lem_6 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.schemeDef_92 Y k' q g).CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), idealIdealDef_62 (A.comap g) y = idealIdealDef_62 A (g y)) :
    SchemesCurvesNs648 T Y k' q g := by
  refine ⟨?_, ?_, ?_, h_step_hyp_30152⟩
  · exact fun J 𝒞 h𝒞 complex_analytic_eq_lem_858 => h_step_hyp_854.schemes_curves_prop_of_scheme_lem_244 T hT Y k' q g hT' J 𝒞 h𝒞 complex_analytic_eq_lem_858
  · exact fun J => h_step_hyp_854.schemes_curves_exists_of_scheme_lem_30 T hT Y k' q g hT' J
  · exact fun J => h_step_hyp_854.schemes_curves_exists_of_scheme_lem_32 T hT Y k' q g hT' J

theorem SchemesCurvesNs648.schemes_curves_prop_of_scheme_lem_84 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth g] (_hq : g ≫ T.schemesCurvesDef_52 = q)
    (hT' : (T.schemeDef_36 Y q g).CoreArithmeticModelNs) :
    SchemesCurvesNs648 T Y T.base q g := by
  have : AlgebraicGeometry.Flat g := inferInstance
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.smooth
  have zmodDef_48 : (T.schemeDef_92 Y T.base q g).CoreArithmeticModelNs := by
    rw [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1014]
    exact hT'
  refine SchemesCurvesNs648.schemes_curves_prop_of_ideal_scheme_lem_6 h_step_hyp_854 T hT Y T.base q g zmodDef_48 ?_
  intro A y
  exact schemes_curves_eq_of_ideal_scheme_lem_772 T.base T.schemesCurvesDef_52 g A y

theorem schemes_curves_prop_lem_1138 (h_step_hyp_854 : SchemesCurvesNs584.{u}) :
    IsSchemeEqZeroPred.{u} := by
  refine schemes_curves_prop_of_scheme_lem_576 h_step_hyp_854 ?_
  intro T hT Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq hT'
  have : AlgebraicGeometry.Smooth h := polynomial_rings_eq_of_mvpoly_poly_lem_560
  exact SchemesCurvesNs648.schemes_curves_prop_of_scheme_lem_84 h_step_hyp_854 T hT.valid Y q h hq hT'.valid

theorem schemes_curves_prop_lem_356 (h_step_hyp_854 : SchemesCurvesNs584.{u}) :
    IsSchemeEqZeroPred2.{u} :=
  schemes_curves_eq_lem_902 (schemes_curves_prop_lem_1138 h_step_hyp_854)

end SchemesCurvesNs122

end SchemesCurvesNs936

end
