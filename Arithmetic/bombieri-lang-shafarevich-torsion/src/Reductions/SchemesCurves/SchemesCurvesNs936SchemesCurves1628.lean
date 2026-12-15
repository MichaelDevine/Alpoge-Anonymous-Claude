import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936ChosenSchemesCurves1244
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs932

theorem schemes_curves_prop_lem_1628 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.injDef L f).CoreArithmeticModelNs := by
  have := hV.smooth
  have := hV.val_fld_6262
  have := hV.quasiCompact
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (schemesCurvesDef_646 T.base L f) :=
    h_step_hyp_41210 T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      val_fld_6262 := ?_
      val_fld_2740 := ?_
      one_le_mult := hV.one_le_mult
      quasiCompact := ?_
      smooth := ?_
      val_fld_1686 := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
  · exact hV.val_fld_2740.schemes_curves_prop_of_ideal_scheme_lem_542
      (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
  · exact schemes_curves_prop_of_scheme_lem_830 T.schemesCurvesDef_52 (CommRingCat.ofHom f)
  · exact schemes_curves_eq_of_ideal_scheme_lem_374 T.schemesCurvesDef_52 (CommRingCat.ofHom f) T.boundary hV.val_fld_1686

end SchemesCurvesNs932

end SchemesCurvesNs936
