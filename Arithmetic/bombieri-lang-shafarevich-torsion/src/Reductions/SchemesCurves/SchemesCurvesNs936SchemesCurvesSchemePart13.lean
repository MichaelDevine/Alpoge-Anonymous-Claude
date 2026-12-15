import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart7
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs932

theorem schemes_curves_prop_of_scheme_lem_868 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q]
    (hq : h ≫ T.schemesCurvesDef_52 = q) :
    (T.schemeDef_36 Y q h).CoreArithmeticModelNs := by
  have := hV.charZero
  have := hV.smooth
  have := hV.val_fld_6262
  have hqc : AlgebraicGeometry.QuasiCompact q := inferInstance
  subst hq
  have : AlgebraicGeometry.Smooth (h ≫ T.schemesCurvesDef_52) := inferInstance
  have : AlgebraicGeometry.Flat h := inferInstance
  refine ⟨hV.charZero, ?_, ?_, hV.one_le_mult, hqc, ?_, ?_⟩
  · show AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.schemesCurvesDef_52)
    infer_instance
  · exact hV.val_fld_2740.schemes_curves_prop_of_ideal_scheme_lem_542 h
  · show AlgebraicGeometry.Smooth (h ≫ T.schemesCurvesDef_52)
    infer_instance
  · exact schemes_curves_eq_of_ideal_lem_64 T.schemesCurvesDef_52 h T.boundary hV.val_fld_1686

end SchemesCurvesNs932

end SchemesCurvesNs936
