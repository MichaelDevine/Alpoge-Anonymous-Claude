import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart28
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Irred16
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_582 {X Y : Scheme.{u}} (e : X ≅ Y) :
    schemeSchemeDef_8 X = schemeSchemeDef_8 Y := by
  have f : ↥X ≃ₜ ↥Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  rw [scheme_le_lem_16, scheme_le_lem_16, schemes_curves_eq_lem_3760 f]

theorem abs_lt_lem_302 : IsSchemesCurvesLePred44.{u} := by
  intro T hT s i
  induction i with
  | zero =>
      intro _
      exact le_of_eq (schemes_curves_eq_of_scheme_lem_582 s.toSchemesCurvesNs174.isoZero)
  | succ n ih =>
      intro hi
      have hlt : n < s.toSchemesCurvesNs174.length := hi
      have hn : n ≤ s.toSchemesCurvesNs174.length := Nat.le_of_lt hlt
      have hvalid := SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 ideal_scheme_eq_lem_54 hT s n hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (s.schemesCurvesDef_454 n) :=
        hvalid.val_fld_6262
      have hqc : AlgebraicGeometry.QuasiCompact (s.schemesCurvesDef_454 n) :=
        hvalid.quasiCompact
      have h_step_hyp_59650 : SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 n) (s.toSchemesCurvesNs174.center n) (s.boundary n) := by
        rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
        exact s.schemes_curves_subset_lem n hlt
      have hb : schemeSchemeDef_8 (s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1)) ≤ schemeSchemeDef_8 (s.toSchemesCurvesNs174.IsAbsEqPred4 n) :=
        schemes_curves_le_of_ideal_scheme_lem_70 (s.schemesCurvesDef_454 n) (s.toSchemesCurvesNs174.schemesCurvesDef_78 n)
          (s.toSchemesCurvesNs174.center n) (s.boundary n) h_step_hyp_59650
          (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hlt)
      exact le_trans hb (ih hn)

private theorem schemes_curves_eq_of_ideal_scheme_lem_1132 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    SchemesCurvesNs932.idealSchemeIdealDef E = idealIdealDef_16 E := by
  unfold SchemesCurvesNs932.idealSchemeIdealDef idealIdealDef_16
  apply List.filter_congr
  intro D _
  simp

namespace SchemesCurvesNs932

theorem schemes_curves_eq_lem_3484 : SchemesCurvesNs932.IsIdealEqPred16.{u} := by
  intro T E hV h_zmod_eq_hyp_14
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  have h : idealIdealDef_16 T.boundary = idealIdealDef_16 E := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_1132, ← schemes_curves_eq_of_ideal_scheme_lem_1132]
    exact (SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 T.boundary E).mp h_zmod_eq_hyp_14
  exact ⟨hV.charZero, hV.val_fld_6262, hV.val_fld_2740, hV.one_le_mult,
    hV.quasiCompact, hV.smooth,
    schemes_curves_prop_of_ideal_lem_384 T.schemesCurvesDef_52 T.boundary E h hV.val_fld_1686⟩

end SchemesCurvesNs932

end SchemesCurvesNs936

end
