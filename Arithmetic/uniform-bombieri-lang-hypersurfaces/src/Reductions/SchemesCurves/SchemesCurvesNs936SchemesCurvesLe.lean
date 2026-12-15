import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem schemes_curves_le_lem_106 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) (s : T.ArtinGaloisNs56) :
    ∀ (i : ℕ), i ≤ s.toSchemesCurvesNs174.length →
      ∀ x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (T.mult : ℕ∞) := by
  have : CharZero T.base := hT.charZero
  intro i
  induction i with
  | zero =>
      intro _ x
      have : AlgebraicGeometry.IsOpenImmersion s.toSchemesCurvesNs174.isoZero.hom := inferInstance
      rw [s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, schemes_curves_eq_of_ideal_scheme_lem_672]
      exact h_step_hyp_30152 _
  | succ n ih =>
      intro hn x
      have hn' : n < s.toSchemesCurvesNs174.length := hn
      have h_eq_hyp_6674 := ih (le_of_lt hn')
      have hno : AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1)) :=
        SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hT s (n + 1) hn
      have : AlgebraicGeometry.IsLocallyNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1)) := inferInstance
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 n) :=
        SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 hT s n (le_of_lt hn')
      have h_step_hyp_59650 : SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 n) (s.toSchemesCurvesNs174.center n) (s.boundary n) := by
        rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
        exact s.schemes_curves_subset_lem n hn'
      have hle : s.ideal n ≤ s.toSchemesCurvesNs174.center n ^ T.mult :=
        schemes_curves_le_of_ideal_supp_lem_8 (s.schemesCurvesDef_454 n) (s.toSchemesCurvesNs174.center n) (s.ideal n)
          (s.boundary n) h_step_hyp_59650 T.mult (s.prop_fld_1038 n hn')
      have heq : s.ideal (n + 1) =
          idealIdealDef_22 (s.toSchemesCurvesNs174.schemesCurvesDef_78 n) (s.toSchemesCurvesNs174.center n)
            (s.ideal n) T.mult (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hn') hle :=
        schemes_curves_eq_of_ideal_lem_38 (s.toSchemesCurvesNs174.schemesCurvesDef_78 n) (s.toSchemesCurvesNs174.center n)
          (s.ideal n) T.mult (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hn') hle
          (s.ideal (n + 1)) (s.prop_fld_1732 n hn')
      rw [heq]
      exact schemes_curves_le_of_ideal_scheme_lem_80 T.base (s.schemesCurvesDef_454 n)
        (s.toSchemesCurvesNs174.schemesCurvesDef_78 n) (s.toSchemesCurvesNs174.center n) (s.boundary n) h_step_hyp_59650
        (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hn') (s.ideal n) T.mult hle h_eq_hyp_6674 x

end SchemesCurvesNs936
