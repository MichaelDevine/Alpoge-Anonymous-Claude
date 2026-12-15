import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1666
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesDisjoint
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

theorem schemes_curves_prop_of_ideal_lem_230
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hm : T.mult = 1)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).CoreArithmeticModelNs)
    (h_step_hyp_31246 : T.ideal = idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    SchemesCurvesNs70.idealDef_124 T j hj = ⊤ := by
  by_cases h : IsOpen (schemesCurvesDef_278 T j hj)
  · have hnz : SchemesCurvesNs420 J := polynomial_rings_le_of_mvpoly_poly_lem_152.val_fld_2740
    have hcomap : T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
      rw [h_step_hyp_31246]
      exact schemes_curves_eq_of_ideal_closed_lem_22 _ J
    have hsub : ∀ y : ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ (T.ideal.support : Set ↥T.scheme) →
        y ∈ (J.support : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      intro y hy
      have h1 := (supp_iff_of_ideal_lem_12 T.ideal
        ((T.boundary.get ⟨j, hj⟩).subschemeι y)).mpr hy
      have h2 := schemes_curves_le_of_ideal_scheme_lem_180 (T.boundary.get ⟨j, hj⟩).subschemeι T.ideal y
      rw [hcomap] at h2
      exact (supp_iff_of_ideal_lem_12 J y).mp (le_trans h1 h2)
    have hempty : schemesCurvesDef_278 T j hj = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ((Set.mem_empty_iff_false x).mp hx).elim⟩
      exfalso
      obtain ⟨C, h_step_hyp_10184, hxC, h_step_hyp_22746⟩ :=
        exists_preirreducible ({x} : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)
          isIrreducible_singleton.2
      have h_mem_hyp_1372 : x ∈ C := hxC rfl
      have hC : C ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
        ⟨⟨⟨x, h_mem_hyp_1372⟩, h_step_hyp_10184⟩, fun u hu h_eq_hyp_7768 => le_of_eq (h_step_hyp_22746 u hu.2 h_eq_hyp_7768)⟩
      refine hnz C hC ?_
      intro y h_step_hyp_36306
      have hyc : y ∈ connectedComponent x :=
        h_step_hyp_10184.isPreconnected.subset_connectedComponent h_mem_hyp_1372 h_step_hyp_36306
      have h1 := hx hyc
      rw [hm] at h1
      have h_eq_hyp_8490 : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ IsIdealAbsIdealIffPred2 T.ideal 1 := h1
      exact hsub y ((supp_iff_of_ideal_lem_2 T.ideal _).mp h_eq_hyp_8490)
    rw [schemes_curves_eq_lem_1258 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10,
      supp_eq_of_ideal_closed_lem_4 (T.boundary.get ⟨j, hj⟩) ⟨schemesCurvesDef_278 T j hj, h⟩
        (closed_prop_lem_18 T hV j hj), Set.image_eq_empty]
    exact hempty
  · exact schemes_curves_eq_lem_2754 T j hj h

end SchemesCurvesNs70

end SchemesCurvesNs936

end
