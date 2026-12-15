import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly92
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {Z : X.IdealSheafData}
  {E : List X.IdealSheafData}

theorem schemes_curves_prop_lem_532 (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) :
    SchemesCurvesBaseNs2 (π ≫ p) (idealIdealSchemeDef_24 π Z) [] := by
  rw [supp_iff_of_ideal_scheme_lem_32]
  intro x hx
  rw [schemes_curves_eq_of_ideal_scheme_lem_404] at hx
  have hy : π.base x ∈ Z.support := by
    simp only [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := IsConvexMeasureExistsPred82.convex_measure_exists_lem_112 hy
  have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
  obtain ⟨s, hs, hxs⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c S hπ hZU x hxU
  refine ⟨(idealSchemeDef_106 π c S hπ hZU s hs).domain, hxs, m,
    (idealSchemeDef_106 π c S hπ hZU s hs).artin_galois_eq_lem_7100, fun _ => none, {s}, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact SchemesCurvesNs294.schemes_curves_dvd_of_ideal_scheme_lem_2
      (idealSchemeDef_106 π c S hπ hZU s hs) Z hs hZU

theorem schemes_curves_prop_lem_622 (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) :
    IsIdealSchemePropPred2 (π ≫ p) (idealIdealSchemeDef_24 π Z) := by
  have hsmooth : Smooth ((idealIdealSchemeDef_24 π Z).subschemeι ≫ (π ≫ p)) :=
    schemes_curves_prop_of_ideal_lem_78 (idealIdealSchemeDef_24 π Z) []
      (schemes_curves_prop_lem_532 IsConvexMeasureExistsPred82 hπ)
  have h_step_hyp_53988 : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404]
    exact hπ.1
  exact (schemes_curves_iff_of_ideal_scheme_lem_28 (π ≫ p) (idealIdealSchemeDef_24 π Z)).mpr ⟨h_step_hyp_53988, hsmooth⟩

private theorem schemes_curves_prop_of_scheme_lem_578 {Y : Scheme.{u}} {K : Type u}
    [Field K] {q : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (c : SchemesCurvesNs632 q V n) :
    Smooth (V.ι ≫ q) := by
  have := c.val_fld_5402
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth c.map := inferInstance
  have hsa : Smooth (schemesCurvesDef_378 K n) := mvpoly_poly_eq_lem_1770 K n
  rw [← c.val_fld_5964]
  infer_instance

theorem schemes_curves_prop_lem_546 [Smooth p] (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) :
    Smooth (π ≫ p) := by
  have key : ∀ x : ↥X₁, ∃ V : X₁.Opens, x ∈ V ∧ Smooth (V.ι ≫ (π ≫ p)) := by
    intro x
    by_cases hxs : π.base x ∈ Z.support
    · obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := IsConvexMeasureExistsPred82.convex_measure_exists_lem_112 hxs
      have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
      obtain ⟨s, hs, hxB⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c S hπ hZU x hxU
      exact ⟨(idealSchemeDef_106 π c S hπ hZU s hs).domain, hxB,
        schemes_curves_prop_of_scheme_lem_578 (idealSchemeDef_106 π c S hπ hZU s hs).artin_galois_eq_lem_7100⟩
    · refine ⟨π ⁻¹ᵁ Z.support.compl, hxs, ?_⟩
      have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
        schemes_curves_eq_lem_2566 X X₁ π Z hπ
      have h1 : (π ⁻¹ᵁ Z.support.compl).ι ≫ (π ≫ p) =
          AlgebraicGeometry.morphismRestrict π Z.support.compl ≫
            (Scheme.Opens.ι Z.support.compl ≫ p) := by
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      rw [h1]
      infer_instance
  choose U hU polynomial_rings_eq_of_mvpoly_poly_lem_560 using key
  have h_step_hyp_18566 : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact schemes_curves_prop_of_scheme_lem_748 (π ≫ p) U h_step_hyp_18566 polynomial_rings_eq_of_mvpoly_poly_lem_560

theorem schemes_curves_prop_of_ideal_lem_114
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z ([] : List X.IdealSheafData)) (hπ : SchemesCurvesNs742 π Z) :
    IsIdealSchemePropPred2 (π ≫ p) (idealIdealSchemeDef_24 π Z) :=
  schemes_curves_prop_lem_622 IsConvexMeasureExistsPred82 hπ

theorem schemes_curves_prop_of_ideal_lem_320 [Smooth p]
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z ([] : List X.IdealSheafData)) (hπ : SchemesCurvesNs742 π Z) :
    Smooth (π ≫ p) :=
  schemes_curves_prop_lem_546 IsConvexMeasureExistsPred82 hπ

end SchemesCurvesNs936
