import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal16
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_lem_1666 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.schemes_curves_eq_lem_40
  have h_eq_hyp_2418 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι
  exact h_eq_hyp_2418.toIsEmbedding.toIsInducing.noetherianSpace

abbrev schemesCurvesDef_278 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
    connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}

theorem closed_prop_lem_18 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsClosed (schemesCurvesDef_278 T j hj) := by
  have := schemes_curves_prop_lem_1666 T hV j hj
  exact TopologicalSpace.NoetherianSpace.closed_abs_subset_lem_2
    ↥(T.boundary.get ⟨j, hj⟩).subscheme
    (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult)

theorem schemes_curves_eq_lem_1258 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (schemesCurvesDef_278 T j hj)) :
    SchemesCurvesNs70.idealDef_124 T j hj =
      idealIdealSchemeDef_18 (T.boundary.get ⟨j, hj⟩) ⟨schemesCurvesDef_278 T j hj, h⟩ :=
  SchemesCurvesNs70.abs_scheme_subset_lem_2 T j hj h

theorem schemes_curves_eq_lem_2754 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (schemesCurvesDef_278 T j hj)) :
    SchemesCurvesNs70.idealDef_124 T j hj = ⊤ :=
  SchemesCurvesNs70.schemes_curves_eq_of_abs_lem T j hj h

theorem schemes_curves_prop_lem_1380 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsIdealSchemePropPred2 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  exact ((schemes_curves_prop_of_ideal_scheme_lem_582 T.schemesCurvesDef_52 T.boundary).1 hV.val_fld_1686).1 _ hmem

theorem supp_subset_lem_22 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    (((SchemesCurvesNs70.idealDef_124 T j hj).support : Set ↥T.scheme)) ⊆ IsIdealAbsIdealIffPred2 T.ideal T.mult := by
  by_cases h : IsOpen (schemesCurvesDef_278 T j hj)
  · have polynomial_rings_eq_lem_148 : IsClosed (((⟨schemesCurvesDef_278 T j hj, h⟩ :
        (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :
          Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)) := closed_prop_lem_18 T hV j hj
    rw [schemes_curves_eq_lem_1258 T j hj h,
      supp_eq_of_ideal_closed_lem_4 (T.boundary.get ⟨j, hj⟩) ⟨schemesCurvesDef_278 T j hj, h⟩ polynomial_rings_eq_lem_148]
    rintro y ⟨x, hx, rfl⟩
    have hx' : connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult := hx
    exact hx' mem_connectedComponent
  · rw [schemes_curves_eq_lem_2754 T j hj h]
    intro x hx
    have hx' : x ∈ (⊤ : T.scheme.IdealSheafData).support := hx
    rw [supp_iff_of_ideal_lem_14] at hx'
    exact absurd (ideal_eq_lem_360 x) hx'

theorem schemes_curves_prop_lem_152 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    Smooth ((SchemesCurvesNs70.idealDef_124 T j hj).subschemeι ≫ T.schemesCurvesDef_52) := by
  have h_step_hyp_37210 : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  by_cases h : IsOpen (schemesCurvesDef_278 T j hj)
  · have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) :=
      ((schemes_curves_iff_of_ideal_scheme_lem_28 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩)).1
        (schemes_curves_prop_lem_1380 T hV j hj)).2
    rw [schemes_curves_eq_lem_1258 T j hj h]
    exact schemes_curves_prop_of_ideal_closed_lem_36 (T.boundary.get ⟨j, hj⟩)
      ⟨schemesCurvesDef_278 T j hj, h⟩ (closed_prop_lem_18 T hV j hj) T.schemesCurvesDef_52
  · rw [schemes_curves_eq_lem_2754 T j hj h]
    exact ((schemes_curves_iff_of_ideal_scheme_lem_28 T.schemesCurvesDef_52 (⊤ : T.scheme.IdealSheafData)).1
      (ideal_prop_lem_8 T.schemesCurvesDef_52)).2

theorem schemes_curves_exists_of_supp_lem (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) (x : ↥T.scheme)
    (hx : x ∈ (SchemesCurvesNs70.idealDef_124 T j hj).support) :
    ∃ (U : T.scheme.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 T.schemesCurvesDef_52 U n)
      (a : ℕ → Option (Fin n)) (b : Fin n),
      a j = some b ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length), a i = none →
        idealSchemeIdealDef_4 (T.boundary.get ⟨i, hi⟩) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length) (t : Fin n), a i = some t →
        idealSchemeIdealDef_4 (T.boundary.get ⟨i, hi⟩) U = c.mvpolyPolyIdealDef_54 {t}) ∧
      (∀ (i i' : ℕ), i < T.boundary.length → i' < T.boundary.length →
        ∀ t : Fin n, a i = some t → a i' = some t → i = i') ∧
      idealSchemeIdealDef_4 (SchemesCurvesNs70.idealDef_124 T j hj) U = c.mvpolyPolyIdealDef_54 {b} := by
  classical
  by_cases hopen : IsOpen (schemesCurvesDef_278 T j hj)
  · have h_closed_hyp_56 : IsClosed (schemesCurvesDef_278 T j hj) := closed_prop_lem_18 T hV j hj
    have hpre : SchemesCurvesNs70.idealDef_124 T j hj =
        idealIdealSchemeDef_18 (T.boundary.get ⟨j, hj⟩)
          (⟨schemesCurvesDef_278 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :=
      schemes_curves_eq_lem_1258 T j hj hopen
    have h1 : x ∈ ((idealIdealSchemeDef_18 (T.boundary.get ⟨j, hj⟩)
        (⟨schemesCurvesDef_278 T j hj, hopen⟩ :
          (T.boundary.get ⟨j, hj⟩).subscheme.Opens)).support : Set ↥T.scheme) := by
      rw [← hpre]
      exact hx
    rw [supp_eq_of_ideal_closed_lem_4 (T.boundary.get ⟨j, hj⟩)
      (⟨schemesCurvesDef_278 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) h_closed_hyp_56] at h1
    obtain ⟨U₀, h_step_hyp_38870, hU₀⟩ := schemes_curves_le_of_ideal_scheme_lem_16 (T.boundary.get ⟨j, hj⟩)
      (⟨schemesCurvesDef_278 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) x h1
    obtain ⟨U₁, h_step_hyp_15262, n, c, a, hinj, hnone, hsome⟩ :=
      (((schemes_curves_prop_of_ideal_scheme_lem_582 T.schemesCurvesDef_52 T.boundary).1 hV.val_fld_1686).2 x).convex_measure_exists_lem_112
    have hUle : U₀ ⊓ U₁ ≤ U₁ := inf_le_right
    have hxU : x ∈ U₀ ⊓ U₁ := ⟨h_step_hyp_38870, h_step_hyp_15262⟩
    have h_le_hyp_4544 : ((T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹ᵁ (U₀ ⊓ U₁)) ≤
        (⟨schemesCurvesDef_278 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) := by
      intro y hy
      exact hU₀ hy.1
    have h_step_hyp_7684 : idealSchemeIdealDef_4 (SchemesCurvesNs70.idealDef_124 T j hj) (U₀ ⊓ U₁) =
        idealSchemeIdealDef_4 (T.boundary.get ⟨j, hj⟩) (U₀ ⊓ U₁) := by
      rw [hpre]
      exact schemes_curves_eq_of_ideal_closed_lem_2 _ _ h_closed_hyp_56 _ h_le_hyp_4544
    have h_ne_hyp_208 : a j ≠ none := by
      intro haj
      have h2 : idealSchemeIdealDef_4 (T.boundary.get ⟨j, hj⟩) U₁ = ⊤ := by
        simpa only [List.get_eq_getElem] using hnone j hj haj
      have h3 : idealSchemeIdealDef_4 (SchemesCurvesNs70.idealDef_124 T j hj) (U₀ ⊓ U₁) = ⊤ := by
        rw [h_step_hyp_7684]
        exact schemes_curves_eq_of_ideal_scheme_lem_806 _ hUle h2
      exact supp_prop_of_ideal_scheme_lem_6 _ _ x hxU h3 hx
    have hsplit : ∀ o : Option (Fin n), o ≠ none → ∃ b : Fin n, o = some b := by
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hsplit (a j) h_ne_hyp_208
    refine ⟨U₀ ⊓ U₁, hxU, n, c.core_arithmetic_prop_of_inj_lem hUle, a, b, hb, ?_, ?_, ?_, ?_⟩
    · intro i hi hai
      refine schemes_curves_eq_of_ideal_scheme_lem_806 _ hUle ?_
      simpa only [List.get_eq_getElem] using hnone i hi hai
    · intro i hi t hai
      refine schemes_curves_eq_of_ideal_lem_314 hUle c _ {t} ?_
      simpa only [List.get_eq_getElem] using hsome i hi t hai
    · intro i i' hi hi' t h4 h5
      exact hinj i hi i' hi' t h4 h5
    · rw [h_step_hyp_7684]
      refine schemes_curves_eq_of_ideal_lem_314 hUle c _ {b} ?_
      simpa only [List.get_eq_getElem] using hsome j hj b hb
  · exfalso
    rw [schemes_curves_eq_lem_2754 T j hj hopen] at hx
    exact (supp_iff_of_ideal_lem_14 (⊤ : T.scheme.IdealSheafData) x).1 hx
      (ideal_eq_lem_360 x)

theorem schemes_curves_prop_lem_70 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    SchemesCurvesNs714 (SchemesCurvesNs70.idealDef_124 T j hj) := by
  have h_step_hyp_37210 : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  by_cases h : IsOpen (schemesCurvesDef_278 T j hj)
  · rw [schemes_curves_eq_lem_1258 T j hj h]
    exact schemes_curves_prop_of_ideal_closed_lem_38 (T.boundary.get ⟨j, hj⟩)
      ⟨schemesCurvesDef_278 T j hj, h⟩ (closed_prop_lem_18 T hV j hj)
      (((schemes_curves_iff_of_ideal_scheme_lem_28 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩)).1
        (schemes_curves_prop_lem_1380 T hV j hj)).1)
  · rw [schemes_curves_eq_lem_2754 T j hj h]
    exact ((schemes_curves_iff_of_ideal_scheme_lem_28 T.schemesCurvesDef_52 (⊤ : T.scheme.IdealSheafData)).1
      (ideal_prop_lem_8 T.schemesCurvesDef_52)).1

theorem schemes_curves_prop_lem_1012 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (SchemesCurvesNs70.idealDef_124 T j hj) T.boundary := by
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, IsConvexMeasureExistsPred82⟩ :=
    schemes_curves_exists_of_supp_lem T hV j hj x hx
  refine ⟨U, hxU, n, c, a, {b}, ?_, ?_, ?_, IsConvexMeasureExistsPred82⟩
  · intro i hi i' hi' t hti h_le_hyp_12980
    exact hinj i i' hi hi' t hti h_le_hyp_12980
  · intro i hi hni
    exact hnone i hi hni
  · intro i hi t hti
    exact hsome i hi t hti

theorem schemes_curves_prop_lem_1190 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj) :=
  schemes_curves_prop_of_ideal_scheme_lem_574 _ (schemes_curves_prop_lem_70 T hV j hj)

theorem ideal_eq_lem_96 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∃ J : T.scheme.IdealSheafData,
      SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult * J = T.ideal := by
  have := hV.schemes_curves_eq_lem_40
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  have hle : T.ideal ≤ SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult :=
    schemes_curves_le_of_ideal_supp_lem_8 T.schemesCurvesDef_52 (SchemesCurvesNs70.idealDef_124 T j hj) T.ideal T.boundary
      (schemes_curves_prop_lem_1012 T hV j hj) T.mult (supp_subset_lem_22 T hV j hj)
  exact SchemesCurvesNs714.abelian_heights_exists_lem_114
    ((schemes_curves_prop_lem_70 T hV j hj).pow T.mult) hle

theorem supp_lt_lem_10 :
    ∀ (T : SchemesCurvesNs932.{u}) (_ : T.CoreArithmeticModelNs) (j : ℕ) (hj : j < T.boundary.length),
      (((SchemesCurvesNs70.idealDef_124 T j hj).support : Set ↥T.scheme)) ⊆
        IsIdealAbsIdealIffPred2 T.ideal T.mult :=
  fun T hV j hj => supp_subset_lem_22 T hV j hj

theorem schemes_curves_lt_lem_158 :
    ∀ (T : SchemesCurvesNs932.{u}) (_ : T.CoreArithmeticModelNs) (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj) :=
  fun T hV j hj => schemes_curves_prop_lem_1190 T hV j hj

theorem schemes_curves_lt_lem_44 :
    ∀ (T : SchemesCurvesNs932.{u}) (_ : T.CoreArithmeticModelNs) (j : ℕ) (hj : j < T.boundary.length),
      Smooth ((SchemesCurvesNs70.idealDef_124 T j hj).subschemeι ≫ T.schemesCurvesDef_52) :=
  fun T hV j hj => schemes_curves_prop_lem_152 T hV j hj

theorem schemes_curves_lt_lem_164 :
    ∀ (T : SchemesCurvesNs932.{u}) (_ : T.CoreArithmeticModelNs) (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (SchemesCurvesNs70.idealDef_124 T j hj) T.boundary :=
  fun T hV j hj => schemes_curves_prop_lem_1012 T hV j hj

theorem ideal_eq_lem_172 :
    ∀ (T : SchemesCurvesNs932.{u}) (_ : T.CoreArithmeticModelNs)
      (_ : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) (j : ℕ)
      (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult * J = T.ideal :=
  fun T hV _ j hj => ideal_eq_lem_96 T hV j hj

end SchemesCurvesNs936

end
