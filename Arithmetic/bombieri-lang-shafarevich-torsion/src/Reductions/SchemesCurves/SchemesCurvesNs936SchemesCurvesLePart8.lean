import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1666
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesDisjoint
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936DisjointSchemeStruct
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

private theorem schemes_curves_le_lem_18 (T : SchemesCurvesNs932.{u}) (h_mem_hyp_3058 : T.IsSchemesCurvesIffPred20) (x : ↥T.scheme) :
    idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞) := h_mem_hyp_3058 x

private theorem schemes_curves_prop_lem_1558 (T : SchemesCurvesNs932.{u})
    (h : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52) (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 h) :
    SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult := h_step_hyp_40508

private theorem supp_mem_of_ideal_lem_8 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) {y : ↥Y} (hy : y ∈ (I.comap f).support) : f y ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap] at hy
  exact hy

private theorem disjoint_ne_lem (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  have := hV.charZero
  have := hV.val_fld_6262
  have := hV.smooth
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) :=
    ((schemes_curves_iff_of_ideal_scheme_lem_28 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩)).mp
      (schemes_curves_prop_lem_1380 T hV j hj)).2
  have h := schemes_curves_eq_lem_2506
  unfold DisjointSchemeStruct at h
  exact h T.base _ _ polynomial_rings_eq_of_mvpoly_poly_lem_560

private theorem schemes_curves_eq_lem_3004 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult * SchemesCurvesNs70.idealDef_6 T j hj = T.ideal := by
  have hex : ∃ B, SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult * B = T.ideal :=
    ideal_eq_lem_96 T hV j hj
  have h := schemes_curves_eq_of_ideal_scheme_lem_1084 T.ideal (SchemesCurvesNs70.idealDef_124 T j hj) T.mult hex
  simpa [SchemesCurvesNs70.idealDef_6, schemes_curves_eq_of_ideal_scheme_lem_132,
    Scheme.IdealSheafData.comap_id] using h

theorem schemes_curves_prop_lem_754 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h_mem_hyp_3058 : T.IsSchemesCurvesIffPred20) (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (j : ℕ)
    (hj : j < T.boundary.length) :
    SchemesCurvesNs420
      ((SchemesCurvesNs70.idealDef_6 T j hj).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  have := hV.charZero
  have := hV.val_fld_6262
  have := hV.smooth
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    schemes_curves_prop_lem_1666 T hV j hj
  have h_le_hyp_9768 : SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult *
      SchemesCurvesNs70.idealDef_6 T j hj = T.ideal := schemes_curves_eq_lem_3004 T hV j hj
  have horder : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x =
      (T.mult : ℕ∞) * idealIdealDef_62 (SchemesCurvesNs70.idealDef_124 T j hj) x +
        idealIdealDef_62 (SchemesCurvesNs70.idealDef_6 T j hj) x := by
    intro x
    rw [← h_le_hyp_9768, schemes_curves_eq_of_ideal_scheme_lem_602 T.base T.schemesCurvesDef_52, schemes_curves_eq_of_ideal_scheme_lem_968 T.base T.schemesCurvesDef_52]
  rw [supp_iff_of_ideal_scheme_lem]
  intro C hC hsub
  obtain ⟨x, hx⟩ := hC.1.1
  by_cases h_mem_hyp_3830 : ∀ y ∈ C, (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult
  · have hsep := disjoint_ne_lem T hV j hj
    have hcc : connectedComponent x ⊆ C :=
      schemes_curves_subset_of_disjoint_lem hsep hC hx
    have h_mem_hyp_1888 : x ∈ schemesCurvesDef_278 T j hj := by
      intro z hz
      exact h_mem_hyp_3830 z (hcc hz)
    have hopen : IsOpen (schemesCurvesDef_278 T j hj) := abs_subset_lem_16 T hV j hj
    have polynomial_rings_eq_lem_148 : IsClosed (schemesCurvesDef_278 T j hj) := closed_prop_lem_18 T hV j hj
    have h_supp_scheme_eq_hyp : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (SchemesCurvesNs70.idealDef_124 T j hj).support := by
      rw [schemes_curves_eq_lem_1258 T j hj hopen]
      have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
          ((idealIdealSchemeDef_18 (T.boundary.get ⟨j, hj⟩)
            ⟨schemesCurvesDef_278 T j hj, hopen⟩).support : Set ↥T.scheme) := by
        rw [supp_eq_of_ideal_closed_lem_4 _ _ polynomial_rings_eq_lem_148]
        exact ⟨x, h_mem_hyp_1888, rfl⟩
      exact hmem
    have h_mem_hyp_1918 : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (SchemesCurvesNs70.idealDef_6 T j hj).support :=
      supp_mem_of_ideal_lem_8 _ _ (hsub hx)
    have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 (SchemesCurvesNs70.idealDef_6 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (supp_iff_of_ideal_lem_12 _ _).mpr h_mem_hyp_1918
    have h2 : (1 : ℕ∞) ≤ idealIdealDef_62 (SchemesCurvesNs70.idealDef_124 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (supp_iff_of_ideal_lem_12 _ _).mpr h_supp_scheme_eq_hyp
    have h3 : (T.mult : ℕ∞) + 1 ≤ idealIdealDef_62 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
      calc (T.mult : ℕ∞) + 1 = (T.mult : ℕ∞) * 1 + 1 := by rw [mul_one]
        _ ≤ (T.mult : ℕ∞) * idealIdealDef_62 (SchemesCurvesNs70.idealDef_124        T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) +
            idealIdealDef_62 (SchemesCurvesNs70.idealDef_6 T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
          gcongr
        _ = idealIdealDef_62 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := (horder _).symm
    have h4 : idealIdealDef_62 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) ≤ (T.mult : ℕ∞) :=
      schemes_curves_le_lem_18 T h_mem_hyp_3058 _
    have h5 : (T.mult : ℕ∞) + 1 ≤ (T.mult : ℕ∞) := le_trans h3 h4
    have core_arithmetic_eq_lem_23628 : T.mult + 1 ≤ T.mult := by exact_mod_cast h5
    omega
  · push Not at h_mem_hyp_3830
    obtain ⟨y, h_step_hyp_36306, hy⟩ := h_mem_hyp_3830
    have hy0 : idealIdealDef_62 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := by
      rcases schemes_curves_eq_zero_lem_112 T.base T.schemesCurvesDef_52 T.ideal T.mult
        (schemes_curves_prop_lem_1558 T hV.val_fld_6262 h_step_hyp_40508)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) with h | h
      · exact h
      · exact absurd ((schemes_curves_iff_of_ideal_lem_38 T.ideal T.mult _).mpr h) hy
    have hle : idealIdealDef_62 (SchemesCurvesNs70.idealDef_6 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) ≤ 0 := by
      rw [← hy0, horder]
      exact le_add_self
    have h_lt_hyp_1466 : idealIdealDef_62 (SchemesCurvesNs70.idealDef_6 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := le_antisymm hle zero_le
    have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈
        (SchemesCurvesNs70.idealDef_6 T j hj).support :=
      supp_mem_of_ideal_lem_8 _ _ (hsub h_step_hyp_36306)
    rw [← supp_iff_of_ideal_lem_12, h_lt_hyp_1466] at hmem
    simp at hmem

theorem schemes_curves_prop_lem_1464 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h_mem_hyp_3058 : T.IsSchemesCurvesIffPred20) (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (j : ℕ)
    (hj : j < T.boundary.length) (h_ne_hyp_400 : SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤) :
    (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs := by
  have := hV.charZero
  have := hV.val_fld_6262
  have := hV.quasiCompact
  have := hV.smooth
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) :=
    ((schemes_curves_iff_of_ideal_scheme_lem_28 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩)).mp
      (schemes_curves_prop_lem_1380 T hV j hj)).2
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_finite_hyp_222 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) := inferInstance
  exact
    { charZero := hV.charZero
      val_fld_6262 := h_finite_hyp_222
      val_fld_2740 := schemes_curves_prop_lem_754 T hV h_mem_hyp_3058 h_step_hyp_40508 j hj
      one_le_mult := hV.one_le_mult
      quasiCompact := hqc
      smooth := polynomial_rings_eq_of_mvpoly_poly_lem_560
      val_fld_1686 := SchemesCurvesNs968.schemes_curves_eq_lem_2046 T hV j hj }

end SchemesCurvesNs70

end SchemesCurvesNs936

end
