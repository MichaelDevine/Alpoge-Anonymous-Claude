import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart14
import Reductions.SchemesCurves.SchemesCurvesNs936IrredSubset
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs620

theorem closed_prop_lem_12 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J) :
    IsClosed (⋃₀ 𝒞) := by
  classical
  have hfin : 𝒞.Finite := Set.Finite.subset (schemes_curves_finite_lem_22 T hT J) h𝒞
  rw [Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion
    (fun C hC => closed_prop_of_ideal_scheme_lem_8 T.boundary J C (h𝒞 hC))

theorem closed_prop_lem_26 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J)
    (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    IsClosed ((idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858 : Set ↥(idealIdealDef_14 T.boundary J).subscheme)) := by
  have hK : IsClosed (⋃₀ 𝒞) := closed_prop_lem_12 T hT J 𝒞 h𝒞
  have h1 : IsOpen ((⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)ᶜ) := by
    rw [← Set.preimage_compl]
    exact ((idealIdealDef_14 T.boundary J).subschemeι ⁻¹ᵁ ⟨(⋃₀ 𝒞)ᶜ, hK.isOpen_compl⟩).isOpen
  exact isOpen_compl_iff.mp h1

theorem schemes_curves_eq_lem_1932 (T : SchemesCurvesNs932.{u})
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858
      = idealIdealSchemeDef_18 (idealIdealDef_14 T.boundary J) (idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858) := by
  rw [scheme_eq_of_ideal_lem_40, scheme_eq_of_ideal_lem_22]

theorem schemes_curves_subset_lem_8 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
        ∀ (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).subschemeι ≫ T.schemesCurvesDef_52) := by
  intro T hT J 𝒞 h𝒞 complex_analytic_eq_lem_858
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((idealIdealDef_14 T.boundary J).subschemeι ≫ T.schemesCurvesDef_52) :=
    SchemesCurvesNs164.schemes_curves_prop_lem_1528 T hT J
  rw [schemes_curves_eq_lem_1932 T J 𝒞 complex_analytic_eq_lem_858]
  exact schemes_curves_prop_of_ideal_closed_lem_36 (idealIdealDef_14 T.boundary J)
    (idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858)
    (closed_prop_lem_26 T hT J 𝒞 h𝒞 complex_analytic_eq_lem_858) T.schemesCurvesDef_52

theorem schemes_curves_subset_lem : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
        ∀ (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858) T.boundary := by
  classical
  intro T hT J 𝒞 h𝒞 complex_analytic_eq_lem_858
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro x hx
  have h_closed_hyp_20 : IsClosed
      ((idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858 : Set ↥(idealIdealDef_14 T.boundary J).subscheme)) :=
    closed_prop_lem_26 T hT J 𝒞 h𝒞 complex_analytic_eq_lem_858
  have hce : idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858
      = idealIdealSchemeDef_18 (idealIdealDef_14 T.boundary J) (idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858) :=
    schemes_curves_eq_lem_1932 T J 𝒞 complex_analytic_eq_lem_858
  have h_mem_hyp_1284 : x ∈ ⇑(idealIdealDef_14 T.boundary J).subschemeι.base ''
      ((idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858 : Set ↥(idealIdealDef_14 T.boundary J).subscheme)) := by
    rw [← supp_eq_of_ideal_closed_lem_4 (idealIdealDef_14 T.boundary J)
      (idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858) h_closed_hyp_20, ← hce]
    exact hx
  obtain ⟨U₁, h_step_hyp_15262, hU₁⟩ := schemes_curves_le_of_ideal_scheme_lem_16 (idealIdealDef_14 T.boundary J)
    (idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858) x h_mem_hyp_1284
  obtain ⟨U₀, h_step_hyp_38870, m, c₀, a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864⟩ :=
    (((schemes_curves_prop_of_ideal_scheme_lem_582 T.schemesCurvesDef_52 T.boundary).mp hT.val_fld_1686).2 x).convex_measure_exists_lem_112
  have hxV : x ∈ U₀ ⊓ U₁ := ⟨h_step_hyp_38870, h_step_hyp_15262⟩
  have h_mem_hyp_1918 : x ∈ ((idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) := by
    have hxs : x ∈ ⋃₀ 𝒞 := by
      rw [← supp_eq_lem_42 T hT J 𝒞 h𝒞 complex_analytic_eq_lem_858]
      exact hx
    obtain ⟨C, hC, hxC⟩ := hxs
    exact (h𝒞 hC).2.1 hxC
  have hbs : idealSchemeIdealDef_4 (idealIdealDef_14 T.boundary J) (U₀ ⊓ U₁)
      = ⨆ j ∈ J, idealSchemeIdealDef_4 (T.boundary.get j) (U₀ ⊓ U₁) :=
    SchemesCurvesNs164.schemes_curves_mem_of_ideal_scheme_lem (U₀ ⊓ U₁) (fun j => T.boundary.get j) J
  have h4 : idealSchemeIdealDef_4 (idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858) (U₀ ⊓ U₁)
      = idealSchemeIdealDef_4 (idealIdealDef_14 T.boundary J) (U₀ ⊓ U₁) := by
    rw [hce]
    exact schemes_curves_eq_of_ideal_closed_lem_2 (idealIdealDef_14 T.boundary J)
      (idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858) h_closed_hyp_20 (U₀ ⊓ U₁)
      (le_trans (Scheme.Hom.preimage_mono _ inf_le_right) hU₁)
  have h_exists_hyp_238 : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    by_cases hn : a (j : ℕ) = none
    · exfalso
      have htop : idealSchemeIdealDef_4 (T.boundary.get j) (U₀ ⊓ U₁) = ⊤ :=
        schemes_curves_eq_of_ideal_scheme_lem_806 (T.boundary.get j) inf_le_left
          (matrix_linear_eq_lem_2406 (j : ℕ) j.isLt hn)
      have hle : idealSchemeIdealDef_4 (T.boundary.get j) (U₀ ⊓ U₁)
          ≤ ⨆ i ∈ J, idealSchemeIdealDef_4 (T.boundary.get i) (U₀ ⊓ U₁) :=
        le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) =>
          idealSchemeIdealDef_4 (T.boundary.get i) (U₀ ⊓ U₁)) j hj
      rw [htop] at hle
      have h_mem_hyp_2526 : idealSchemeIdealDef_4 (idealIdealDef_14 T.boundary J) (U₀ ⊓ U₁) = ⊤ :=
        hbs.trans (top_le_iff.mp hle)
      exact Scheme.IdealSheafData.supp_prop_of_ideal_lem_6 (idealIdealDef_14 T.boundary J)
        h_mem_hyp_2526 hxV h_mem_hyp_1918
    · exact Option.ne_none_iff_exists'.mp hn
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t => ∃ j ∈ J, a (j : ℕ) = some t), by intro t; simp⟩
  have key : ∀ j ∈ J, ∃ t : Fin m, t ∈ S ∧
      idealSchemeIdealDef_4 (T.boundary.get j) (U₀ ⊓ U₁)
        = (c₀.core_arithmetic_prop_of_inj_lem (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).mvpolyPolyIdealDef_54 {t} := by
    intro j hj
    obtain ⟨t, hat⟩ := h_exists_hyp_238 j hj
    exact ⟨t, (hS t).mpr ⟨j, hj, hat⟩,
      schemes_curves_eq_of_ideal_lem_314 inf_le_left c₀ (T.boundary.get j) {t}
        (polynomial_rings_eq_lem_5864 (j : ℕ) j.isLt t hat)⟩
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ t ∈ S, ∃ j ∈ J,
      (c₀.core_arithmetic_prop_of_inj_lem (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).mvpolyPolyIdealDef_54 {t}
        = idealSchemeIdealDef_4 (T.boundary.get j) (U₀ ⊓ U₁) := by
    intro t ht
    obtain ⟨j, hj, hat⟩ := (hS t).mp ht
    exact ⟨j, hj, (schemes_curves_eq_of_ideal_lem_314 inf_le_left c₀ (T.boundary.get j) {t}
      (polynomial_rings_eq_lem_5864 (j : ℕ) j.isLt t hat)).symm⟩
  refine ⟨U₀ ⊓ U₁, hxV, m, c₀.core_arithmetic_prop_of_inj_lem (inf_le_left : U₀ ⊓ U₁ ≤ U₀), a, S, polynomial_rings_lt_lem_106, ?_, ?_, ?_⟩
  · intro i hi core_arithmetic_prop_lem_2620
    exact schemes_curves_eq_of_ideal_scheme_lem_806 _ inf_le_left (matrix_linear_eq_lem_2406 i hi core_arithmetic_prop_lem_2620)
  · intro i hi t core_arithmetic_le_of_exp_norm_lem
    exact schemes_curves_eq_of_ideal_lem_314 inf_le_left c₀ _ {t} (polynomial_rings_eq_lem_5864 i hi t core_arithmetic_le_of_exp_norm_lem)
  · rw [h4, hbs, SchemesCurvesNs164.schemes_curves_mem_of_scheme_lem_8 T.schemesCurvesDef_52 (U₀ ⊓ U₁) m
      (c₀.core_arithmetic_prop_of_inj_lem (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) S]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · intro j hj
      obtain ⟨t, htS, heq⟩ := key j hj
      rw [heq]
      exact le_iSup₂ (f := fun (t : Fin m) (_ : t ∈ S) =>
        (c₀.core_arithmetic_prop_of_inj_lem (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).mvpolyPolyIdealDef_54 {t}) t htS
    · intro t ht
      obtain ⟨j, hj, heq⟩ := core_arithmetic_eq_of_matrix_lem_356 t ht
      rw [heq]
      exact le_iSup₂ (f := fun (j : Fin T.boundary.length) (_ : j ∈ J) =>
        idealSchemeIdealDef_4 (T.boundary.get j) (U₀ ⊓ U₁)) j hj

end SchemesCurvesNs620

end SchemesCurvesNs936

end
