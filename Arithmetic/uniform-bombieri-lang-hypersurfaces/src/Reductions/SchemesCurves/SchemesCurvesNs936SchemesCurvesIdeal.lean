import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936ChosenSchemesCurves1244
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart4
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves486
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_ideal_scheme_lem_50 {k K : Type u} [Field k] [Field K]
    [CharZero k] [CharZero K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (Spec.map φ))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : SchemesCurvesNs646 k p A m H) :
    SchemesCurvesNs646 K (pullback.snd p (Spec.map φ))
      (A.comap (pullback.fst p (Spec.map φ))) m
      (H.comap (pullback.fst p (Spec.map φ))) := by
  intro y
  obtain ⟨U, hU, hxU, h_mem_hyp_3830⟩ := h ((pullback.fst p (Spec.map φ)).base y)
  have h_step_hyp_28078 : IsAffineOpen (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    hU.preimage (pullback.fst p (Spec.map φ))
  refine ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_step_hyp_28078, hxU, ?_⟩
  rcases h_mem_hyp_3830 with ⟨hdisj, h_step_hyp_55760⟩ | ⟨n, c, j, hH, matrix_eq_lem_588⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [schemes_curves_eq_of_ideal_scheme_lem_880 p φ A m, Set.disjoint_left]
      intro a ha ha'
      exact Set.disjoint_left.mp hdisj ha ha'
    · have h1 := schemes_curves_eq_of_ideal_lem_316 (pullback.fst p (Spec.map φ)) H U
      rw [h_step_hyp_55760, Scheme.IdealSheafData.comap_top] at h1
      exact h1
  · right
    refine ⟨n, c.schemesCurvesDef_596 (schemes_curves_prop_of_scheme_lem_460 p φ), j, ?_, ?_⟩
    · refine schemes_curves_eq_of_ideal_scheme_lem_210 h_step_hyp_28078
        (c.schemesCurvesDef_596 (schemes_curves_prop_of_scheme_lem_460 p φ))
        (H.comap (pullback.fst p (Spec.map φ))) {j} ?_
      rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 H (pullback.fst p (Spec.map φ))
          ⟨U, hU⟩ ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_step_hyp_28078⟩ le_rfl,
        c.ideal_eq_lem_158 hU H {j} hH, Ideal.map_span]
      simp only [Finset.coe_singleton, Set.image_singleton]
      rw [SchemesCurvesNs632.schemes_curves_eq_lem_3376]
    · refine (schemes_curves_iff_of_ideal_lem_32 K (pullback.snd p (Spec.map φ))
        (A.comap (pullback.fst p (Spec.map φ))) m h_step_hyp_28078
        (c.schemesCurvesDef_596 (schemes_curves_prop_of_scheme_lem_460 p φ)) j).mpr ?_
      rw [schemes_curves_eq_of_ideal_scheme_lem_1138 p φ m A,
        Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (idealIdealDef_2 k p A m)
          (pullback.fst p (Spec.map φ)) ⟨U, hU⟩
          ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_step_hyp_28078⟩ le_rfl,
        SchemesCurvesNs632.schemes_curves_eq_lem_3376]
      exact Ideal.mem_map_of_mem _ ((schemes_curves_iff_of_ideal_lem_32 k p A m hU c j).mp matrix_eq_lem_588)

namespace SchemesCurvesNs886

private theorem schemes_curves_prop_of_ideal_scheme_lem_296 (k L : Type u) [Field k] [Field L]
    [CharZero k] [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (f : k →+* L)
    [hft : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (schemesCurvesDef_646 k L f))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : SchemesCurvesNs646 k p A m H) :
    SchemesCurvesNs646 L (pullback.snd p (schemesCurvesDef_646 k L f))
      (A.comap (pullback.fst p (schemesCurvesDef_646 k L f))) m
      (H.comap (pullback.fst p (schemesCurvesDef_646 k L f))) := by
  revert hft
  rw [schemes_curves_eq_lem_3114 k L f]
  intro hft
  exact @schemes_curves_prop_of_ideal_scheme_lem_50 k L _ _ _ _ X p _ _
    (CommRingCat.ofHom f) hft A m H h

private theorem schemes_curves_prop_of_ideal_scheme_lem_330 (k L : Type u) [Field k] [Field L]
    {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : k →+* L)
    (H : X.IdealSheafData) (h_step_hyp_59650 : SchemesCurvesNs108 p [H]) :
    SchemesCurvesNs108 (pullback.snd p (schemesCurvesDef_646 k L f))
      [H.comap (pullback.fst p (schemesCurvesDef_646 k L f))] := by
  rw [schemes_curves_eq_lem_3114 k L f]
  exact schemes_curves_eq_of_ideal_scheme_lem_374 p (CommRingCat.ofHom f) [H] h_step_hyp_59650

theorem schemes_curves_eq_lem_3874 : IsIdealEqPred20.{u} := by
  intro S L instL h_step_hyp_38560 f hV hV' H hadm h_step_hyp_59650
  refine ⟨?_, ?_⟩
  · rw [S.schemes_curves_eq_lem_2878 L f, S.schemes_curves_eq_lem_98 L f, S.schemes_curves_eq_lem_1896 L f]
    intro h_finite_hyp_222
    exact @schemes_curves_prop_of_ideal_scheme_lem_296 S.base L S.instField instL hV.charZero
      h_step_hyp_38560 S.scheme S.schemesCurvesDef_52 hV.smooth hV.val_fld_6262 f h_finite_hyp_222 S.ideal S.mult H
      (@hadm hV.val_fld_6262)
  · rw [S.schemes_curves_eq_lem_2878 L f]
    exact @schemes_curves_prop_of_ideal_scheme_lem_330 S.base L S.instField instL S.scheme S.schemesCurvesDef_52
      hV.smooth f H h_step_hyp_59650

end SchemesCurvesNs886

end SchemesCurvesNs936

end
