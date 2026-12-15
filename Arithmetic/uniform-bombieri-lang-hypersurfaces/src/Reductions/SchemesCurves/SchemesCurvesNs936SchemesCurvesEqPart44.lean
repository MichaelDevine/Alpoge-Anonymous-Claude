import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs368

private theorem schemes_curves_eq_of_ideal_scheme_lem_334 {V W : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] (D : W.IdealSheafData) :
    ∃ g : (D.comap f).subscheme ⟶ D.subscheme,
      IsOpenImmersion g ∧ g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  have h₁ : IsOpenImmersion (Limits.pullback.snd f D.subschemeι) := inferInstance
  have h₂ : IsOpenImmersion (D.comapIso f).hom := inferInstance
  refine ⟨(D.comapIso f).hom ≫ Limits.pullback.snd f D.subschemeι, inferInstance, ?_⟩
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]

theorem schemes_curves_prop_of_ideal_scheme_lem_428 {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
    (D : W.IdealSheafData) (g : (D.comap f).subscheme ⟶ D.subscheme)
    (hg : g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f) :
    IsOpenImmersion g := by
  obtain ⟨g', hg', h_step_hyp_3602⟩ := schemes_curves_eq_of_ideal_scheme_lem_334 f D
  have : Mono D.subschemeι := inferInstance
  have : g = g' := by
    refine (cancel_mono D.subschemeι).mp ?_
    rw [hg, h_step_hyp_3602]
  rw [this]
  exact hg'

theorem schemes_curves_prop_of_ideal_scheme_lem_188 {V W : Scheme.{u}} {k : Type u} [Field k]
    (f : V ⟶ W) [IsOpenImmersion f] (p : W ⟶ Spec (CommRingCat.of k))
    (D : W.IdealSheafData) (hD : IsIdealSchemePropPred2 p D) :
    IsIdealSchemePropPred2 (f ≫ p) (D.comap f) := by
  obtain ⟨g, hg, h_step_hyp_27372⟩ := schemes_curves_eq_of_ideal_scheme_lem_334 f D
  refine ⟨hD.1.schemes_curves_prop_of_ideal_scheme_lem_424 f, ?_⟩
  have : IsOpenImmersion g := hg
  have : AlgebraicGeometry.Smooth g := inferInstance
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := hD.2
  have hcomp : (D.comap f).subschemeι ≫ f ≫ p = g ≫ D.subschemeι ≫ p := by
    rw [← Category.assoc, ← h_step_hyp_27372, Category.assoc]
  rw [hcomp]
  infer_instance

end SchemesCurvesNs368

end SchemesCurvesNs936
