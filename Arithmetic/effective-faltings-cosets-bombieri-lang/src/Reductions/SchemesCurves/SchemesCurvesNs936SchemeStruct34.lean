import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def SchemeStruct34 (R : SchemeStruct64.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ],
    φ ≫ f = f' → SchemesCurvesNs566 φ (R k X' f') (R k X f)

def IsSchemesCurvesExistsPred26 : Prop :=
  ∃ R : SchemeStruct64.{u},
    SchemeStruct48 R ∧ SchemeStruct34 R ∧ SchemeStruct74 R

theorem schemes_curves_prop_lem_1512
    {R : SchemeStruct64.{u}} (h : SchemeStruct34 R) :
    SchemeStruct80 R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  have : AlgebraicGeometry.Smooth φ := SmoothOfRelativeDimension.smooth r φ
  exact h k X X' f f' φ hφ

theorem schemes_curves_prop_lem_694
    (h : IsSchemesCurvesExistsPred26.{u}) :
    IsSchemesCurvesExistsPred40.{u} := by
  obtain ⟨R, hres, polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_18522⟩ := h
  exact ⟨R, hres, schemes_curves_prop_lem_1512 polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_18522⟩

end SchemesCurvesNs936

end
