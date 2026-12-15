import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLtPred2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem scheme_prop_lem_4 :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.id X) := by
  intro X
  infer_instance

theorem surj_scheme_prop_lem_4 :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Surjective (CategoryTheory.CategoryStruct.id X) := by
  intro X
  constructor
  intro x
  exact ⟨x, rfl⟩

theorem ideal_scheme_eq_lem_44 :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g) := by
  intro X Y Z f g I
  simp

theorem scheme_prop_lem_12 :
    ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S),
      CategoryTheory.IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ →
        AlgebraicGeometry.Smooth ψ := by
  intro X Y S S' σ σ' φ ψ hpb hφ
  have : AlgebraicGeometry.Smooth φ := hφ
  exact MorphismProperty.of_isPullback hpb hφ

theorem ideal_surj_scheme_ne_lem :
    ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData),
      Z ≠ ⊤ → Z.comap h ≠ ⊤ := by
  intro X Y h hsurj Z IsConvexMeasureExistsPred82
  have coeff_ne_zero_of_val_lem : (↑Z.support : Set ↥X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact IsConvexMeasureExistsPred82 ((Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 Z).mpr he)
  obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨y, hy⟩ := hsurj.1 x
  subst hy
  refine (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_28 _).mp ⟨y, ?_⟩
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using hx

theorem schemes_curves_prop_lem_422 :
    ∀ (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (schemesCurvesDef_180 T K f) := by
  intro T K _ f
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (schemesCurvesDef_646 T.base K f) := h_step_hyp_41210 ..
  exact MorphismProperty.of_isPullback
    ((CategoryTheory.IsPullback.of_hasPullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base K f)).flip)
    matrix_linear_exists_of_mvpoly_poly_lem_80

theorem surj_prop_lem_4 :
    ∀ (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (schemesCurvesDef_180 T K f) := by
  intro T K _ f
  have hsurj : AlgebraicGeometry.Surjective (schemesCurvesDef_646 T.base K f) :=
    val_fld_3386 ..
  exact surj_prop_of_scheme_lem_20 T.schemesCurvesDef_52
    (CategoryTheory.Limits.pullback.snd T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base K f))
    (schemesCurvesDef_646 T.base K f) (schemesCurvesDef_180 T K f)
    (CategoryTheory.IsPullback.of_hasPullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base K f)).flip

theorem ideal_ne_lem_38 :
    ∀ (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (schemesCurvesDef_180 T K f) ≠ ⊤ := by
  intro T K _ f I hI
  have : AlgebraicGeometry.Surjective (schemesCurvesDef_180 T K f) :=
    surj_prop_lem_4 T K f
  exact ideal_surj_scheme_ne_lem _ _ (schemesCurvesDef_180 T K f) I hI

end SchemesCurvesNs936
