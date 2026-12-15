import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem scheme_eq_of_ideal_lem_4 {S X : Scheme.{u}} (f : S ⟶ X) (Z : S.IdealSheafData) :
    idealSchemeIdealDef_14 f Z = Scheme.Hom.ker (Z.subschemeι ≫ f) :=
  rfl

theorem supp_eq_of_ideal_closed_lem {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(idealSchemeIdealDef_14 ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) := by
  have hqc : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ ι) := inferInstance
  have polynomial_rings_eq_lem_148 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι
  have hrange : Set.range ⇑Z.subschemeι = (↑Z.support : Set ↥S) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι Z
  have hcomp : Set.range ⇑(Z.subschemeι ≫ ι) = ⇑ι '' (↑Z.support : Set ↥S) := by
    rw [← hrange]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⇑Z.subschemeι y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hclosed : IsClosed (⇑ι '' (↑Z.support : Set ↥S)) :=
    polynomial_rings_eq_lem_148.isClosedMap _ Z.support.2
  have hsup : (↑(AlgebraicGeometry.Scheme.Hom.ker (Z.subschemeι ≫ ι)).support : Set ↥X)
      = closure (Set.range ⇑(Z.subschemeι ≫ ι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [scheme_eq_of_ideal_lem_4, hsup, hcomp, hclosed.closure_eq]

private theorem scheme_eq_of_closed_lem_6 {W X : Scheme.{u}} (g : W ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ e : W ≅ (Scheme.Hom.ker g).subscheme,
      e.hom ≫ (Scheme.Hom.ker g).subschemeι = g :=
  ⟨asIso (Scheme.Hom.toImage g), Scheme.Hom.toImage_imageι g⟩

private theorem schemes_curves_prop_of_scheme_lem_192 {A A' B : Scheme.{u}} (e : A ≅ A') (p : A' ⟶ B)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ p)) : AlgebraicGeometry.Smooth p := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ p) := h
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ p) := inferInstance
  simpa using h2

theorem schemes_curves_prop_of_ideal_closed_lem_42 {S X B : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) (f : X ⟶ B)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ ι ≫ f)) :
    AlgebraicGeometry.Smooth ((idealSchemeIdealDef_14 ι Z).subschemeι ≫ f) := by
  have : AlgebraicGeometry.IsClosedImmersion (Z.subschemeι ≫ ι) := inferInstance
  obtain ⟨e, he⟩ := scheme_eq_of_closed_lem_6 (Z.subschemeι ≫ ι)
  rw [scheme_eq_of_ideal_lem_4 ι Z]
  refine schemes_curves_prop_of_scheme_lem_192 e _ ?_
  rw [← Category.assoc, he, Category.assoc]
  exact h

namespace SchemesCurvesNs430

theorem schemes_curves_eq_of_ideal_scheme_lem_598 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (CategoryStruct.id X) Z) (d : SchemesCurvesNs430 X) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).proj 0 = CategoryStruct.id X := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_10, SchemesCurvesNs430.schemes_curves_eq_lem_3612, CategoryTheory.Iso.refl_hom]

theorem schemes_curves_eq_of_ideal_scheme_lem_726 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (CategoryStruct.id X) Z) (d : SchemesCurvesNs430 X) (t : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).proj (t + 1) = d.proj t := by
  induction t with
  | zero =>
    have e1 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).proj (0 + 1)
        = (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).map 0 ≫ (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).proj 0 :=
      SchemesCurvesNs430.schemes_curves_eq_lem_1588 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) 0
    have e2 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).proj 0 = (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).isoZero.hom :=
      SchemesCurvesNs430.schemes_curves_eq_lem_10 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d)
    have matrix_linear_eq_lem_9940 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).isoZero = Iso.refl X :=
      SchemesCurvesNs430.schemes_curves_eq_lem_3612 Z IsConvexMeasureExistsPred82 d
    have matrix_linear_eq_lem_662 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).map 0 = d.isoZero.hom :=
      SchemesCurvesNs430.schemes_curves_eq_lem_4080 Z IsConvexMeasureExistsPred82 d
    have matrix_linear_eq_lem_8308 : d.proj 0 = d.isoZero.hom := SchemesCurvesNs430.schemes_curves_eq_lem_10 d
    rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]
    exact Category.comp_id _
  | succ n ih =>
    have e1 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).proj (n + 1 + 1)
        = (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).map (n + 1) ≫ (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).proj (n + 1) :=
      SchemesCurvesNs430.schemes_curves_eq_lem_1588 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) (n + 1)
    have e2 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).map (n + 1) = d.map n :=
      SchemesCurvesNs430.schemes_curves_eq_lem_2086 Z IsConvexMeasureExistsPred82 d n
    rw [e1, e2, ih]
    exact (SchemesCurvesNs430.schemes_curves_eq_lem_1588 d n).symm

theorem schemes_curves_eq_of_ideal_scheme_lem_854 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (CategoryStruct.id X) Z) (d : SchemesCurvesNs430 X)
    (I I₁ : X.IdealSheafData) (m : ℕ)
    (h1 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).idealAbsDef_8 I m 1 = I₁.comap d.isoZero.hom) (t : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).idealAbsDef_8 I m (t + 1) = d.idealAbsDef_8 I₁ m t := by
  induction t with
  | zero => exact h1.trans (d.schemes_curves_eq_of_ideal_scheme_lem_1130 I₁ m).symm
  | succ n ih =>
    rewrite [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1014 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) I m (n + 1),
      SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1014 d I₁ m n, ih,
      SchemesCurvesNs430.schemes_curves_eq_lem_2086 Z IsConvexMeasureExistsPred82 d n, SchemesCurvesNs430.scheme_eq_lem_2 Z IsConvexMeasureExistsPred82 d n]
    rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_342 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (CategoryStruct.id X) Z) (d : SchemesCurvesNs430 X)
    (E E₁ : List X.IdealSheafData)
    (h1 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).idealAbsDef_24 E 1
      = List.map (fun D => D.comap d.isoZero.hom) E₁) (t : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).idealAbsDef_24 E (t + 1) = d.idealAbsDef_24 E₁ t := by
  induction t with
  | zero =>
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462]
      exact h1
  | succ n ih =>
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) E (n + 1),
        SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144 d E₁ n, ih, SchemesCurvesNs430.schemes_curves_eq_lem_2086 Z IsConvexMeasureExistsPred82 d n,
        SchemesCurvesNs430.scheme_eq_lem_2 Z IsConvexMeasureExistsPred82 d n]
      all_goals rfl

end SchemesCurvesNs430

namespace SchemesCurvesNs70

theorem schemes_curves_prop_of_ideal_lem_348 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Smooth
      (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).subschemeι ≫
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52)) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := s.schemes_curves_subset_lem_8 t ht
  have h_eq_hyp_2418 := schemes_curves_eq_lem_394 hres hno T j hj I₀ E₀ s hpr t
  have h2 : idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52)
      = s.schemesCurvesDef_52 t ≫ (schemesCurvesDef_640 T j hj I₀ E₀ ≫ T.schemesCurvesDef_52) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg
          (fun g : ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj t ⟶ T.scheme) => g ≫ T.schemesCurvesDef_52)
          h_eq_hyp_2418).trans (Category.assoc _ _ _))
  have key : AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫
      (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52))) :=
    Eq.mpr
      (congrArg
        (fun g : ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj t ⟶ Spec (CommRingCat.of T.base)) =>
          AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫ g)) h2)
      polynomial_rings_eq_of_mvpoly_poly_lem_560
  exact Eq.mpr
    (congrArg
      (fun Z : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData =>
        AlgebraicGeometry.Smooth (Z.subschemeι ≫
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52)))
      (schemes_curves_eq_of_ideal_lem_422 hres hno T j hj I₀ E₀ s hpr t))
    (schemes_curves_prop_of_ideal_closed_lem_42 (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52) key)

theorem supp_prop_of_ideal_lem_10 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (t : ℕ) :
    (↑((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t)) =
      ⇑(idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ''
        (↑((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).center t).support :
          Set ↥((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj t)) := by
  have h1 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t =
      idealSchemeIdealDef_14 (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) (s.center t) :=
    schemes_curves_eq_of_ideal_lem_422 hres hno T j hj I₀ E₀ s hpr t
  have h2 : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).center t = s.center t :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_2814 s t
  rw [h1, h2]
  exact supp_eq_of_ideal_closed_lem
    (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) (s.center t)

end SchemesCurvesNs70

end SchemesCurvesNs936
