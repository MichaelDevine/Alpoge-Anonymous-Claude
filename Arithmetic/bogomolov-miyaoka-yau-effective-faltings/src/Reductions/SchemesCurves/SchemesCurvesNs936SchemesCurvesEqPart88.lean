import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart30
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs564

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : SchemesCurvesNs174 X}

theorem schemes_curves_eq_lem_318 (d : SchemesCurvesNs564 k f s) (j : d.cover.I₀) :
    d.schemesCurvesDef_186 j ≫ (s.schemesCurvesDef_12 ≫ f) = (d.seq j).schemesCurvesDef_12 ≫ (d.cover.f j ≫ f) := by
  rw [← Category.assoc, d.schemes_curves_eq_lem_678 j, Category.assoc]

private theorem schemes_curves_prop_of_scheme_lem_148 {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (hg : AlgebraicGeometry.Smooth g) (i : 𝒲.I₀) :
    RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom) :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mp hg i

private theorem schemes_curves_prop_of_scheme_lem_226 {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (h : ∀ i : 𝒲.I₀, RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom)) :
    AlgebraicGeometry.Smooth g :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mpr h

private theorem schemes_curves_prop_lem_1058 (d : SchemesCurvesNs564 k f s) (j : d.cover.I₀) :
    AlgebraicGeometry.Smooth (d.schemesCurvesDef_186 j ≫ (s.schemesCurvesDef_12 ≫ f)) := by
  rw [d.schemes_curves_eq_lem_318 j]
  exact (d.prop_fld_546 j).1

private theorem schemes_curves_prop_lem_1632 (d : SchemesCurvesNs564 k f s) (j : d.cover.I₀)
    (a : ((d.seq j).top.affineCover).I₀) :
    RingHom.Smooth (((((d.seq j).top.affineCover).f a ≫ d.schemesCurvesDef_186 j)
      ≫ (s.schemesCurvesDef_12 ≫ f)).appTop.hom) := by
  have h := schemes_curves_prop_of_scheme_lem_148 (d.schemesCurvesDef_186 j ≫ (s.schemesCurvesDef_12 ≫ f))
    ((d.seq j).top.affineCover) (schemes_curves_prop_lem_1058 d j) a
  rw [Category.assoc]
  exact h

theorem schemes_curves_prop_lem_1600 (d : SchemesCurvesNs564 k f s) :
    AlgebraicGeometry.Smooth (s.schemesCurvesDef_12 ≫ f) := by
  have h_step_hyp_49488 : ∀ i : (d.schemeDef_90.bind fun j => (d.schemeDef_90.X j).affineCover).I₀,
      AlgebraicGeometry.IsAffine
        ((d.schemeDef_90.bind fun j => (d.schemeDef_90.X j).affineCover).X i) := by
    rintro ⟨j, a⟩
    exact inferInstanceAs (AlgebraicGeometry.IsAffine (((d.schemeDef_90.X j).affineCover).X a))
  refine schemes_curves_prop_of_scheme_lem_226 (s.schemesCurvesDef_12 ≫ f)
    (d.schemeDef_90.bind fun j => (d.schemeDef_90.X j).affineCover) ?_
  rintro ⟨j, a⟩
  exact schemes_curves_prop_lem_1632 d j a

end SchemesCurvesNs564

end SchemesCurvesNs936

end
