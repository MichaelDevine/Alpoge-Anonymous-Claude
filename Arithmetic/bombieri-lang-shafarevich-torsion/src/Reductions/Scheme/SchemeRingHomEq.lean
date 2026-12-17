import Mathlib
import Reductions.Scheme.SchemeComapEq3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3964

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : AuxStruct71 X}

theorem aux_eq_lem_1328 (d : AuxNs3964 k f s) (j : d.cover.I₀) :
    d.auxDef_2766 j ≫ (s.auxDef_109 ≫ f) = (d.seq j).auxDef_109 ≫ (d.cover.f j ≫ f) := by
  rw [← Category.assoc, d.aux_eq_lem_3019 j, Category.assoc]

private theorem ring_hom_of_scheme_lem {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (hg : AlgebraicGeometry.Smooth g) (i : 𝒲.I₀) :
    RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom) :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mp hg i

private theorem of_scheme_ring_hom_lem_2 {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (h : ∀ i : 𝒲.I₀, RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom)) :
    AlgebraicGeometry.Smooth g :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mpr h

private theorem aux_lem_21844 (d : AuxNs3964 k f s) (j : d.cover.I₀) :
    AlgebraicGeometry.Smooth (d.auxDef_2766 j ≫ (s.auxDef_109 ≫ f)) := by
  rw [d.aux_eq_lem_1328 j]
  exact (d.fld_765 j).1

private theorem ring_hom_lem_24 (d : AuxNs3964 k f s) (j : d.cover.I₀)
    (a : ((d.seq j).top.affineCover).I₀) :
    RingHom.Smooth (((((d.seq j).top.affineCover).f a ≫ d.auxDef_2766 j)
      ≫ (s.auxDef_109 ≫ f)).appTop.hom) := by
  have h := ring_hom_of_scheme_lem (d.auxDef_2766 j ≫ (s.auxDef_109 ≫ f))
    ((d.seq j).top.affineCover) (aux_lem_21844 d j) a
  rw [Category.assoc]
  exact h

theorem aux_lem_31873 (d : AuxNs3964 k f s) :
    AlgebraicGeometry.Smooth (s.auxDef_109 ≫ f) := by
  have h_step_43811 : ∀ i : (d.schemeDef_103.bind fun j => (d.schemeDef_103.X j).affineCover).I₀,
      AlgebraicGeometry.IsAffine
        ((d.schemeDef_103.bind fun j => (d.schemeDef_103.X j).affineCover).X i) := by
    rintro ⟨j, a⟩
    exact inferInstanceAs (AlgebraicGeometry.IsAffine (((d.schemeDef_103.X j).affineCover).X a))
  refine of_scheme_ring_hom_lem_2 (s.auxDef_109 ≫ f)
    (d.schemeDef_103.bind fun j => (d.schemeDef_103.X j).affineCover) ?_
  rintro ⟨j, a⟩
  exact ring_hom_lem_24 d j a

end AuxNs3964

end AuxNs6572

end
