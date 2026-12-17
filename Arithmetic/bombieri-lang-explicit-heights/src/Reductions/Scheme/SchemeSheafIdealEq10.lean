import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeIdealAlgHomEq
import Reductions.Scheme.SchemeSheafSubmoduleEq3
import Reductions.Scheme.SchemeSheafIdeal12
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace AuxNs6572

private theorem scheme_sheaf_eq_lem_6 {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
      (I.ideal ⟨⊤, isAffineOpen_top X⟩) = I :=
  Scheme.IdealSheafData.ext_of_isAffine (by simp)

private theorem ideal_eq_lem_47 {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal ↑A) :
    Ideal.map (CommRingCat.Hom.hom e.inv) (Ideal.map (CommRingCat.Hom.hom e.hom) K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

private theorem scheme_exists_of_sheaf_lem_2 (A : Type u) [CommRing A]
    [IsNoetherianRing A] (I : (Spec (CommRingCat.of A)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of A)),
      AuxNs5124 π I ∧ AlgebraicGeometry.IsProper π := by
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : Ideal A, AuxNs6572.schemeSheafIdealDef_3 J = I := by
    refine ⟨Ideal.map (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
      (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A))⟩), ?_⟩
    rw [AuxNs6572.scheme_sheaf_lem_18, ideal_eq_lem_47 (Scheme.ΓSpecIso (CommRingCat.of A))]
    exact scheme_sheaf_eq_lem_6 I
  refine ⟨AuxNs6572.schemeIdealDef_5 J, AuxNs6572.SchemePolyNs.schemeIdealRingHomDef J, ?_,
    AuxNs6572.of_ideal_lem_15 J⟩
  rw [← aux_sym_5952]
  exact AuxNs6572.of_ideal_lem_72 J

theorem scheme_exists_of_sheaf_lem_5 (R : CommRingCat.{u}) [IsNoetherianRing ↑R]
    (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), AuxNs5124 π I ∧ AlgebraicGeometry.IsProper π :=
  scheme_exists_of_sheaf_lem_2 (↑R) I

theorem of_scheme_sheaf_lem_232 {Y B : Scheme.{u}} [IsAffine Y]
    [IsNoetherianRing Γ(Y, ⊤)] (J : Y.IdealSheafData) {p : B ⟶ Y} (h : AuxNs5124 p J) :
    AlgebraicGeometry.IsProper p := by
  obtain ⟨Y', π, hπ, h_step_13497⟩ :=
    scheme_exists_of_sheaf_lem_5 Γ(Y, ⊤) (J.comap Y.isoSpec.inv)
  have hq : AuxNs5124 (p ≫ Y.isoSpec.hom) (J.comap Y.isoSpec.inv) := h.comap_of_scheme_sheaf_lem_47 Y.isoSpec
  obtain ⟨b, hb⟩ := hπ.aux_lem_477 (p ≫ Y.isoSpec.hom) hq.1
  obtain ⟨a, ha⟩ := hq.aux_lem_477 π hπ.1
  have hab : a ≫ b = 𝟙 Y' := by
    refine hπ.aux_eq_lem_64 hπ.1 ?_ ?_
    · rw [Category.assoc, hb, ha]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 B := by
    refine hq.aux_eq_lem_64 hq.1 ?_ ?_
    · rw [Category.assoc, ha, hb]
    · rw [Category.id_comp]
  have : IsIso b := ⟨a, hba, hab⟩
  have : AlgebraicGeometry.IsProper π := h_step_13497
  have hp : b ≫ π ≫ Y.isoSpec.inv = p := by
    rw [← Category.assoc, hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hp]
  infer_instance

private theorem of_scheme_lem_237 {X X' : Scheme.{u}} (f : X' ⟶ X)
    (U : X.Opens) (h : AlgebraicGeometry.IsProper (pullback.snd f U.ι)) :
    AlgebraicGeometry.IsProper (AlgebraicGeometry.morphismRestrict f U) := by
  have key : (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
      AlgebraicGeometry.morphismRestrict f U = pullback.snd f U.ι := by
    simp [AlgebraicGeometry.morphismRestrict]
  have h2 : AlgebraicGeometry.IsProper
      ((AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
        AlgebraicGeometry.morphismRestrict f U) := by
    rw [key]; exact h
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.IsProper)
    (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom
    (AlgebraicGeometry.morphismRestrict f U)).mp h2

private theorem of_scheme_lem_301 {X : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (U : X.affineOpens) :
    IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := by
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  exact isNoetherianRing_of_ringEquiv _
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv ((U : X.Opens).topIso)).symm

theorem aux_lem_32509 : schemeSheafDef_7.{u} := by
  intro X X' hX π Z aux_sym_5944
  have := hX
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @AlgebraicGeometry.IsProper)
    (fun U : X.affineOpens => (U : X.Opens)) (AlgebraicGeometry.iSup_affineOpens_eq_top X) ?_
  intro U
  have : AlgebraicGeometry.IsAffine (U : X.Opens).toScheme := U.2
  have : IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := of_scheme_lem_301 U
  exact of_scheme_lem_237 π (U : X.Opens)
    (of_scheme_sheaf_lem_232 (Z.comap (U : X.Opens).ι)
      (aux_sym_5944.comap_of_scheme_sheaf_lem (U : X.Opens).ι))

theorem of_scheme_sheaf_lem_77 {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) : AlgebraicGeometry.IsProper π :=
  aux_lem_32509 X X' π I h

theorem of_scheme_sheaf_lem_241 {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) : AlgebraicGeometry.LocallyOfFiniteType π := by
  have := of_scheme_sheaf_lem_77 h
  infer_instance

theorem of_scheme_sheaf_lem_21 {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) : AlgebraicGeometry.QuasiCompact π := by
  have := of_scheme_sheaf_lem_77 h
  infer_instance

end AuxNs6572
