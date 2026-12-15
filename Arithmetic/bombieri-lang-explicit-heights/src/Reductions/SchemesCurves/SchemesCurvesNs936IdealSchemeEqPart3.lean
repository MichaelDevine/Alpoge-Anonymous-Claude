import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart66
import Reductions.SchemesCurves.SchemesCurvesNs936SumExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemesCurvesNs936

private theorem ideal_scheme_eq_lem_10 {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
      (I.ideal ⟨⊤, isAffineOpen_top X⟩) = I :=
  Scheme.IdealSheafData.ext_of_isAffine (by simp)

private theorem ideal_eq_lem_330 {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal ↑A) :
    Ideal.map (CommRingCat.Hom.hom e.inv) (Ideal.map (CommRingCat.Hom.hom e.hom) K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

private theorem scheme_exists_of_ideal_lem_6 (A : Type u) [CommRing A]
    [IsNoetherianRing A] (I : (Spec (CommRingCat.of A)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of A)),
      SchemesCurvesNs742 π I ∧ AlgebraicGeometry.IsProper π := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : Ideal A, SchemesCurvesNs936.idealSchemeIdealDef_16 J = I := by
    refine ⟨Ideal.map (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
      (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A))⟩), ?_⟩
    rw [SchemesCurvesNs936.ideal_scheme_eq_lem_60, ideal_eq_lem_330 (Scheme.ΓSpecIso (CommRingCat.of A))]
    exact ideal_scheme_eq_lem_10 I
  refine ⟨SchemesCurvesNs936.idealSchemeIdealDef_6 J, SchemesCurvesNs936.SchemesCurvesNs310.idealDef_60 J, ?_,
    SchemesCurvesNs936.schemes_curves_prop_of_ideal_lem_40 J⟩
  rw [← matrix_eq_zero_lem_168]
  exact SchemesCurvesNs936.schemes_curves_prop_of_ideal_lem_200 J

theorem scheme_exists_of_ideal_lem_16 (R : CommRingCat.{u}) [IsNoetherianRing ↑R]
    (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), SchemesCurvesNs742 π I ∧ AlgebraicGeometry.IsProper π :=
  scheme_exists_of_ideal_lem_6 (↑R) I

theorem schemes_curves_prop_of_ideal_scheme_lem_474 {Y B : Scheme.{u}} [IsAffine Y]
    [IsNoetherianRing Γ(Y, ⊤)] (J : Y.IdealSheafData) {p : B ⟶ Y} (h : SchemesCurvesNs742 p J) :
    AlgebraicGeometry.IsProper p := by
  obtain ⟨Y', π, hπ, h_eq_hyp_2370⟩ :=
    scheme_exists_of_ideal_lem_16 Γ(Y, ⊤) (J.comap Y.isoSpec.inv)
  have hq : SchemesCurvesNs742 (p ≫ Y.isoSpec.hom) (J.comap Y.isoSpec.inv) := h.schemes_curves_prop_of_ideal_scheme_lem_250 Y.isoSpec
  obtain ⟨b, hb⟩ := hπ.convex_measure_prop_lem_20 (p ≫ Y.isoSpec.hom) hq.1
  obtain ⟨a, ha⟩ := hq.convex_measure_prop_lem_20 π hπ.1
  have hab : a ≫ b = 𝟙 Y' := by
    refine hπ.convex_measure_eq_lem_44 hπ.1 ?_ ?_
    · rw [Category.assoc, hb, ha]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 B := by
    refine hq.convex_measure_eq_lem_44 hq.1 ?_ ?_
    · rw [Category.assoc, ha, hb]
    · rw [Category.id_comp]
  have : IsIso b := ⟨a, hba, hab⟩
  have : AlgebraicGeometry.IsProper π := h_eq_hyp_2370
  have hp : b ≫ π ≫ Y.isoSpec.inv = p := by
    rw [← Category.assoc, hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hp]
  infer_instance

private theorem schemes_curves_prop_of_scheme_lem_398 {X X' : Scheme.{u}} (f : X' ⟶ X)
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

private theorem scheme_prop_lem_26 {X : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (U : X.affineOpens) :
    IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := by
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  exact isNoetherianRing_of_ringEquiv _
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv ((U : X.Opens).topIso)).symm

theorem schemes_curves_eq_lem_3982 : IsIdealSchemeEqPred.{u} := by
  intro X X' hX π Z IsConvexMeasureExistsPred82
  have := hX
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @AlgebraicGeometry.IsProper)
    (fun U : X.affineOpens => (U : X.Opens)) (AlgebraicGeometry.iSup_affineOpens_eq_top X) ?_
  intro U
  have : AlgebraicGeometry.IsAffine (U : X.Opens).toScheme := U.2
  have : IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := scheme_prop_lem_26 U
  exact schemes_curves_prop_of_scheme_lem_398 π (U : X.Opens)
    (schemes_curves_prop_of_ideal_scheme_lem_474 (Z.comap (U : X.Opens).ι)
      (IsConvexMeasureExistsPred82.schemes_curves_prop_of_ideal_scheme_lem_8 (U : X.Opens).ι))

theorem schemes_curves_prop_of_ideal_scheme_lem_156 {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) : AlgebraicGeometry.IsProper π :=
  schemes_curves_eq_lem_3982 X X' π I h

theorem schemes_curves_finite_of_ideal_scheme_lem {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) : AlgebraicGeometry.LocallyOfFiniteType π := by
  have := schemes_curves_prop_of_ideal_scheme_lem_156 h
  infer_instance

theorem schemes_curves_prop_of_ideal_scheme_lem_32 {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : SchemesCurvesNs742 π I) : AlgebraicGeometry.QuasiCompact π := by
  have := schemes_curves_prop_of_ideal_scheme_lem_156 h
  infer_instance

end SchemesCurvesNs936
