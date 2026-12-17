import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafListEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace aux_sym_694

theorem aux_sym_10204 (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) (hpb : IsPullback σ' ψ φ σ) (hφ : AlgebraicGeometry.Smooth φ) :
    AlgebraicGeometry.Smooth ψ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hpb hφ

theorem comap_ne_of_scheme_sheaf_lem_4 (X Y : Scheme.{u}) (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (aux_sym_5944 : Z ≠ ⊤) : Z.comap h ≠ ⊤ := by
  intro hc
  have hsupp : ((Z.comap h).support : Set Y) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 (Z.comap h)).1 hc
  have aux_sym_8036 : ((Z.support : Set X)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun he =>
      aux_sym_5944 ((AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 Z).2 he)
  obtain ⟨x, hx⟩ := aux_sym_8036
  obtain ⟨y, rfl⟩ := AlgebraicGeometry.Surjective.surj (f := h) x
  have hy0 : y ∉ ((Z.comap h).support : Set Y) := by
    rw [hsupp]
    simp
  have hy : AuxNs6572.sheafIdealDef (Z.comap h) y = ⊤ := by
    by_contra hcon
    exact hy0 ((AuxNs6572.iff_of_sheaf_lem_13 _ _).2 hcon)
  rw [AuxNs6572.comap_of_scheme_sheaf_lem_79] at hy
  have h_step_16173 : AuxNs6572.sheafIdealDef Z (h.base y) ≠ ⊤ :=
    (AuxNs6572.iff_of_sheaf_lem_13 _ _).1 hx
  have hle := IsLocalRing.le_maximalIdeal h_step_16173
  have hsub := (Ideal.map_mono (f := (h.stalkMap y).hom) hle).trans
    (IsLocalRing.map_maximalIdeal_le (h.stalkMap y).hom)
  rw [hy] at hsub
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hsub)

theorem comap_eq_of_scheme_lem_20 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.aux_sym_535 = q) (m : ℕ) :
    aux_sym_2398 (T.ideal.comap h) m = ⇑h ⁻¹' aux_sym_2398 T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  exact AuxNs6572.aux_sym_2465 T.base T.aux_sym_535 h T.ideal m

private theorem eq_of_sheaf_list_lem_5 (T : AuxNs6492.{u})
    (E F : List T.scheme.IdealSheafData) :
    (T.aux_sym_5079 E).aux_sym_5079 F = T.aux_sym_5079 F := rfl

private theorem of_sheaf_list_lem_36 (S : AuxNs6492.{u})
    (E : List S.scheme.IdealSheafData) (h_step_31046 : AuxNs6492.AuxNs1775 S.boundary E)
    (hV : (S.aux_sym_5079 E).AuxNs91) : S.AuxNs91 := by
  have h1 : ((S.aux_sym_5079 E).aux_sym_5079 S.boundary).AuxNs91 :=
    AuxNs6492.aux_lem_28706 _ _ hV h_step_31046.symm
  rw [eq_of_sheaf_list_lem_5, AuxNs6492.aux_eq_lem_16099] at h1
  exact h1

theorem scheme_sheaf_lem_7 :
    ∀ (T : AuxNs6492.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 → (T.aux_sym_1880 Y q h).AuxNs91 := by
  intro T Y q h E' h_step_31046 hV
  exact of_sheaf_list_lem_36 (T.aux_sym_1880 Y q h) E' h_step_31046 hV

theorem scheme_sheaf_lt_lem
    {hres : AuxNs5746.{u}} {hno : schemeSheafDef_62.{u}}
    (h_step_46701 : SchemeSheafRingHomStruct2 hres hno)
    (h_step_24221 : ∀ (T : AuxNs6492.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 → (T.aux_sym_1880 Y q h).AuxNs91) :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
        ∀ (E' : List Y.IdealSheafData),
          AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary →
            ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
              schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 =
                (schemeSheafDef_33 T j hj).comap h := by
  intro T hV Y q h aux_sym_4595 hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV'
  have : AlgebraicGeometry.Smooth h := aux_sym_4595
  have hj' : j < (T.aux_sym_1880 Y q h).boundary.length := by
    simpa [AuxNs6492.comap_eq_of_scheme_lem_41] using hj
  have aux_sym_5794 : (T.aux_sym_1880 Y q h).AuxNs91 := h_step_24221 T Y q h E' h_step_31046 hV'
  rw [of_scheme_sheaf_lem_272 T j Y q h E' h_step_34832 hj' h_step_54454]
  exact h_step_46701.fld_1061 T hV Y q h hq aux_sym_5794 j hj hj'

theorem scheme_sheaf_lt_lem_2 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} (h_step_46701 : SchemeSheafRingHomStruct2 hres hno) :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
        ∀ (E' : List Y.IdealSheafData),
          AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary →
            ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
              schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 =
                (schemeSheafDef_33 T j hj).comap h :=
  scheme_sheaf_lt_lem h_step_46701
    scheme_sheaf_lem_7

end aux_sym_694

end AuxNs6572
