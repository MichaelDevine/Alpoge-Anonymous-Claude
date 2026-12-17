import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem scheme_eq_of_sheaf_lem {S X : Scheme.{u}} (f : S ⟶ X) (Z : S.IdealSheafData) :
    schemeSheafDef_75 f Z = Scheme.Hom.ker (Z.subschemeι ≫ f) :=
  rfl

theorem eq_of_scheme_sheaf_lem_86 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(schemeSheafDef_75 ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) := by
  have hqc : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ ι) := inferInstance
  have aux_sym_446 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι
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
    aux_sym_446.isClosedMap _ Z.support.2
  have hsup : (↑(AlgebraicGeometry.Scheme.Hom.ker (Z.subschemeι ≫ ι)).support : Set ↥X)
      = closure (Set.range ⇑(Z.subschemeι ≫ ι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [scheme_eq_of_sheaf_lem, hsup, hcomp, hclosed.closure_eq]

private theorem scheme_eq_lem_42 {W X : Scheme.{u}} (g : W ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ e : W ≅ (Scheme.Hom.ker g).subscheme,
      e.hom ≫ (Scheme.Hom.ker g).subschemeι = g :=
  ⟨asIso (Scheme.Hom.toImage g), Scheme.Hom.toImage_imageι g⟩

private theorem of_scheme_lem_122 {A A' B : Scheme.{u}} (e : A ≅ A') (p : A' ⟶ B)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ p)) : AlgebraicGeometry.Smooth p := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ p) := h
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ p) := inferInstance
  simpa using h2

theorem of_scheme_sheaf_lem_277 {S X B : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) (f : X ⟶ B)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ ι ≫ f)) :
    AlgebraicGeometry.Smooth ((schemeSheafDef_75 ι Z).subschemeι ≫ f) := by
  have : AlgebraicGeometry.IsClosedImmersion (Z.subschemeι ≫ ι) := inferInstance
  obtain ⟨e, he⟩ := scheme_eq_lem_42 (Z.subschemeι ≫ ι)
  rw [scheme_eq_of_sheaf_lem ι Z]
  refine of_scheme_lem_122 e _ ?_
  rw [← Category.assoc, he, Category.assoc]
  exact h

namespace AuxStruct155

theorem eq_of_scheme_sheaf_lem_205 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (CategoryStruct.id X) Z) (d : AuxStruct155 X) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).proj 0 = CategoryStruct.id X := by
  rw [AuxStruct155.aux_eq_lem_45, AuxStruct155.aux_eq_lem_14726, CategoryTheory.Iso.refl_hom]

theorem eq_of_scheme_sheaf_lem_250 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (CategoryStruct.id X) Z) (d : AuxStruct155 X) (t : ℕ) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).proj (t + 1) = d.proj t := by
  induction t with
  | zero =>
    have e1 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).proj (0 + 1)
        = (AuxStruct155.sheaf_aux Z aux_sym_5944 d).map 0 ≫ (AuxStruct155.sheaf_aux Z aux_sym_5944 d).proj 0 :=
      AuxStruct155.aux_sym_4439 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) 0
    have e2 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).proj 0 = (AuxStruct155.sheaf_aux Z aux_sym_5944 d).isoZero.hom :=
      AuxStruct155.aux_eq_lem_45 (AuxStruct155.sheaf_aux Z aux_sym_5944 d)
    have aux_sym_7858 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).isoZero = Iso.refl X :=
      AuxStruct155.aux_eq_lem_14726 Z aux_sym_5944 d
    have aux_sym_755 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).map 0 = d.isoZero.hom :=
      AuxStruct155.aux_eq_lem_16526 Z aux_sym_5944 d
    have aux_sym_6595 : d.proj 0 = d.isoZero.hom := AuxStruct155.aux_eq_lem_45 d
    rw [e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595]
    exact Category.comp_id _
  | succ n ih =>
    have e1 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).proj (n + 1 + 1)
        = (AuxStruct155.sheaf_aux Z aux_sym_5944 d).map (n + 1) ≫ (AuxStruct155.sheaf_aux Z aux_sym_5944 d).proj (n + 1) :=
      AuxStruct155.aux_sym_4439 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) (n + 1)
    have e2 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).map (n + 1) = d.map n :=
      AuxStruct155.aux_eq_lem_8395 Z aux_sym_5944 d n
    rw [e1, e2, ih]
    exact (AuxStruct155.aux_sym_4439 d n).symm

theorem eq_of_scheme_sheaf_lem_293 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (CategoryStruct.id X) Z) (d : AuxStruct155 X)
    (I I₁ : X.IdealSheafData) (m : ℕ)
    (h1 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).schemeSheafComapDef_4 I m 1 = I₁.comap d.isoZero.hom) (t : ℕ) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).schemeSheafComapDef_4 I m (t + 1) = d.schemeSheafComapDef_4 I₁ m t := by
  induction t with
  | zero => exact h1.trans (d.comap_eq_of_scheme_sheaf_lem_220 I₁ m).symm
  | succ n ih =>
    rewrite [AuxStruct155.comap_of_scheme_sheaf_lem_99 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) I m (n + 1),
      AuxStruct155.comap_of_scheme_sheaf_lem_99 d I₁ m n, ih,
      AuxStruct155.aux_eq_lem_8395 Z aux_sym_5944 d n, AuxStruct155.aux_eq_lem_362 Z aux_sym_5944 d n]
    rfl

theorem eq_of_scheme_sheaf_lem_119 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (CategoryStruct.id X) Z) (d : AuxStruct155 X)
    (E E₁ : List X.IdealSheafData)
    (h1 : (AuxStruct155.sheaf_aux Z aux_sym_5944 d).aux_sym_5934 E 1
      = List.map (fun D => D.comap d.isoZero.hom) E₁) (t : ℕ) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).aux_sym_5934 E (t + 1) = d.aux_sym_5934 E₁ t := by
  induction t with
  | zero =>
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88]
      exact h1
  | succ n ih =>
      rw [AuxStruct155.of_scheme_sheaf_lem_39 (AuxStruct155.sheaf_aux Z aux_sym_5944 d) E (n + 1),
        AuxStruct155.of_scheme_sheaf_lem_39 d E₁ n, ih, AuxStruct155.aux_eq_lem_8395 Z aux_sym_5944 d n,
        AuxStruct155.aux_eq_lem_362 Z aux_sym_5944 d n]
      all_goals rfl

end AuxStruct155

namespace aux_sym_694

theorem of_sheaf_list_lem_53 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Smooth
      (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).subschemeι ≫
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535)) := by
  have aux_sym_4595 := s.aux_sym_4760 t ht
  have h_step_13798 := aux_lem_3307 hres hno T j hj I₀ E₀ s hpr t
  have h2 : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535)
      = s.aux_sym_535 t ≫ (auxDef_10328 T j hj I₀ E₀ ≫ T.aux_sym_535) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg
          (fun g : ((AuxNs3839.aux_decl_829 s).obj t ⟶ T.scheme) => g ≫ T.aux_sym_535)
          h_step_13798).trans (Category.assoc _ _ _))
  have key : AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫
      (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535))) :=
    Eq.mpr
      (congrArg
        (fun g : ((AuxNs3839.aux_decl_829 s).obj t ⟶ Spec (CommRingCat.of T.base)) =>
          AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫ g)) h2)
      aux_sym_4595
  exact Eq.mpr
    (congrArg
      (fun Z : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData =>
        AlgebraicGeometry.Smooth (Z.subschemeι ≫
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535)))
      (of_sheaf_list_lem_49 hres hno T j hj I₀ E₀ s hpr t))
    (of_scheme_sheaf_lem_277 (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535) key)

theorem of_sheaf_list_lem_47 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (t : ℕ) :
    (↑((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t)) =
      ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ''
        (↑((AuxNs3839.aux_decl_829 s).center t).support :
          Set ↥((AuxNs3839.aux_decl_829 s).obj t)) := by
  have h1 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t =
      schemeSheafDef_75 (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) (s.center t) :=
    of_sheaf_list_lem_49 hres hno T j hj I₀ E₀ s hpr t
  have h2 : (AuxNs3839.aux_decl_829 s).center t = s.center t :=
    AuxNs3839.aux_eq_lem_11563 s t
  rw [h1, h2]
  exact eq_of_scheme_sheaf_lem_86
    (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) (s.center t)

end aux_sym_694

end AuxNs6572
