import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafList9
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeListComapNonempty
import Reductions.Scheme.SchemeSheafListEq23
import Reductions.Scheme.SchemeSheafList30
import Reductions.Scheme.SchemeSheafRingHom21
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs2242

theorem comap_of_scheme_sheaf_lem_83
    (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (aux_sym_9652 : AuxNs588.{u})
    (hspec : ∀ i : ℕ, AuxNs6162 P i (A i) aux_sym_9652)
    (hshift : AuxNs3821 P A)
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_30676 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (h_step_36233 : AuxNs918 S.aux_sym_535 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (h_step_302 : (AuxNs3921.schemeComapDef S q).dim ≤ T.dim)
    (h_step_47210 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (AuxNs3921.schemeComapDef S q).aux_sym_535],
      AuxNs4589 (AuxNs3921.schemeComapDef S q).base
        (AuxNs3921.schemeComapDef S q).aux_sym_535 (AuxNs3921.schemeComapDef S q).ideal
        (AuxNs3921.schemeComapDef S q).mult (H.comap q))
    (h_step_54377 : AuxNs918 (AuxNs3921.schemeComapDef S q).aux_sym_535 [H.comap q]) :
    AuxNs3978 q
      (AuxNs2495.sheafDef_7 hinv T (fun S₀ _ i => A i S₀)
        (AuxNs3921.schemeComapDef S q) (H.comap q)).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv T (fun S₀ _ i => A i S₀) S H).auxDef_2183.toAuxStruct71 := by
  have h_step_45713 : AuxNs3921.schemeComapDef_6 S q S.boundary.length
      = (AuxNs3921.schemeComapDef S q).boundary.length := AuxNs3921.eq_of_scheme_lem_384 S q
  have h_step_50077 := AuxNs3921.schemeDef_100 P hmono A aux_sym_9652 hspec hshift h_step_14244 hinv T h_step_44540 S q hV hO
    h_step_30676 hV' h_step_302 S.boundary.length le_rfl
  rw [h_step_45713] at h_step_50077
  have h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType
      ((SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length).proj
        (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length).length ≫ S.aux_sym_535) :=
    AuxNs1715.aux_lem_32272 h_step_14244 S hV _ _ le_rfl
  have h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
      ((SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef S q).boundary.length).proj
        (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef S q).boundary.length).length
        ≫ (AuxNs3921.schemeComapDef S q).aux_sym_535) :=
    AuxNs1715.aux_lem_32272 h_step_14244 (AuxNs3921.schemeComapDef S q) hV' _ _
      le_rfl
  have hF := SchemeSheafNs17.aux_lem_10635 h_step_14244 hinv P hmono A aux_sym_9652 hspec T h_step_44540 S
    hV hO h_step_30676 H h_step_36233 S.boundary.length le_rfl
  have hF' := SchemeSheafNs17.aux_lem_10635 h_step_14244 hinv P hmono A aux_sym_9652 hspec T h_step_44540
    (AuxNs3921.schemeComapDef S q) hV' (SchemeSheafNs17.le_of_scheme_lem_28 S q hV hO) h_step_302 (H.comap q)
    h_step_54377 (AuxNs3921.schemeComapDef S q).boundary.length le_rfl
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have h_step_27837 : ∀ x : ↥(AuxNs3921.schemeComapDef S q).scheme,
      aux_sym_9990 (AuxNs3921.schemeComapDef S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
    SchemeSheafNs17.le_of_scheme_lem_28 S q hV hO
  have h_step_42469 : (AuxNs3509.sheafListDef_2 S
      (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) h_step_37070
      [AuxNs2495.sheafDef_29 (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    h_step_14244.le_of_sheaf_list_lem_5 hV _ h_step_37070 _ _ h_step_30676
  have h_step_36880 : P (AuxNs3509.sheafListDef_2 S
      (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) h_step_37070
      [AuxNs2495.sheafDef_29 (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) H]
      S.boundary.length).dim := hmono _ _ h_step_42469 h_step_44540
  have h_step_35274 : AuxNs918
      ((SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length).proj
        (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length).length ≫ S.aux_sym_535)
      ([AuxNs2495.sheafDef_29 (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) H] ++
        List.drop S.boundary.length
          ((SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length).boundary
            (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length).length)) := by
    simpa [AuxNs2495.eq_of_sheaf_lem_16] using
      of_sheaf_lem_16 h_step_14244 S hV hO H (@hH hV.fld_2769)
        (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) hF.2.2 _ le_rfl
  have hVU := AuxNs1715.of_sheaf_list_lem_4 h_step_14244 S hV
    (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) h_step_37070
    [AuxNs2495.sheafDef_29 (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) H]
    S.boundary.length h_step_35274
  have h_step_27458 : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q)
      (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef S q).boundary.length) h_step_18158
      [AuxNs2495.sheafDef_29 (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef S q).boundary.length) (H.comap q)]
      (AuxNs3921.schemeComapDef S q).boundary.length).dim ≤ T.dim :=
    h_step_14244.le_of_sheaf_list_lem_5 hV' _ h_step_18158 _ _ h_step_302
  have h_step_33677 : P (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q)
      (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef S q).boundary.length) h_step_18158
      [AuxNs2495.sheafDef_29 (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef S q).boundary.length) (H.comap q)]
      (AuxNs3921.schemeComapDef S q).boundary.length).dim := hmono _ _ h_step_27458 h_step_44540
  have h_step_29586 : AuxNs918
      ((SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef S q).boundary.length).proj
        (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef S q).boundary.length).length
        ≫ (AuxNs3921.schemeComapDef S q).aux_sym_535)
      ([AuxNs2495.sheafDef_29 (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef S q).boundary.length) (H.comap q)] ++
        List.drop (AuxNs3921.schemeComapDef S q).boundary.length
          ((SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
            (AuxNs3921.schemeComapDef S q).boundary.length).boundary
            (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
              (AuxNs3921.schemeComapDef S q).boundary.length).length)) := by
    simpa [AuxNs2495.eq_of_sheaf_lem_16] using
      of_sheaf_lem_16 h_step_14244 (AuxNs3921.schemeComapDef S q) hV'
        (SchemeSheafNs17.le_of_scheme_lem_28 S q hV hO) (H.comap q) (@h_step_47210 hV'.fld_2769)
        (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef S q).boundary.length) hF'.2.2 _ le_rfl
  have hVU' := AuxNs1715.of_sheaf_list_lem_4 h_step_14244 (AuxNs3921.schemeComapDef S q) hV'
    (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
      (AuxNs3921.schemeComapDef S q).boundary.length) h_step_18158
    [AuxNs2495.sheafDef_29 (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
      (AuxNs3921.schemeComapDef S q).boundary.length) (H.comap q)]
    (AuxNs3921.schemeComapDef S q).boundary.length h_step_29586
  have hsep : AuxNs1715.auxDef_10641 S
      (SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length) S.boundary.length := hF.1
  have h_step_54826 : AuxNs1715.auxDef_10641 (AuxNs3921.schemeComapDef S q)
      (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef S q).boundary.length)
      (AuxNs3921.schemeComapDef S q).boundary.length := hF'.1
  simp only [AuxNs3509.of_sheaf_lem_10]
  exact SchemeSheafNs9.comap_of_sheaf_lem_19 (P := P) (A := A) (aux_sym_9652 := aux_sym_9652) (S := S) (q := q)
    (s := SchemeSheafNs17.auxDef_12949 hinv T A S S.boundary.length)
    (s' := SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
      (AuxNs3921.schemeComapDef S q).boundary.length)
    (AuxStruct54 := h_step_50077) (h_step_37070 := h_step_37070) (h_step_18158 := h_step_18158) (hinv := hinv) (T := T) (h_step_14244 := h_step_14244)
    (hspec := hspec 0) (H := H) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_step_27837 := h_step_27837)
    (h_step_42469 := h_step_42469) (h_step_36880 := h_step_36880) (hVU := hVU) (h_step_27458 := h_step_27458) (h_step_33677 := h_step_33677) (hVU' := hVU')
    (hsep := hsep) (h_step_54826 := h_step_54826)

theorem comap_of_scheme_sheaf_lem_25
    (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u})
    (h_step_4513 : _root_.AuxNs6572.AuxNs6528.AuxNs1972)
    (h_step_1849 : _root_.AuxNs6572.SchemeSheafNs17.schemeSheafDef_17.{u})
    (h_step_50493 : _root_.AuxNs6572.SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (aux_sym_9652 : AuxNs588.{u})
    (hspec : ∀ i : ℕ, AuxNs6162 P i (A i) aux_sym_9652)
    (hshift : AuxNs3821 P A)
    (T T' : AuxNs6492.{u}) (h_step_44540 : P T.dim) (h_step_51731 : P T'.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_30676 : S.dim ≤ T.dim)
    (h_step_21618 : ∀ D ∈ S.boundary, D ≠ ⊤)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (h_step_36233 : AuxNs918 S.aux_sym_535 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (h_step_302 : (AuxNs3921.schemeComapDef S q).dim ≤ T'.dim)
    (h_step_47210 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (AuxNs3921.schemeComapDef S q).aux_sym_535],
      AuxNs4589 (AuxNs3921.schemeComapDef S q).base
        (AuxNs3921.schemeComapDef S q).aux_sym_535 (AuxNs3921.schemeComapDef S q).ideal
        (AuxNs3921.schemeComapDef S q).mult (H.comap q))
    (h_step_54377 : AuxNs918 (AuxNs3921.schemeComapDef S q).aux_sym_535 [H.comap q]) :
    AuxNs3978 q
      (AuxNs2495.sheafDef_7 hinv T' (auxDef_658 A T')
        (AuxNs3921.schemeComapDef S q) (H.comap q)).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv T (auxDef_658 A T) S H).auxDef_2183.toAuxStruct71 := by
  rcases le_total T.dim T'.dim with hle | hle
  · rw [of_sheaf_lem_2 h_step_14244 hinv A T T' hle S hV h_step_30676 H]
    exact comap_of_scheme_sheaf_lem_83 h_step_14244 hinv P hmono A aux_sym_9652 hspec hshift T' h_step_51731 S hV hO
      (le_trans h_step_30676 hle) H hH h_step_36233 q hV' h_step_302 h_step_47210 h_step_54377
  · rw [of_sheaf_lem_2 h_step_14244 hinv A T' T hle (AuxNs3921.schemeComapDef S q) hV' h_step_302
      (H.comap q)]
    exact comap_of_scheme_sheaf_lem_83 h_step_14244 hinv P hmono A aux_sym_9652 hspec hshift T h_step_44540 S hV hO h_step_30676
      H hH h_step_36233 q hV' (le_trans h_step_302 hle) h_step_47210 h_step_54377

end AuxNs2242

end AuxNs6572

end
