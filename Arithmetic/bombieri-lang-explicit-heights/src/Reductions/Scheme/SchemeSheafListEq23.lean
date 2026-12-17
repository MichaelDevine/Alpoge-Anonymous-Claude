import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafListEq2
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq15
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeSheafListEq13
import Reductions.Scheme.SchemeSheafList30
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs9

variable (P : ℕ → Prop) (A : ℕ → AuxNs588.{u}) (aux_sym_9652 : AuxNs588.{u})
  (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
  (s' : AuxNs3839 (AuxNs3921.schemeComapDef S q).aux_sym_535 (AuxNs3921.schemeComapDef S q).ideal
      (AuxNs3921.schemeComapDef S q).mult (AuxNs3921.schemeComapDef S q).boundary)
  (AuxStruct54 : AuxNs4672 q s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
  (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
  (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (AuxNs3921.schemeComapDef S q).aux_sym_535))

theorem comap_eq_of_sheaf_lem_19
    (h_step_14244 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (H : S.scheme.IdealSheafData) :
    AuxNs2495.sheafDef_29 s' (H.comap q)
      = (AuxNs2495.sheafDef_29 s H).comap AuxStruct54.auxDef_109 := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h1 : AuxNs2495.sheafDef_29 s' (H.comap q) = s'.aux_sym_166 s'.length (H.comap q) := by
    rw [AuxNs2495.eq_of_sheaf_lem_16, AuxNs1715.eq_of_scheme_sheaf_lem_323]
  have h2 : AuxNs2495.sheafDef_29 s H = s.aux_sym_166 s.length H := by
    rw [AuxNs2495.eq_of_sheaf_lem_16, AuxNs1715.eq_of_scheme_sheaf_lem_323]
  rw [h1, h2]
  exact (AuxNs3921.comap_eq_of_sheaf_lem_5 S q s s' AuxStruct54 h_step_14244 hV hV' H).symm

include AuxStruct54 in
theorem comap_of_sheaf_lem_19
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (h_step_14244 : AuxNs2545.{u})
    (hspec : AuxNs6162 P 0 (A 0) aux_sym_9652)
    (H : S.scheme.IdealSheafData)
    (hV : S.AuxNs91) (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_27837 : ∀ x : ↥(AuxNs3921.schemeComapDef S q).scheme,
      aux_sym_9990 (AuxNs3921.schemeComapDef S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_42469 : (AuxNs3509.sheafListDef_2 S s h_step_37070
        [AuxNs2495.sheafDef_29 s H] S.boundary.length).dim ≤ T.dim)
    (h_step_36880 : P (AuxNs3509.sheafListDef_2 S s h_step_37070
        [AuxNs2495.sheafDef_29 s H] S.boundary.length).dim)
    (hVU : (AuxNs3509.sheafListDef_2 S s h_step_37070
        [AuxNs2495.sheafDef_29 s H] S.boundary.length).AuxNs91)
    (h_step_27458 : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length).dim ≤ T.dim)
    (h_step_33677 : P (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length).dim)
    (hVU' : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length).AuxNs91)
    (hsep : AuxNs1715.auxDef_10641 S s S.boundary.length)
    (h_step_54826 : AuxNs1715.auxDef_10641 (AuxNs3921.schemeComapDef S q) s'
      (AuxNs3921.schemeComapDef S q).boundary.length) :
    AuxNs3978 q
      (AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) (AuxNs3921.schemeComapDef S q) s'
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length 0).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) S s
        [AuxNs2495.sheafDef_29 s H] S.boundary.length 0).auxDef_2183.toAuxStruct71 := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h_step_1992 : AlgebraicGeometry.Smooth AuxStruct54.auxDef_109 := AuxNs4672.aux_lem_770 AuxStruct54
  have aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535) :=
    AuxNs1715.aux_lem_25327 h_step_14244 S hV s s.length le_rfl
  have h_step_51384 : AuxNs2495.sheafDef_29 s' (H.comap q)
      = (AuxNs2495.sheafDef_29 s H).comap AuxStruct54.auxDef_109 :=
    comap_eq_of_sheaf_lem_19 S q s s' AuxStruct54 h_step_14244 hV hV' H
  have hlist : List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap AuxStruct54.auxDef_109)
      [AuxNs2495.sheafDef_29 s H] = [AuxNs2495.sheafDef_29 s' (H.comap q)] :=
    congrArg (fun Z => [Z]) h_step_51384.symm
  have h_step_31071 : AuxNs6492.AuxNs1775
      (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap AuxStruct54.auxDef_109)
        (List.drop S.boundary.length (s.boundary s.length)))
      (List.drop (AuxNs3921.schemeComapDef S q).boundary.length (s'.boundary s'.length)) :=
    AuxNs3921.of_sheaf_list_lem_52
      (AuxNs3921.comap_lem_6 S q s s' AuxStruct54 h_step_14244 hV hV')
  have e1 : ((AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
        S.boundary.length).aux_sym_1880 (s'.obj s'.length)
      (AuxStruct54.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
        S.boundary.length).aux_sym_535) AuxStruct54.auxDef_109).boundary
      = List.map (fun D => D.comap AuxStruct54.auxDef_109)
        (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
          S.boundary.length).boundary :=
    AuxNs6492.comap_eq_of_scheme_lem_41 _ _ _ _
  have e2 := AuxNs3509.eq_of_sheaf_list_lem S s h_step_37070
    [AuxNs2495.sheafDef_29 s H] S.boundary.length
  have aux_sym_7858 := AuxNs3509.eq_of_sheaf_list_lem (AuxNs3921.schemeComapDef S q) s' h_step_18158
    [AuxNs2495.sheafDef_29 s' (H.comap q)] (AuxNs3921.schemeComapDef S q).boundary.length
  have hbe : AuxNs6492.AuxNs1775
      ((AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
          S.boundary.length).aux_sym_1880 (s'.obj s'.length)
        (AuxStruct54.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
          S.boundary.length).aux_sym_535) AuxStruct54.auxDef_109).boundary
      (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length).boundary := by
    rw [e1, e2, aux_sym_7858, h_step_51384]
    exact AuxNs3921.of_sheaf_list_lem_40 h_step_31071
  have h_step_54454 : List.take (0 + 1)
        (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length).boundary
      = List.take (0 + 1)
        ((AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
            S.boundary.length).aux_sym_1880 (s'.obj s'.length)
          (AuxStruct54.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
            S.boundary.length).aux_sym_535) AuxStruct54.auxDef_109).boundary := by
    have t : [AuxNs2495.sheafDef_29 s' (H.comap q)]
        = [(AuxNs2495.sheafDef_29 s H).comap AuxStruct54.auxDef_109] := congrArg (fun Z => [Z]) h_step_51384
    rw [e1, e2, aux_sym_7858]
    exact t
  have h_step_18426 : 0 < (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
      S.boundary.length).boundary.length := by
    rw [e2]
    simp
  have h_step_9871 : 0 < (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
      [AuxNs2495.sheafDef_29 s' (H.comap q)]
      (AuxNs3921.schemeComapDef S q).boundary.length).boundary.length := by
    rw [aux_sym_7858]
    simp
  have h_step_30176 := AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S hV hm hO s h_step_37070
    [AuxNs2495.sheafDef_29 s H] S.boundary.length hVU
  have h_step_36136 := AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S hV hm hO s h_step_37070
    [AuxNs2495.sheafDef_29 s H] S.boundary.length hVU
  have h_step_54883 := AuxNs1396.of_sheaf_list_lem_13 h_step_14244 (AuxNs3921.schemeComapDef S q) hV' hm h_step_27837 s'
    h_step_18158 [AuxNs2495.sheafDef_29 s' (H.comap q)]
    (AuxNs3921.schemeComapDef S q).boundary.length hVU'
  have hpb := AuxNs3921.sheaf_list_lem_7 S q s s' AuxStruct54 h_step_14244 hV hV' h_step_37070 h_step_18158 aux_sym_4595
    [AuxNs2495.sheafDef_29 s H] S.boundary.length
    (AuxNs3921.schemeComapDef S q).boundary.length
  have h_step_8288 : List.append
        (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap AuxStruct54.auxDef_109)
          [AuxNs2495.sheafDef_29 s H])
        (List.drop (AuxNs3921.schemeComapDef S q).boundary.length (s'.boundary s'.length))
      = (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length).boundary :=
    (congrArg (fun L => List.append L
      (List.drop (AuxNs3921.schemeComapDef S q).boundary.length (s'.boundary s'.length)))
      hlist).trans aux_sym_7858.symm
  have h_step_28360 :
      ((AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
          S.boundary.length).aux_sym_1880 (s'.obj s'.length)
        (AuxStruct54.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
          S.boundary.length).aux_sym_535) AuxStruct54.auxDef_109).aux_sym_5079
        (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length).boundary
      = AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length :=
    ((congrArg (fun L =>
        ((AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
            S.boundary.length).aux_sym_1880 (s'.obj s'.length)
          (AuxStruct54.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
            S.boundary.length).aux_sym_535) AuxStruct54.auxDef_109).aux_sym_5079 L) h_step_8288).symm.trans hpb).trans
      (congrArg (fun E => AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 E
        (AuxNs3921.schemeComapDef S q).boundary.length) hlist)
  have h_step_19788 : ∀ W : AuxNs6492.{u},
      W = AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length → W.AuxNs91 := by
    intro W hW
    subst hW
    exact hVU'
  have h_step_28736 : ∀ W : AuxNs6492.{u},
      W = AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length → P W.dim := by
    intro W hW
    subst hW
    exact h_step_33677
  have h_step_16313 : ∀ W : AuxNs6492.{u},
      W = AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length → W.auxDef_7325 := by
    intro W hW
    subst hW
    exact h_step_54883
  have h_step_693 : ∀ W : AuxNs6492.{u},
      W = AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length → 0 < W.boundary.length := by
    intro W hW
    subst hW
    exact h_step_9871
  have h_step_7658 : ∀ W : AuxNs6492.{u},
      W = AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length →
      ∀ hft : AlgebraicGeometry.LocallyOfFiniteType W.aux_sym_535, W.auxDef_9185 hft := by
    intro W hW hft
    subst hW
    exact AuxNs1396.of_sheaf_list_lem_41 h_step_14244 (AuxNs3921.schemeComapDef S q) hV' hm h_step_27837 s' h_step_18158
      [AuxNs2495.sheafDef_29 s' (H.comap q)]
      (AuxNs3921.schemeComapDef S q).boundary.length hVU'
  have h_step_7157 := @AuxNs6162.fld_2714 P 0 (A 0) aux_sym_9652 hspec
    (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H] S.boundary.length)
    hVU h_step_36880 h_step_30176 h_step_36136 h_step_18426 (s'.obj s'.length)
    (AuxStruct54.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
      S.boundary.length).aux_sym_535) AuxStruct54.auxDef_109 (AuxNs4672.aux_lem_770 AuxStruct54) rfl
    (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
      [AuxNs2495.sheafDef_29 s' (H.comap q)]
      (AuxNs3921.schemeComapDef S q).boundary.length).boundary
    hbe h_step_54454 (h_step_19788 _ h_step_28360) (h_step_28736 _ h_step_28360) (h_step_16313 _ h_step_28360) (h_step_7658 _ h_step_28360 _)
    (h_step_693 _ h_step_28360)
  have hp : AuxStruct54.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070
        [AuxNs2495.sheafDef_29 s H] S.boundary.length).aux_sym_535
      = (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length).aux_sym_535 :=
    (congrArg (fun mm => AuxStruct54.auxDef_109 ≫ mm)
        (AuxNs3509.eq_of_sheaf_list_lem_12 S s h_step_37070
          [AuxNs2495.sheafDef_29 s H] S.boundary.length)).trans
      ((AuxNs3921.aux_lem_11981 S q s s' AuxStruct54).trans
        (AuxNs3509.eq_of_sheaf_list_lem_12 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length).symm)
  have hI : (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
        S.boundary.length).ideal.comap AuxStruct54.auxDef_109
      = (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length).ideal :=
    (congrArg (fun J => J.comap AuxStruct54.auxDef_109)
        (AuxNs1396.eq_of_sheaf_list_lem_25 S s h_step_37070
          [AuxNs2495.sheafDef_29 s H] S.boundary.length)).trans
      ((AuxNs3921.comap_eq_lem_11 S q s s' AuxStruct54 h_step_14244 hV hV' h_step_37070 h_step_18158 aux_sym_4595).trans
        (AuxNs1396.eq_of_sheaf_list_lem_25 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length).symm)
  have aux_sym_3668 : (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
        S.boundary.length).mult
      = (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length).mult :=
    (AuxNs3509.eq_of_sheaf_list_lem_9 S s h_step_37070
        [AuxNs2495.sheafDef_29 s H] S.boundary.length).trans
      (AuxNs3509.eq_of_sheaf_list_lem_9 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length).symm
  have inner : AuxNs3978 AuxStruct54.auxDef_109
      (A 0 (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
          [AuxNs2495.sheafDef_29 s' (H.comap q)]
          (AuxNs3921.schemeComapDef S q).boundary.length)).toAuxStruct71
      (A 0 (AuxNs3509.sheafListDef_2 S s h_step_37070 [AuxNs2495.sheafDef_29 s H]
          S.boundary.length)).toAuxStruct71 :=
    of_scheme_sheaf_lem_74 (A 0) _ _ _ _ AuxStruct54.auxDef_109 _ _ _ _ _ _ _ _ hp hI aux_sym_3668 rfl h_step_7157
  have h_step_16551 : 0 < ([AuxNs2495.sheafDef_29 s H] ++
      (s.boundary s.length).drop S.boundary.length).length := by simp
  have h_step_48789 : 0 < ([AuxNs2495.sheafDef_29 s' (H.comap q)] ++
      (s'.boundary s'.length).drop (AuxNs3921.schemeComapDef S q).boundary.length).length := by simp
  obtain ⟨aux_sym_1068, heq, -⟩ := AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A aux_sym_9652 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s
    [AuxNs2495.sheafDef_29 s H] S.boundary.length h_step_37070 h_step_42469 h_step_36880 hVU h_step_16551
    (SchemeSheafNs17.aux_eq_lem_3191 S s S.boundary.length hsep)
  obtain ⟨h_step_19234, heq', -⟩ := AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A aux_sym_9652 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) (AuxNs3921.schemeComapDef S q) hV' hm h_step_27837 s'
    [AuxNs2495.sheafDef_29 s' (H.comap q)] (AuxNs3921.schemeComapDef S q).boundary.length
    h_step_18158 h_step_27458 h_step_33677 hVU' h_step_48789
    (SchemeSheafNs17.aux_eq_lem_3191 (AuxNs3921.schemeComapDef S q) s'
      (AuxNs3921.schemeComapDef S q).boundary.length h_step_54826)
  rw [heq, heq']
  exact of_scheme_sheaf_lem_152 q s _ s' _ hinv AuxStruct54
    (inner.nonempty_of_scheme_lem_2.some.toAuxStruct29)

include AuxStruct54 in
def sheafComapDef_11
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (h_step_14244 : AuxNs2545.{u})
    (hspec : AuxNs6162 P 0 (A 0) aux_sym_9652)
    (H : S.scheme.IdealSheafData)
    (hV : S.AuxNs91) (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_27837 : ∀ x : ↥(AuxNs3921.schemeComapDef S q).scheme,
      aux_sym_9990 (AuxNs3921.schemeComapDef S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_42469 : (AuxNs3509.sheafListDef_2 S s h_step_37070
        [AuxNs2495.sheafDef_29 s H] S.boundary.length).dim ≤ T.dim)
    (h_step_36880 : P (AuxNs3509.sheafListDef_2 S s h_step_37070
        [AuxNs2495.sheafDef_29 s H] S.boundary.length).dim)
    (hVU : (AuxNs3509.sheafListDef_2 S s h_step_37070
        [AuxNs2495.sheafDef_29 s H] S.boundary.length).AuxNs91)
    (h_step_27458 : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length).dim ≤ T.dim)
    (h_step_33677 : P (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length).dim)
    (hVU' : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length).AuxNs91)
    (hsep : AuxNs1715.auxDef_10641 S s S.boundary.length)
    (h_step_54826 : AuxNs1715.auxDef_10641 (AuxNs3921.schemeComapDef S q) s'
      (AuxNs3921.schemeComapDef S q).boundary.length) :
    AuxNs4672 q
      (AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) (AuxNs3921.schemeComapDef S q) s'
        [AuxNs2495.sheafDef_29 s' (H.comap q)]
        (AuxNs3921.schemeComapDef S q).boundary.length 0).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) S s
        [AuxNs2495.sheafDef_29 s H] S.boundary.length 0).auxDef_2183.toAuxStruct71 :=
  (AuxNs3978.nonempty_of_scheme_lem_2
    (comap_of_sheaf_lem_19 (P := P) (A := A) (aux_sym_9652 := aux_sym_9652) (S := S) (q := q)
      (s := s) (s' := s') (AuxStruct54 := AuxStruct54) (h_step_37070 := h_step_37070) (h_step_18158 := h_step_18158)
      (hinv := hinv) (T := T) (h_step_14244 := h_step_14244) (hspec := hspec) (H := H)
      (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_step_27837 := h_step_27837)
      (h_step_42469 := h_step_42469) (h_step_36880 := h_step_36880) (hVU := hVU)
      (h_step_27458 := h_step_27458) (h_step_33677 := h_step_33677) (hVU' := hVU')
      (hsep := hsep) (h_step_54826 := h_step_54826))).some

end SchemeSheafNs9

end AuxNs6572

end
