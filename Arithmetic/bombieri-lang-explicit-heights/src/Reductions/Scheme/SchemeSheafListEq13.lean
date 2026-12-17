import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList40
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafListEq2
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList52
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq15
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafList30
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafListEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs703

private theorem eq_of_list_lem_33 {α : Type v} (L : List α) (i : ℕ)
    (h : i < L.length) : L.take i ++ L[i] :: L.drop (i + 1) = L := by
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

private theorem of_scheme_sheaf_lem_44 {X : Scheme.{u}} (L₁ L₂ L₂' : List X.IdealSheafData)
    (h : L₂ = L₂') (hbe : AuxNs6492.AuxNs1775 L₁ L₂') :
    AuxNs6492.AuxNs1775 L₁ L₂ := by
  subst h
  exact hbe

private theorem of_scheme_sheaf_lem_192 {X : Scheme.{u}} (L₁ L₁' L₂ L₂' : List X.IdealSheafData)
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hbe : AuxNs6492.AuxNs1775 L₁' L₂') :
    AuxNs6492.AuxNs1775 L₁ L₂ := by
  subst h₁
  subst h₂
  exact hbe

private theorem of_scheme_lem_332 {X₀ Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) (h_step_5885 : AuxStruct71 X₀)
    {t₁ t₂ : AuxStruct71 Y₀} (h : t₁ = t₂) (hp : AuxNs3978 φ t₁ h_step_5885) :
    AuxNs3978 φ t₂ h_step_5885 := by
  subst h
  exact hp

private theorem aux_lem_16848 (F : AuxNs588.{u}) {X₀ : Scheme.{u}}
    (h_step_5885 : AuxStruct71 X₀) {T₁ T₂ : AuxNs6492.{u}} (h : T₁ = T₂)
    (φ₁ : T₁.scheme ⟶ X₀) (φ₂ : T₂.scheme ⟶ X₀) (hφ : HEq φ₁ φ₂)
    (hp : AuxNs3978 φ₁ (F T₁).toAuxStruct71 h_step_5885) :
    AuxNs3978 φ₂ (F T₂).toAuxStruct71 h_step_5885 := by
  subst h
  have hee : φ₁ = φ₂ := eq_of_heq hφ
  subst hee
  exact hp

private theorem aux_lem_9866 {T₁ T₂ : AuxNs6492.{u}} (h : T₁ = T₂) (aux_sym_6589 : T₂.AuxNs91) :
    T₁.AuxNs91 := by
  subst h
  exact aux_sym_6589

private theorem aux_lem_31346 {T₁ T₂ : AuxNs6492.{u}} (h : T₁ = T₂) (P : ℕ → Prop)
    (hp : P T₂.dim) : P T₁.dim := by
  subst h
  exact hp

private theorem aux_lem_12607 {T₁ T₂ : AuxNs6492.{u}} (h : T₁ = T₂)
    (ho : T₂.auxDef_7325) : T₁.auxDef_7325 := by
  subst h
  exact ho

private theorem aux_lem_33172 {T₁ T₂ : AuxNs6492.{u}} (h : T₁ = T₂)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.aux_sym_535) :
    AlgebraicGeometry.LocallyOfFiniteType T₁.aux_sym_535 := by
  subst h
  exact h₂

private theorem aux_lem_12686 {T₁ T₂ : AuxNs6492.{u}} (h : T₁ = T₂)
    (h₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.aux_sym_535)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.aux_sym_535)
    (hd : T₂.auxDef_9185 h₂) : T₁.auxDef_9185 h₁ := by
  subst h
  exact hd

private theorem of_scheme_sheaf_lem_163
    (P : ℕ → Prop) (A : ℕ → AuxNs588.{u}) (j c : ℕ)
    (hshift : AuxNs3821 P A)
    (W : AuxNs6492.{u}) (h_step_18222 : P W.dim) (h_step_11963 : W.auxDef_7325)
    (h_step_37378 : AlgebraicGeometry.LocallyOfFiniteType W.aux_sym_535) (h_step_15989 : W.auxDef_9185 h_step_37378)
    (E₁ E₂ E₁' E₂' : List W.scheme.IdealSheafData) (aux_sym_4569 : W.scheme.IdealSheafData)
    (h_step_44037 : AuxNs6492.AuxNs1775 E₁ E₁')
    (h_step_41781 : AuxNs6492.AuxNs1775 E₂ E₂')
    (hlen : E₁.length = j) (hlen' : E₁'.length = c)
    (hV1 : (W.aux_sym_5079 (E₁ ++ aux_sym_4569 :: E₂)).AuxNs91)
    (hV2 : (W.aux_sym_5079 (E₁' ++ aux_sym_4569 :: E₂')).AuxNs91)
    {X₀ : Scheme.{u}} (φ : (W.aux_sym_5079 (E₁ ++ aux_sym_4569 :: E₂)).scheme ⟶ X₀)
    (h_step_5885 : AuxStruct71 X₀)
    (aux_sym_3375 : AuxNs3978 φ (A j (W.aux_sym_5079 (E₁ ++ aux_sym_4569 :: E₂))).toAuxStruct71 h_step_5885) :
    AuxNs3978 φ (A c (W.aux_sym_5079 (E₁' ++ aux_sym_4569 :: E₂'))).toAuxStruct71 h_step_5885 := by
  have h_step_12015 := hshift.shift W h_step_18222 h_step_11963 h_step_37378 h_step_15989 E₁ E₂ E₁' E₂' aux_sym_4569 h_step_44037 h_step_41781 hV1 hV2
  rw [hlen, hlen'] at h_step_12015
  exact AuxNs3978.aux_lem_132 aux_sym_3375 h_step_12015

private theorem of_scheme_sheaf_lem_112
    (P : ℕ → Prop) (A : ℕ → AuxNs588.{u}) (aux_sym_9652 : AuxNs588.{u}) (j c : ℕ)
    (hspec : AuxNs6162 P j (A j) aux_sym_9652) (hshift : AuxNs3821 P A)
    (V : AuxNs6492.{u}) (h_step_2033 : V.AuxNs91) (hP : P V.dim) (hO : V.auxDef_7325)
    (h_step_39772 : AlgebraicGeometry.LocallyOfFiniteType V.aux_sym_535) (h_step_46571 : V.auxDef_9185 h_step_39772)
    (Y : Scheme.{u}) (h_step_6418 : Y ⟶ Spec (CommRingCat.of V.base)) (aux_sym_5060 : Y ⟶ V.scheme)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_5060) (h_step_31961 : aux_sym_5060 ≫ V.aux_sym_535 = h_step_6418)
    (LT : List Y.IdealSheafData)
    (h_step_27765 : ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079 LT).AuxNs91)
    (hP' : P ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079 LT).dim)
    (h_step_27837 : ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079 LT).auxDef_7325)
    (h_step_30637 : AlgebraicGeometry.LocallyOfFiniteType
      ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079 LT).aux_sym_535)
    (h_step_30566 : ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079 LT).auxDef_9185 h_step_30637)
    (aux_sym_3085 : List V.scheme.IdealSheafData) (h_step_47016 : V.boundary = aux_sym_3085)
    (h_step_25918 : j < aux_sym_3085.length) (h_step_45000 : c < LT.length)
    (h_step_29053 : (aux_sym_3085[j]'h_step_25918).comap aux_sym_5060 = LT[c]'h_step_45000)
    (h_step_27684 : AuxNs6492.AuxNs1775 (aux_sym_3085.map (fun D => D.comap aux_sym_5060)) LT)
    (hpre : AuxNs6492.AuxNs1775 ((aux_sym_3085.take j).map (fun D => D.comap aux_sym_5060)) (LT.take c))
    (h_step_26989 : AuxNs6492.AuxNs1775 ((aux_sym_3085.drop (j + 1)).map (fun D => D.comap aux_sym_5060))
      (LT.drop (c + 1))) :
    AuxNs3978 aux_sym_5060 (A c ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079 LT)).toAuxStruct71
      (A j V).toAuxStruct71 := by
  have := aux_sym_4595
  have h_step_2517 : (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).boundary = aux_sym_3085.map (fun D => D.comap aux_sym_5060) :=
    (AuxNs6492.comap_eq_of_scheme_lem_41 V Y h_step_6418 aux_sym_5060).trans
      (congrArg (List.map (fun D => D.comap aux_sym_5060)) h_step_47016)
  have h_step_43549 : j < V.boundary.length := by
    rw [h_step_47016]
    exact h_step_25918
  have h_step_34430 : (aux_sym_3085.map (fun D => D.comap aux_sym_5060)).length = aux_sym_3085.length := by simp
  have h_step_45336 : (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).boundary.length = aux_sym_3085.length := by
    rw [h_step_2517]
    exact h_step_34430
  have h_step_35777 : j < (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).boundary.length := by
    rw [h_step_45336]
    exact h_step_25918
  have h_step_42658 : P (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).dim := hP'
  have h_step_16311 : (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).auxDef_7325 := h_step_27837
  have h_step_37378 : AlgebraicGeometry.LocallyOfFiniteType (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_535 := h_step_30637
  have h_step_5674 : (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).auxDef_9185 h_step_37378 := h_step_30566
  have h_step_1916 : AuxNs6492.AuxNs1775 LT (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).boundary :=
    of_scheme_sheaf_lem_44 LT (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).boundary
      (aux_sym_3085.map (fun D => D.comap aux_sym_5060)) h_step_2517 h_step_27684.symm
  have h_step_45544 : (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).AuxNs91 :=
    AuxNs6492.aux_lem_28706 ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079 LT)
      (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).boundary h_step_27765 h_step_1916
  have h_step_19935 : (aux_sym_3085.take j).map (fun D => D.comap aux_sym_5060) ++ (LT[c]'h_step_45000)
        :: (aux_sym_3085.drop (j + 1)).map (fun D => D.comap aux_sym_5060) = aux_sym_3085.map (fun D => D.comap aux_sym_5060) := by
    rw [← h_step_29053]
    have h := congrArg (fun L : List V.scheme.IdealSheafData => L.map (fun D => D.comap aux_sym_5060))
      (eq_of_list_lem_33 aux_sym_3085 j h_step_25918)
    simpa only [List.map_append, List.map_cons] using h
  have h_step_45760 : LT.take c ++ (LT[c]'h_step_45000) :: LT.drop (c + 1) = LT :=
    eq_of_list_lem_33 LT c h_step_45000
  have h_step_39336 : (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079
        ((aux_sym_3085.take j).map (fun D => D.comap aux_sym_5060) ++ (LT[c]'h_step_45000)
          :: (aux_sym_3085.drop (j + 1)).map (fun D => D.comap aux_sym_5060)) = V.aux_sym_1880 Y h_step_6418 aux_sym_5060 :=
    (congrArg (AuxNs6492.aux_sym_5079 (V.aux_sym_1880 Y h_step_6418 aux_sym_5060))
      (h_step_19935.trans h_step_2517.symm)).trans (AuxNs6492.aux_eq_lem_16099 _)
  have h_step_52039 : (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079
        (LT.take c ++ (LT[c]'h_step_45000) :: LT.drop (c + 1))
      = (V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079 LT :=
    congrArg (AuxNs6492.aux_sym_5079 (V.aux_sym_1880 Y h_step_6418 aux_sym_5060)) h_step_45760
  have h_step_19957 := hspec.of_scheme_lem_199 V h_step_2033 hP hO h_step_46571 h_step_43549 Y h_step_6418 aux_sym_5060 h_step_31961 h_step_45544 h_step_42658 h_step_16311 h_step_5674 h_step_35777
  have h_step_35694 : AuxNs3978 aux_sym_5060
      (A j ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079
        ((aux_sym_3085.take j).map (fun D => D.comap aux_sym_5060) ++ (LT[c]'h_step_45000)
          :: (aux_sym_3085.drop (j + 1)).map (fun D => D.comap aux_sym_5060)))).toAuxStruct71
      (A j V).toAuxStruct71 :=
    of_scheme_lem_332 aux_sym_5060 (A j V).toAuxStruct71
      (eq_of_heq ((A j).aux_lem_21527 h_step_39336.symm)) h_step_19957
  have hV1 : ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079
      ((aux_sym_3085.take j).map (fun D => D.comap aux_sym_5060) ++ (LT[c]'h_step_45000)
        :: (aux_sym_3085.drop (j + 1)).map (fun D => D.comap aux_sym_5060))).AuxNs91 := by
    rw [h_step_39336]
    exact h_step_45544
  have hV2 : ((V.aux_sym_1880 Y h_step_6418 aux_sym_5060).aux_sym_5079
      (LT.take c ++ (LT[c]'h_step_45000) :: LT.drop (c + 1))).AuxNs91 := by
    rw [h_step_52039]
    exact h_step_27765
  have h_step_42907 : ((aux_sym_3085.take j).map (fun D => D.comap aux_sym_5060)).length = j := by
    simp only [List.length_map, List.length_take]
    omega
  have h_step_45295 : (LT.take c).length = c := by
    simp only [List.length_take]
    omega
  have hres := of_scheme_sheaf_lem_163 P A j c hshift (V.aux_sym_1880 Y h_step_6418 aux_sym_5060) h_step_42658 h_step_16311 h_step_37378 h_step_5674
    ((aux_sym_3085.take j).map (fun D => D.comap aux_sym_5060)) ((aux_sym_3085.drop (j + 1)).map (fun D => D.comap aux_sym_5060))
    (LT.take c) (LT.drop (c + 1)) (LT[c]'h_step_45000) hpre h_step_26989 h_step_42907 h_step_45295 hV1 hV2 aux_sym_5060
    (A j V).toAuxStruct71 h_step_35694
  exact of_scheme_lem_332 aux_sym_5060 (A j V).toAuxStruct71
    (eq_of_heq ((A c).aux_lem_21527 h_step_52039)) hres

variable (P : ℕ → Prop) (A : ℕ → AuxNs588.{u}) (aux_sym_9652 : AuxNs588.{u}) (j : ℕ)
  (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
  (s' : AuxNs3839 (AuxNs3921.schemeComapDef S q).aux_sym_535 (AuxNs3921.schemeComapDef S q).ideal
      (AuxNs3921.schemeComapDef S q).mult (AuxNs3921.schemeComapDef S q).boundary)
  (AuxStruct54 : AuxNs4672 q s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
  (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
  (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (AuxNs3921.schemeComapDef S q).aux_sym_535))

theorem of_comap_lem_15
    (h_step_14244 : AuxNs2545.{u})
    (hspec : AuxNs6162 P j (A j) aux_sym_9652)
    (hshift : AuxNs3821 P A)
    (hV : S.AuxNs91) (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_27837 : ∀ x : ↥(AuxNs3921.schemeComapDef S q).scheme,
      aux_sym_9990 (AuxNs3921.schemeComapDef S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_step_21010 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_step_36880 : P (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).dim)
    (hVU : (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).AuxNs91)
    (h_step_33677 : P (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0).dim)
    (hVU' : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0).AuxNs91) :
    AuxNs3978 AuxStruct54.auxDef_109
      (A (AuxNs3921.schemeComapDef_6 S q j)
        (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0)).toAuxStruct71
      (A j (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0)).toAuxStruct71 := by
  classical
  have h_step_43436 : AlgebraicGeometry.Flat q := inferInstance
  have h_step_32784 : AlgebraicGeometry.Smooth AuxStruct54.auxDef_109 := AuxStruct54.aux_lem_770
  have aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535) := by
    have h_step_6610 := hVU.smooth
    rwa [AuxNs1396.eq_of_sheaf_list_lem_3] at h_step_6610
  have h_step_55703 := AuxNs3921.sheaf_list_lem_7 S q s s' AuxStruct54 h_step_14244 hV hV' h_step_37070 h_step_18158 aux_sym_4595 [] 0 0
  have h_step_30176 := AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S hV hm hO s h_step_37070 [] 0 hVU
  have h_step_36136 := AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S hV hm hO s h_step_37070 [] 0 hVU
  have h_step_54883 := AuxNs1396.of_sheaf_list_lem_13 h_step_14244 (AuxNs3921.schemeComapDef S q) hV' hm h_step_27837 s'
    h_step_18158 [] 0 hVU'
  have h_step_55139 := AuxNs1396.of_sheaf_list_lem_41 h_step_14244 (AuxNs3921.schemeComapDef S q) hV' hm h_step_27837 s'
    h_step_18158 [] 0 hVU'
  have h_step_35108 : (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).boundary = s.boundary s.length := by
    simp
  have h_step_316 : j < (s.boundary s.length).length :=
    lt_of_lt_of_le hj (AuxNs3921.aux_le_lem_1699 S s)
  have h_step_45000 : AuxNs3921.schemeComapDef_6 S q j < (s'.boundary s'.length).length :=
    lt_of_lt_of_le (AuxNs3921.lt_of_scheme_comap_lem S q j hj h_step_21010)
      (AuxNs3921.aux_le_lem_1699 (AuxNs3921.schemeComapDef S q) s')
  have h_step_29053 : ((s.boundary s.length)[j]'h_step_316).comap AuxStruct54.auxDef_109
      = (s'.boundary s'.length)[AuxNs3921.schemeComapDef_6 S q j]'h_step_45000 :=
    AuxNs3921.comap_lem_53 S q s s' AuxStruct54 h_step_14244 hV hV' j hj h_step_21010
  have h_step_27684 : AuxNs6492.AuxNs1775
      ((s.boundary s.length).map (fun D => D.comap AuxStruct54.auxDef_109)) (s'.boundary s'.length) :=
    ((AuxNs3921.comap_eq_lem_6 S q s s' AuxStruct54 h_step_14244 hV hV').2).symm
  have hpre : AuxNs6492.AuxNs1775
      (((s.boundary s.length).take j).map (fun D => D.comap AuxStruct54.auxDef_109))
      ((s'.boundary s'.length).take (AuxNs3921.schemeComapDef_6 S q j)) :=
    AuxNs3921.comap_le_lem_15 S q s s' AuxStruct54 h_step_14244 hV hV' j (le_of_lt hj)
  have h_step_13963 : AuxNs6492.AuxNs1775
      (((s.boundary s.length).take (j + 1)).map (fun D => D.comap AuxStruct54.auxDef_109))
      ((s'.boundary s'.length).take (AuxNs3921.schemeComapDef_6 S q j + 1)) := by
    have hh := AuxNs3921.comap_le_lem_15 S q s s' AuxStruct54 h_step_14244 hV hV' (j + 1) hj
    rwa [AuxNs3921.eq_of_scheme_comap_lem_2 S q j hj h_step_21010] at hh
  have h_step_16176 : ((s.boundary s.length).take (j + 1)).map (fun D => D.comap AuxStruct54.auxDef_109)
        ++ ((s.boundary s.length).drop (j + 1)).map (fun D => D.comap AuxStruct54.auxDef_109)
      = (s.boundary s.length).map (fun D => D.comap AuxStruct54.auxDef_109) := by
    rw [← List.map_append, List.take_append_drop]
  have h_step_38372 : (s'.boundary s'.length).take (AuxNs3921.schemeComapDef_6 S q j + 1)
        ++ (s'.boundary s'.length).drop (AuxNs3921.schemeComapDef_6 S q j + 1)
      = s'.boundary s'.length := List.take_append_drop _ _
  have happ := of_scheme_sheaf_lem_192 _ _ _ _ h_step_16176 h_step_38372 h_step_27684
  have h_step_26989 := AuxNs3921.of_sheaf_list_lem_20 happ h_step_13963
  have h_step_34079 := aux_lem_9866 h_step_55703 hVU'
  have h_step_47477 := aux_lem_31346 h_step_55703 P h_step_33677
  have h_step_1576 := aux_lem_12607 h_step_55703 h_step_54883
  have h_step_3853 := aux_lem_33172 h_step_55703 hVU'.fld_2769
  have h_step_43755 := aux_lem_12686 h_step_55703 h_step_3853 hVU'.fld_2769 h_step_55139
  have hinner := of_scheme_sheaf_lem_112 P A aux_sym_9652 j (AuxNs3921.schemeComapDef_6 S q j) hspec hshift
    (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0) hVU h_step_36880 h_step_30176 hVU.fld_2769 h_step_36136
    (s'.obj s'.length) (AuxStruct54.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).aux_sym_535)
    AuxStruct54.auxDef_109 h_step_32784 rfl (s'.boundary s'.length)
    h_step_34079 h_step_47477 h_step_1576 h_step_3853 h_step_43755
    (s.boundary s.length) h_step_35108 h_step_316 h_step_45000 h_step_29053 h_step_27684 hpre h_step_26989
  exact aux_lem_16848 (A (AuxNs3921.schemeComapDef_6 S q j))
    (A j (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0)).toAuxStruct71 h_step_55703 AuxStruct54.auxDef_109 AuxStruct54.auxDef_109
    HEq.rfl hinner

include AuxStruct54 in
theorem of_comap_lem_6
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (h_step_14244 : AuxNs2545.{u})
    (hspec : AuxNs6162 P j (A j) aux_sym_9652)
    (h_step_26869 : AuxNs6162 P (AuxNs3921.schemeComapDef_6 S q j)
      (A (AuxNs3921.schemeComapDef_6 S q j)) aux_sym_9652)
    (hshift : AuxNs3821 P A)
    (hV : S.AuxNs91) (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_27837 : ∀ x : ↥(AuxNs3921.schemeComapDef S q).scheme,
      aux_sym_9990 (AuxNs3921.schemeComapDef S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_step_21010 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_step_36880 : P (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).dim)
    (hVU : (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).AuxNs91)
    (h_step_33677 : P (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0).dim)
    (hVU' : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0).AuxNs91)
    (h_step_42469 : (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).dim ≤ T.dim)
    (h_step_27458 : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0).dim ≤ T.dim) :
    AuxNs3978 q
      (AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) (AuxNs3921.schemeComapDef S q) s'
        [] 0 (AuxNs3921.schemeComapDef_6 S q j)).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) S s [] 0
        j).auxDef_2183.toAuxStruct71 := by
  classical
  have h_step_13812 : j < ((([] : List (s.obj s.length).IdealSheafData))
      ++ List.drop 0 (s.boundary s.length)).length := by
    simpa using lt_of_lt_of_le hj (AuxNs3921.aux_le_lem_1699 S s)
  have h_step_10941 : AuxNs3921.schemeComapDef_6 S q j <
      ((([] : List (s'.obj s'.length).IdealSheafData))
        ++ List.drop 0 (s'.boundary s'.length)).length := by
    simpa using lt_of_lt_of_le (AuxNs3921.lt_of_scheme_comap_lem S q j hj h_step_21010)
      (AuxNs3921.aux_le_lem_1699 (AuxNs3921.schemeComapDef S q) s')
  obtain ⟨aux_sym_1068, h_step_12015, -⟩ := AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A aux_sym_9652 j hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s [] 0 h_step_37070 h_step_42469 h_step_36880 hVU h_step_13812 (by simp)
  obtain ⟨h_step_19234, h_step_23724, -⟩ := AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A aux_sym_9652
    (AuxNs3921.schemeComapDef_6 S q j) h_step_26869 (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl)
    (AuxNs3921.schemeComapDef S q) hV' hm h_step_27837 s' [] 0 h_step_18158 h_step_27458 h_step_33677 hVU' h_step_10941 (by simp)
  rw [h_step_12015, h_step_23724]
  refine of_scheme_sheaf_lem_292 q s _ s' _ hinv AuxStruct54 ?_
  exact AuxNs4672.toAuxStruct29
    (AuxNs3978.nonempty_of_scheme_lem_2
      (of_comap_lem_15 (P := P) (A := A) (aux_sym_9652 := aux_sym_9652) (j := j) (S := S) (q := q)
        (s := s) (s' := s') (AuxStruct54 := AuxStruct54) (h_step_37070 := h_step_37070) (h_step_18158 := h_step_18158) (h_step_14244 := h_step_14244)
        (hspec := hspec) (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO)
        (h_step_27837 := h_step_27837) (hj := hj) (h_step_21010 := h_step_21010) (h_step_36880 := h_step_36880) (hVU := hVU) (h_step_33677 := h_step_33677)
        (hVU' := hVU'))).some

include AuxStruct54 in
def comapDef_4
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (h_step_14244 : AuxNs2545.{u})
    (hspec : AuxNs6162 P j (A j) aux_sym_9652)
    (h_step_26869 : AuxNs6162 P (AuxNs3921.schemeComapDef_6 S q j)
      (A (AuxNs3921.schemeComapDef_6 S q j)) aux_sym_9652)
    (hshift : AuxNs3821 P A)
    (hV : S.AuxNs91) (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_27837 : ∀ x : ↥(AuxNs3921.schemeComapDef S q).scheme,
      aux_sym_9990 (AuxNs3921.schemeComapDef S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_step_21010 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_step_36880 : P (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).dim)
    (hVU : (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).AuxNs91)
    (h_step_33677 : P (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0).dim)
    (hVU' : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0).AuxNs91)
    (h_step_42469 : (AuxNs3509.sheafListDef_2 S s h_step_37070 [] 0).dim ≤ T.dim)
    (h_step_27458 : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q) s' h_step_18158 [] 0).dim ≤ T.dim) :
    AuxNs4672 q
      (AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) (AuxNs3921.schemeComapDef S q) s'
        [] 0 (AuxNs3921.schemeComapDef_6 S q j)).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) S s [] 0 j).auxDef_2183.toAuxStruct71 :=
  (AuxNs3978.nonempty_of_scheme_lem_2
    (of_comap_lem_6 (P := P) (A := A) (aux_sym_9652 := aux_sym_9652) (j := j) (S := S) (q := q)
      (s := s) (s' := s') (AuxStruct54 := AuxStruct54) (h_step_37070 := h_step_37070) (h_step_18158 := h_step_18158)
      (hinv := hinv) (T := T) (h_step_14244 := h_step_14244) (hspec := hspec) (h_step_26869 := h_step_26869)
      (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_step_27837 := h_step_27837)
      (hj := hj) (h_step_21010 := h_step_21010) (h_step_36880 := h_step_36880) (hVU := hVU) (h_step_33677 := h_step_33677) (hVU' := hVU')
      (h_step_42469 := h_step_42469) (h_step_27458 := h_step_27458))).some

end AuxNs703

end AuxNs6572

end
