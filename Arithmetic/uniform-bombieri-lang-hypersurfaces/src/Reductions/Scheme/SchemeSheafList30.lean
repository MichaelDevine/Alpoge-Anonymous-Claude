import Mathlib
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList40
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafListEq2
import Reductions.Scheme.SchemeSheafList55
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList52
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq15
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeSheafListEq6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafListEq4
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3921

section Lists

variable {Y : Scheme.{u}}

theorem of_sheaf_list_lem_57 (L : List Y.IdealSheafData) : AuxNs6492.AuxNs1775 L L :=
  AuxNs6492.AuxNs1775.aux_sym_169 L

theorem of_sheaf_list_lem_52 {L L' : List Y.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 L L') : AuxNs6492.AuxNs1775 L' L :=
  h.symm

theorem of_sheaf_list_lem_43 (L : List Y.IdealSheafData) :
    AuxNs6492.AuxNs1775 (AuxNs6492.schemeSheafListDef_7 L) L := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17]
  induction L with
  | nil => simp [AuxNs6492.schemeSheafListDef_7]
  | cons D L h_step_33937 =>
    by_cases h : D = ⊤
    · simp [AuxNs6492.schemeSheafListDef_7, h]
    · simp [AuxNs6492.schemeSheafListDef_7, h]

theorem of_sheaf_list_lem_59 {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h₁ : AuxNs6492.AuxNs1775 L₁ L₁')
    (h₂ : AuxNs6492.AuxNs1775 L₂ L₂') :
    AuxNs6492.AuxNs1775 (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.aux_lem_317 h₂

theorem of_sheaf_list_lem_40 {D : Y.IdealSheafData} {L L' : List Y.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 L L') :
    AuxNs6492.AuxNs1775 (D :: L) (D :: L') :=
  of_sheaf_list_lem_59 (of_sheaf_list_lem_57 [D]) h

theorem of_sheaf_list_lem_20 {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 (L₁ ++ L₂) (L₁' ++ L₂'))
    (h₁ : AuxNs6492.AuxNs1775 L₁ L₁') :
    AuxNs6492.AuxNs1775 L₂ L₂' := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17] at h h₁ ⊢
  rw [AuxNs6492.eq_of_scheme_sheaf_lem_313, AuxNs6492.eq_of_scheme_sheaf_lem_313, h₁] at h
  exact List.append_cancel_left h

theorem sheaf_list_lem_9 :
    AuxNs6492.AuxNs1775 [(⊤ : Y.IdealSheafData)] ([] : List Y.IdealSheafData) := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17]
  simp [AuxNs6492.schemeSheafListDef_7]

private theorem sheaf_eq_of_scheme_lem_12 {Z : Scheme.{u}} :
    AuxNs6492.schemeSheafListDef_7 [(⊤ : Z.IdealSheafData)] = [] := by
  simp [AuxNs6492.schemeSheafListDef_7]

theorem of_sheaf_list_lem_10 {L L' : List Y.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 L L') :
    AuxNs6492.AuxNs1775 (L ++ [(⊤ : Y.IdealSheafData)]) L' := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17] at h ⊢
  rw [AuxNs6492.eq_of_scheme_sheaf_lem_313, h, sheaf_eq_of_scheme_lem_12, List.append_nil]

end Lists

@[reducible] noncomputable def schemeComapDef (S : AuxNs6492.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) : AuxNs6492.{u} :=
  @AuxNs6492.mk S.base S.instField X' (q ≫ S.aux_sym_535) (S.ideal.comap q) S.mult
    (AuxNs6492.schemeSheafListDef_7 (S.boundary.map fun D => D.comap q))

section Splitting

theorem sheaf_list_lem_6 (R : AuxNs6492.{u})
    (t : AuxNs3839 R.aux_sym_535 R.ideal R.mult R.boundary) :
    t.boundary t.length =
      R.boundary.map (t.aux_sym_166 t.length) ++
        t.aux_sym_5934 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [← AuxNs3839.aux_eq_lem_5159 t t.length le_rfl, ← AuxStruct155.eq_of_scheme_sheaf_lem_176,
    List.append_nil]

theorem aux_le_lem_1699 (R : AuxNs6492.{u})
    (t : AuxNs3839 R.aux_sym_535 R.ideal R.mult R.boundary) :
    R.boundary.length ≤ (t.boundary t.length).length := by
  have h : t.aux_sym_5934 R.boundary t.length = t.boundary t.length :=
    AuxNs3839.aux_eq_lem_5159 t t.length le_rfl
  have h3 : (t.boundary t.length).length = R.boundary.length + t.length := by
    rw [← h]
    exact AuxStruct155.eq_of_scheme_sheaf_lem_80 _ _ _
  omega

theorem aux_lem_8551 (R : AuxNs6492.{u})
    (t : AuxNs3839 R.aux_sym_535 R.ideal R.mult R.boundary)
    (i : ℕ) (hi : i < R.boundary.length) :
    (t.boundary t.length)[i]'(lt_of_lt_of_le hi (aux_le_lem_1699 R t)) =
      t.aux_sym_166 t.length (R.boundary[i]'hi) := by
  have aux_sym_5060 : i < (R.boundary.map (t.aux_sym_166 t.length)).length := by
    simpa using hi
  have h := sheaf_list_lem_6 R t
  rw [List.getElem_of_eq h, List.getElem_append_left aux_sym_5060, List.getElem_map]

theorem sheaf_list_lem_2 (R : AuxNs6492.{u})
    (t : AuxNs3839 R.aux_sym_535 R.ideal R.mult R.boundary) :
    (t.boundary t.length).drop R.boundary.length =
      t.aux_sym_5934 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [sheaf_list_lem_6 R t]
  exact List.drop_left' (by simp)

theorem aux_lem_10821 (R : AuxNs6492.{u})
    (t : AuxNs3839 R.aux_sym_535 R.ideal R.mult R.boundary) :
    (t.boundary t.length).take R.boundary.length =
      R.boundary.map (t.aux_sym_166 t.length) := by
  rw [sheaf_list_lem_6 R t]
  simp

end Splitting

section Count

noncomputable def schemeComapDef_6 (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (n : ℕ) : ℕ :=
  (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take n).map fun D => D.comap q)).length

@[simp] theorem eq_zero_of_scheme_lem_16 (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    schemeComapDef_6 S q 0 = 0 := by
  simp [schemeComapDef_6, AuxNs6492.schemeSheafListDef_7]

theorem eq_of_scheme_comap_lem_3 (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_55447 : (S.boundary[i]'hi).comap q = ⊤) :
    schemeComapDef_6 S q (i + 1) = schemeComapDef_6 S q i := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have h_step_54454 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold schemeComapDef_6
  rw [h_step_54454]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [AuxNs6492.eq_of_scheme_sheaf_lem_313, h_step_55447, sheaf_eq_of_scheme_lem_12, List.append_nil]

private theorem eq_of_scheme_sheaf_lem_388 {Z : Scheme.{u}} (D : Z.IdealSheafData)
    (h : D ≠ ⊤) : AuxNs6492.schemeSheafListDef_7 [D] = [D] := by
  simp [AuxNs6492.schemeSheafListDef_7, h]

theorem eq_of_scheme_comap_lem_2 (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_21010 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    schemeComapDef_6 S q (i + 1) = schemeComapDef_6 S q i + 1 := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have h_step_54454 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold schemeComapDef_6
  rw [h_step_54454]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [AuxNs6492.eq_of_scheme_sheaf_lem_313, eq_of_scheme_sheaf_lem_388 _ h_step_21010,
    List.length_append]
  simp

theorem eq_of_scheme_lem_384 (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    schemeComapDef_6 S q S.boundary.length = (schemeComapDef S q).boundary.length := by
  have h : S.boundary.take S.boundary.length = S.boundary := by simp
  show (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take S.boundary.length).map
      fun D => D.comap q)).length = (schemeComapDef S q).boundary.length
  rw [h]

theorem lt_of_scheme_comap_lem (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_21010 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    schemeComapDef_6 S q i < (schemeComapDef S q).boundary.length := by
  have hsucc := eq_of_scheme_comap_lem_2 S q i hi h_step_21010
  have aux_sym_5060 : (S.boundary.map fun D => D.comap q) =
      ((S.boundary.take (i + 1)).map fun D => D.comap q) ++
        ((S.boundary.drop (i + 1)).map fun D => D.comap q) := by
    rw [← List.map_append, List.take_append_drop]
  have hlen : (schemeComapDef S q).boundary.length =
      (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take (i + 1)).map fun D => D.comap q)).length +
        (AuxNs6492.schemeSheafListDef_7
          ((S.boundary.drop (i + 1)).map fun D => D.comap q)).length := by
    show (AuxNs6492.schemeSheafListDef_7 (S.boundary.map fun D => D.comap q)).length = _
    rw [aux_sym_5060, AuxNs6492.eq_of_scheme_sheaf_lem_313, List.length_append]
  have h_step_45035 : schemeComapDef_6 S q (i + 1) =
      (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take (i + 1)).map fun D => D.comap q)).length := rfl
  omega

private theorem SchemeSheafNs22.{v} {α : Type v} (l l' : List α) (n n' : ℕ)
    (hl : l = l') (hn : n = n') (h : n < l.length) (h' : n' < l'.length) :
    l[n]'h = l'[n']'h' := by
  subst hl
  subst hn
  rfl

private theorem SchemeSheafNs6.{v} {α : Type v} :
    ∀ (A : List α) (x : α) (B : List α) (h : A.length < (A ++ x :: B).length),
      (A ++ x :: B)[A.length]'h = x := by
  intro A
  induction A with
  | nil => intro x B h; rfl
  | cons a t ih =>
      intro x B h
      have hb : t.length < (t ++ x :: B).length := by
        rw [List.length_append, List.length_cons]
        omega
      exact ih x B hb

private theorem eq_of_scheme_sheaf_lem_280 {Z : Scheme.{u}} (D : Z.IdealSheafData) (hD : D ≠ ⊤)
    (L : List Z.IdealSheafData) :
    AuxNs6492.schemeSheafListDef_7 (D :: L) = D :: AuxNs6492.schemeSheafListDef_7 L := by
  have h : AuxNs6492.schemeSheafListDef_7 ([D] ++ L)
      = AuxNs6492.schemeSheafListDef_7 [D] ++ AuxNs6492.schemeSheafListDef_7 L := by
    rw [AuxNs6492.eq_of_scheme_sheaf_lem_313]
  rw [eq_of_scheme_sheaf_lem_388 D hD] at h
  simpa using h

theorem comap_of_scheme_lem_5 (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_21010 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    (schemeComapDef S q).boundary[schemeComapDef_6 S q i]'(lt_of_scheme_comap_lem S q i hi h_step_21010) =
      (S.boundary[i]'hi).comap q := by
  have h_step_31071 : S.boundary.drop i = (S.boundary[i]'hi) :: S.boundary.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsplit : S.boundary
      = S.boundary.take i ++ ((S.boundary[i]'hi) :: S.boundary.drop (i + 1)) := by
    rw [← h_step_31071, List.take_append_drop]
  have h_step_51265 : S.boundary.map (fun D => D.comap q)
      = (S.boundary.take i).map (fun D => D.comap q)
        ++ ((S.boundary[i]'hi).comap q :: (S.boundary.drop (i + 1)).map (fun D => D.comap q)) := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons]
  have h_step_39334 : AuxNs6492.schemeSheafListDef_7 (S.boundary.map (fun D => D.comap q))
      = AuxNs6492.schemeSheafListDef_7 ((S.boundary.take i).map (fun D => D.comap q))
        ++ ((S.boundary[i]'hi).comap q ::
            AuxNs6492.schemeSheafListDef_7 ((S.boundary.drop (i + 1)).map (fun D => D.comap q))) := by
    rw [h_step_51265, AuxNs6492.eq_of_scheme_sheaf_lem_313, eq_of_scheme_sheaf_lem_280 _ h_step_21010]
  have hlt : (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take i).map (fun D => D.comap q))).length
      < (AuxNs6492.schemeSheafListDef_7 (S.boundary.map (fun D => D.comap q))).length := by
    rw [h_step_39334, List.length_append, List.length_cons]
    omega
  have hbound :
      (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take i).map (fun D => D.comap q))).length
      < (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take i).map (fun D => D.comap q))
          ++ ((S.boundary[i]'hi).comap q ::
            AuxNs6492.schemeSheafListDef_7
              ((S.boundary.drop (i + 1)).map (fun D => D.comap q)))).length := by
    rw [List.length_append, List.length_cons]
    omega
  have aux_sym_8993 : (schemeComapDef S q).boundary
      = AuxNs6492.schemeSheafListDef_7 (S.boundary.map (fun D => D.comap q)) := rfl
  have aux_sym_9897 : schemeComapDef_6 S q i
      = (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take i).map (fun D => D.comap q))).length := rfl
  have main :
      (AuxNs6492.schemeSheafListDef_7 (S.boundary.map (fun D => D.comap q)))[
        (AuxNs6492.schemeSheafListDef_7 ((S.boundary.take i).map (fun D => D.comap q))).length]'hlt
        = (S.boundary[i]'hi).comap q :=
    (SchemeSheafNs22 _ _ _ _ h_step_39334 rfl hlt hbound).trans
      (SchemeSheafNs6 _ _ _ hbound)
  exact (SchemeSheafNs22 _ _ _ _ aux_sym_8993 aux_sym_9897 (lt_of_scheme_comap_lem S q i hi h_step_21010) hlt).trans main

end Count

section Comparison

variable (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
  (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
  (s' : AuxNs3839 (schemeComapDef S q).aux_sym_535 (schemeComapDef S q).ideal
      (schemeComapDef S q).mult (schemeComapDef S q).boundary)
  (D : AuxNs4672 q s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)

theorem aux_eq_lem_1163 :
    D.auxDef_109 ≫ s.proj s.length = s'.proj s'.length ≫ q := by
  have h := D.aux_lem_13384.w
  have e1 : s.auxDef_2183.toAuxStruct71.aux_sym_535 s.auxDef_2183.toAuxStruct71.length
      = s.proj s.length := eq_of_scheme_sheaf_lem_339 s _
  have e2 : s'.auxDef_2183.toAuxStruct71.aux_sym_535 s'.auxDef_2183.toAuxStruct71.length
      = s'.proj s'.length := eq_of_scheme_sheaf_lem_339 s' _
  rw [e1, e2] at h
  exact h

theorem aux_lem_11981 :
    D.auxDef_109 ≫ (s.proj s.length ≫ S.aux_sym_535) =
      s'.proj s'.length ≫ (q ≫ S.aux_sym_535) := by
  have h := aux_eq_lem_1163 S q s s' D
  have h2 : (D.auxDef_109 ≫ s.proj s.length) ≫ S.aux_sym_535
      = (s'.proj s'.length ≫ q) ≫ S.aux_sym_535 :=
    congrArg (fun f => CategoryStruct.comp f S.aux_sym_535) h
  exact (Category.assoc D.auxDef_109 (s.proj s.length) S.aux_sym_535).symm.trans
    (h2.trans (Category.assoc (s'.proj s'.length) q S.aux_sym_535))

theorem comap_eq_lem_6 [AlgebraicGeometry.Smooth q] (h_step_20403 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (schemeComapDef S q).AuxNs91) :
    s'.ideal s'.length = (s.ideal s.length).comap D.auxDef_109 ∧
      AuxNs6492.AuxNs1775 (s'.boundary s'.length)
        ((s.boundary s.length).map fun A => A.comap D.auxDef_109) := by
  have h_step_43436 : AlgebraicGeometry.Flat q := inferInstance
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact AuxNs4161.aux_lem_2317 aux_lem_22218 hV s.auxDef_2183 i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact AuxNs4161.aux_lem_2317 aux_lem_22218 hV' s'.auxDef_2183 j hj
  exact AuxNs4672.comap_eq_of_scheme_sheaf_lem_119 s s' D rfl
    (of_sheaf_list_lem_43 (S.boundary.map fun A => A.comap q)) hN hN'

private theorem comap_eq_of_scheme_sheaf_lem_146 {A B C : Scheme.{u}} (e : A ⟶ B) (f : A ⟶ C)
    (g : B ⟶ C) (h : e ≫ g = f) (M : C.IdealSheafData) :
    M.comap f = (M.comap g).comap e := by
  subst h
  simp [Scheme.IdealSheafData.comap_comp]

theorem comap_eq_of_sheaf_lem_5 [AlgebraicGeometry.Flat q] (h_step_20403 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (schemeComapDef S q).AuxNs91) (M : S.scheme.IdealSheafData) :
    (s.aux_sym_166 s.length M).comap D.auxDef_109 = s'.aux_sym_166 s'.length (M.comap q) := by
  have h_step_55889 : s.auxDef_2183.toAuxStruct71.aux_sym_535 0 = s.isoZero.hom := by
    rw [eq_of_scheme_sheaf_lem_339 s 0, AuxNs3839.eq_of_scheme_sheaf_lem_25,
      AuxStruct155.aux_eq_lem_45]
  have h_step_11494 : s'.auxDef_2183.toAuxStruct71.aux_sym_535 0 = s'.isoZero.hom := by
    rw [eq_of_scheme_sheaf_lem_339 s' 0, AuxNs3839.eq_of_scheme_sheaf_lem_25,
      AuxStruct155.aux_eq_lem_45]
  have hsq := AuxNs4672.aux_eq_lem_9228 D 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rw [h_step_55889, h_step_11494] at hsq
  have hs : s.aux_sym_166 0 M = M.comap s.isoZero.hom := AuxStruct155.comap_eq_of_scheme_sheaf_lem_41 _ M
  have hs' : s'.aux_sym_166 0 (M.comap q) = (M.comap q).comap s'.isoZero.hom :=
    AuxStruct155.comap_eq_of_scheme_sheaf_lem_41 _ (M.comap q)
  have h1 : (M.comap q).comap s'.isoZero.hom = M.comap (s'.isoZero.hom ≫ q) :=
    (comap_eq_of_scheme_sheaf_lem_146 s'.isoZero.hom (s'.isoZero.hom ≫ q) q rfl M).symm
  have h2 : M.comap (s'.isoZero.hom ≫ q)
      = (M.comap s.isoZero.hom).comap (D.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    comap_eq_of_scheme_sheaf_lem_146 (D.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      (s'.isoZero.hom ≫ q) s.isoZero.hom hsq M
  have h3 : (M.comap s.isoZero.hom).comap (D.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      = (s.aux_sym_166 0 M).comap (D.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    congrArg (fun I : (s.obj 0).IdealSheafData =>
      I.comap (D.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _))) hs.symm
  have aux_sym_6647 : s'.aux_sym_166 0 (M.comap q)
      = (s.aux_sym_166 0 M).comap (D.auxDef_10312 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    hs'.trans (h1.trans (h2.trans h3))
  refine (AuxNs4672.comap_eq_of_sheaf_lem_15 D (fun i => s.aux_sym_166 i M)
    (fun j => s'.aux_sym_166 j (M.comap q)) ?_ ?_ aux_sym_6647 ?_ ?_).symm
  · intro i hi
    exact AuxNs4161.aux_lem_2317 aux_lem_22218 hV s.auxDef_2183 i hi
  · intro j hj
    exact AuxNs4161.aux_lem_2317 aux_lem_22218 hV' s'.auxDef_2183 j hj
  · intro i _
    exact AuxStruct155.eq_of_scheme_sheaf_lem_182 _ i M
  · intro j _
    exact AuxStruct155.eq_of_scheme_sheaf_lem_182 _ j (M.comap q)

theorem comap_lem_49 [AlgebraicGeometry.Flat q] (h_step_14244 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (schemeComapDef S q).AuxNs91)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_55447 : (S.boundary[i]'hi).comap q = ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (aux_le_lem_1699 S s))).comap D.auxDef_109 =
      ⊤ := by
  have h1 : (s.boundary s.length)[i]'(lt_of_lt_of_le hi (aux_le_lem_1699 S s))
      = s.aux_sym_166 s.length (S.boundary[i]'hi) := aux_lem_8551 S s i hi
  have h2 := comap_eq_of_sheaf_lem_5 S q s s' D h_step_14244 hV hV' (S.boundary[i]'hi)
  rw [h1, h2, h_step_55447, AuxStruct155.eq_of_scheme_lem_92]
  rfl

theorem comap_lem_53 [AlgebraicGeometry.Flat q] (h_step_14244 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (schemeComapDef S q).AuxNs91)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_21010 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (aux_le_lem_1699 S s))).comap D.auxDef_109 =
      (s'.boundary s'.length)[schemeComapDef_6 S q i]'(lt_of_lt_of_le
        (lt_of_scheme_comap_lem S q i hi h_step_21010) (aux_le_lem_1699 (schemeComapDef S q) s')) := by
  have h1 := aux_lem_8551 S s i hi
  have h2 := aux_lem_8551 (schemeComapDef S q) s' (schemeComapDef_6 S q i)
    (lt_of_scheme_comap_lem S q i hi h_step_21010)
  have h3 := comap_of_scheme_lem_5 S q i hi h_step_21010
  rw [h1, h2, h3]
  exact comap_eq_of_sheaf_lem_5 S q s s' D h_step_14244 hV hV' (S.boundary[i]'hi)

private theorem of_scheme_sheaf_lem_71 {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (hf : f (L[n]'hn) = ⊤) (M : List Z.IdealSheafData)
    (h : AuxNs6492.AuxNs1775 ((L.take n).map f) M) :
    AuxNs6492.AuxNs1775 ((L.take (n + 1)).map f) M := by
  rw [List.take_succ_eq_append_getElem hn, List.map_append, List.map_cons, List.map_nil, hf]
  exact of_sheaf_list_lem_10 h

private theorem of_scheme_sheaf_lem_170 {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (M : List Z.IdealSheafData) (m : ℕ) (hm : m < M.length)
    (hf : f (L[n]'hn) = M[m]'hm)
    (h : AuxNs6492.AuxNs1775 ((L.take n).map f) (M.take m)) :
    AuxNs6492.AuxNs1775 ((L.take (n + 1)).map f) (M.take (m + 1)) := by
  rw [List.take_succ_eq_append_getElem hn, List.take_succ_eq_append_getElem hm, List.map_append,
    List.map_cons, List.map_nil, hf]
  exact of_sheaf_list_lem_59 h (of_sheaf_list_lem_57 _)

theorem comap_le_lem_15 [AlgebraicGeometry.Flat q] (h_step_14244 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (schemeComapDef S q).AuxNs91) :
    ∀ n : ℕ, n ≤ S.boundary.length →
      AuxNs6492.AuxNs1775
        (((s.boundary s.length).take n).map fun A => A.comap D.auxDef_109)
        ((s'.boundary s'.length).take (schemeComapDef_6 S q n)) := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [eq_zero_of_scheme_lem_16]
      simp only [List.take_zero, List.map_nil]
      exact of_sheaf_list_lem_57 _
  | succ n ih =>
      intro hn
      have hi : n < S.boundary.length := by omega
      have ihn := ih (le_of_lt hi)
      have hnlt : n < (s.boundary s.length).length :=
        lt_of_lt_of_le hi (aux_le_lem_1699 S s)
      by_cases h_step_55447 : (S.boundary[n]'hi).comap q = ⊤
      · have aux_sym_9897 : schemeComapDef_6 S q (n + 1) = schemeComapDef_6 S q n :=
          eq_of_scheme_comap_lem_3 S q n hi h_step_55447
        have htop : ((s.boundary s.length)[n]'hnlt).comap D.auxDef_109 = ⊤ :=
          comap_lem_49 S q s s' D h_step_14244 hV hV' n hi h_step_55447
        rw [aux_sym_9897]
        exact of_scheme_sheaf_lem_71 (fun A => A.comap D.auxDef_109)
          (s.boundary s.length) n hnlt htop _ ihn
      · have aux_sym_9897 : schemeComapDef_6 S q (n + 1) = schemeComapDef_6 S q n + 1 :=
          eq_of_scheme_comap_lem_2 S q n hi h_step_55447
        have h_step_8484 : schemeComapDef_6 S q n < (s'.boundary s'.length).length :=
          lt_of_lt_of_le (lt_of_scheme_comap_lem S q n hi h_step_55447)
            (aux_le_lem_1699 (schemeComapDef S q) s')
        have hgp : ((s.boundary s.length)[n]'hnlt).comap D.auxDef_109
            = (s'.boundary s'.length)[schemeComapDef_6 S q n]'h_step_8484 :=
          comap_lem_53 S q s s' D h_step_14244 hV hV' n hi h_step_55447
        rw [aux_sym_9897]
        exact of_scheme_sheaf_lem_170 (fun A => A.comap D.auxDef_109)
          (s.boundary s.length) n hnlt (s'.boundary s'.length) (schemeComapDef_6 S q n) h_step_8484 hgp ihn

private theorem of_scheme_sheaf_lem_92 {Z : Scheme.{u}}
    {L L' M M' : List Z.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 L M) (hL : L' = L) (hM : M' = M) :
    AuxNs6492.AuxNs1775 L' M' := by
  subst hL
  subst hM
  exact h

theorem comap_lem_6 [AlgebraicGeometry.Flat q] (h_step_14244 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (schemeComapDef S q).AuxNs91) :
    AuxNs6492.AuxNs1775
      ((s'.boundary s'.length).drop (schemeComapDef S q).boundary.length)
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.auxDef_109) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact AuxNs4161.aux_lem_2317 aux_lem_22218 hV s.auxDef_2183 i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact AuxNs4161.aux_lem_2317 aux_lem_22218 hV' s'.auxDef_2183 j hj
  have h_step_27684 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun A => A.comap D.auxDef_109) :=
    (AuxNs4672.comap_eq_of_scheme_sheaf_lem_119 s s' D rfl
      (of_sheaf_list_lem_43 (S.boundary.map fun A => A.comap q)) hN hN').2
  have h_step_54454 := comap_le_lem_15 S q s s' D h_step_14244 hV hV' S.boundary.length le_rfl
  rw [eq_of_scheme_lem_384] at h_step_54454
  have h_step_19651 : (s'.boundary s'.length).take (schemeComapDef S q).boundary.length ++
      (s'.boundary s'.length).drop (schemeComapDef S q).boundary.length = s'.boundary s'.length :=
    List.take_append_drop _ _
  have hsplit : (((s.boundary s.length).take S.boundary.length).map fun A => A.comap D.auxDef_109) ++
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.auxDef_109) =
      (s.boundary s.length).map fun A => A.comap D.auxDef_109 := by
    rw [← List.map_append, List.take_append_drop]
  refine of_sheaf_list_lem_20 ?_ h_step_54454.symm
  exact of_scheme_sheaf_lem_92 h_step_27684 h_step_19651 hsplit

private theorem comap_eq_of_scheme_sheaf_lem_10 (k : Type u) [Field k] [IsNoetherianRing k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (aux_sym_2720 : AlgebraicGeometry.Smooth p) (hfp : AlgebraicGeometry.LocallyOfFiniteType p)
    (h_step_45126 : AlgebraicGeometry.Smooth h)
    (hfc : AlgebraicGeometry.LocallyOfFiniteType (h ≫ p))
    (I : X.IdealSheafData) (m : ℕ) :
    AuxNs6572.schemeSheafDef_39 k (h ≫ p) (I.comap h) m = (AuxNs6572.schemeSheafDef_39 k p I m).comap h := by
  have := aux_sym_2720
  have := hfp
  have := h_step_45126
  have := hfc
  exact AuxNs6572.comap_eq_of_scheme_sheaf_lem_191 k p h I m

private theorem eq_of_scheme_sheaf_lem_70 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p p' : X ⟶ Spec (CommRingCat.of k))
    (hf : AlgebraicGeometry.LocallyOfFiniteType p)
    (hf' : AlgebraicGeometry.LocallyOfFiniteType p')
    (hp : p = p') (I I' : X.IdealSheafData) (hI : I = I') (m : ℕ) :
    AuxNs6572.schemeSheafDef_39 k p I m = AuxNs6572.schemeSheafDef_39 k p' I' m := by
  subst hI
  subst hp
  rfl

theorem comap_eq_lem_11 [AlgebraicGeometry.Smooth q] (h_step_14244 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (schemeComapDef S q).AuxNs91)
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (schemeComapDef S q).aux_sym_535))
    (aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535)) :
    (AuxNs1396.sheafDef_21 S s h_step_37070).comap D.auxDef_109 = AuxNs1396.sheafDef_21 (schemeComapDef S q) s' h_step_18158 := by
  have h_step_5889 : AlgebraicGeometry.Smooth D.auxDef_109 := AuxNs4672.aux_lem_770 D
  have hcomp : D.auxDef_109 ≫ (s.proj s.length ≫ S.aux_sym_535)
      = s'.proj s'.length ≫ (q ≫ S.aux_sym_535) := aux_lem_11981 S q s s' D
  have h_step_28636 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (q ≫ S.aux_sym_535)) := h_step_18158
  have h_step_52104 : AlgebraicGeometry.LocallyOfFiniteType
      (D.auxDef_109 ≫ (s.proj s.length ≫ S.aux_sym_535)) := by
    rw [hcomp]
    exact h_step_28636
  have aux_sym_8526 : s'.ideal s'.length = (s.ideal s.length).comap D.auxDef_109 :=
    (comap_eq_lem_6 S q s s' D h_step_14244 hV hV').1
  have e1 := AuxNs1396.aux_lem_24933 S s h_step_37070
  have e2 := AuxNs1396.aux_lem_24933 (schemeComapDef S q) s' h_step_18158
  have h1 : (AuxNs1396.sheafDef_21 S s h_step_37070).comap D.auxDef_109
      = (AuxNs6572.schemeSheafDef_39 S.base (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length)
          S.mult).comap D.auxDef_109 :=
    congrArg (fun J : (s.obj s.length).IdealSheafData => J.comap D.auxDef_109) e1
  have h2 := comap_eq_of_scheme_sheaf_lem_10 S.base (s.proj s.length ≫ S.aux_sym_535) D.auxDef_109
    aux_sym_4595 h_step_37070 h_step_5889 h_step_52104 (s.ideal s.length) S.mult
  have h3 := eq_of_scheme_sheaf_lem_70 S.base (D.auxDef_109 ≫ (s.proj s.length ≫ S.aux_sym_535))
    (s'.proj s'.length ≫ (q ≫ S.aux_sym_535)) h_step_52104 h_step_28636 hcomp
    ((s.ideal s.length).comap D.auxDef_109) (s'.ideal s'.length) aux_sym_8526.symm S.mult
  have h4 : AuxNs6572.schemeSheafDef_39 S.base (s'.proj s'.length ≫ (q ≫ S.aux_sym_535))
      (s'.ideal s'.length) S.mult = AuxNs1396.sheafDef_21 (schemeComapDef S q) s' h_step_18158 := e2.symm
  exact h1.trans (h2.symm.trans (h3.trans h4))

private theorem of_scheme_sheaf_lem_40 {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    AuxNs6492.mk k X p I m E = AuxNs6492.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

theorem sheaf_list_lem_7 [AlgebraicGeometry.Smooth q] (h_step_14244 : AuxNs2545.{u})
    (hV : S.AuxNs91) (hV' : (schemeComapDef S q).AuxNs91)
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (schemeComapDef S q).aux_sym_535))
    (aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep h_step_55530 : ℕ) :
    ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_1880 (s'.obj s'.length)
          (D.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
          D.auxDef_109).aux_sym_5079
        (@List.append (s'.obj s'.length).IdealSheafData
          (extra.map fun A => A.comap D.auxDef_109)
          ((s'.boundary s'.length).drop h_step_55530)) =
      AuxNs3509.sheafListDef_2 (schemeComapDef S q) s' h_step_18158
        (extra.map fun A => A.comap D.auxDef_109) h_step_55530 := by
  refine of_scheme_sheaf_lem_40 (k := S.base) (inst := S.instField) (X := s'.obj s'.length)
    (p := D.auxDef_109 ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
    (p' := (AuxNs3509.sheafListDef_2 (schemeComapDef S q) s' h_step_18158
      (extra.map fun A => A.comap D.auxDef_109) h_step_55530).aux_sym_535)
    (I := (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).ideal.comap D.auxDef_109)
    (I' := (AuxNs3509.sheafListDef_2 (schemeComapDef S q) s' h_step_18158
      (extra.map fun A => A.comap D.auxDef_109) h_step_55530).ideal)
    (m := (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).mult)
    (m' := (AuxNs3509.sheafListDef_2 (schemeComapDef S q) s' h_step_18158
      (extra.map fun A => A.comap D.auxDef_109) h_step_55530).mult)
    (E := @List.append (s'.obj s'.length).IdealSheafData
      (extra.map fun A => A.comap D.auxDef_109) ((s'.boundary s'.length).drop h_step_55530))
    (E' := (AuxNs3509.sheafListDef_2 (schemeComapDef S q) s' h_step_18158
      (extra.map fun A => A.comap D.auxDef_109) h_step_55530).boundary)
    (hp := ?_) (hI := ?_) (hm := ?_) (hE := ?_)
  · simp only [AuxNs1396.eq_of_sheaf_list_lem_3]
    exact aux_lem_11981 S q s s' D
  · simp only [AuxNs1396.eq_of_sheaf_list_lem_25]
    exact comap_eq_lem_11 S q s s' D h_step_14244 hV hV' h_step_37070 h_step_18158 aux_sym_4595
  · rfl
  · rfl

end Comparison

end AuxNs3921

end AuxNs6572

end
