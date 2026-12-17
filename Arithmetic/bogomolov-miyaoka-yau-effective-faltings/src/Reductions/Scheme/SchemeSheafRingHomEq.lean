import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList52
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

private theorem comap_prod_eq_of_scheme_lem_2 {X Y : Scheme.{u}} (q : X ⟶ Y) (aux_sym_899 : List Y.IdealSheafData) :
    (aux_sym_899.map (fun A => A.comap q)).prod = aux_sym_899.prod.comap q := by
  induction aux_sym_899 with
  | nil => simp
  | cons a L ih => simp [AlgebraicGeometry.Scheme.IdealSheafData.aux_sym_10190, ih]

private theorem comap_eq_of_scheme_sheaf_lem_90 {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (l : List Z.IdealSheafData) :
    (l.map (fun A => A.comap h)).map (fun A => A.comap g) = l.map (fun A => A.comap (g ≫ h)) := by
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp

private theorem of_scheme_lem_510 {X Y Z : Scheme.{u}} (b : AuxStruct71 X) {i j : ℕ}
    (h : i = j) {σ : Z ⟶ b.auxDef_136 i} {v : Z ⟶ Y} {g : Y ⟶ X}
    (hp : IsPullback σ v (b.aux_sym_535 i) g) :
    IsPullback (σ ≫ eqToHom (congrArg (fun n => b.auxDef_136 n) h)) v (b.aux_sym_535 j) g := by
  subst h
  simpa using hp

private theorem comap_eq_of_scheme_sheaf_lem_84 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (aux_sym_991 AuxStruct50 : List X.IdealSheafData) (aux_sym_9612 aux_sym_9070 : List Y.IdealSheafData) (keep : ℕ)
    (hE : aux_sym_9612 = aux_sym_991.map (fun A => A.comap g)) (hB : aux_sym_9070 = AuxStruct50.map (fun A => A.comap g)) :
    aux_sym_9612 ++ aux_sym_9070.drop keep = (aux_sym_991 ++ AuxStruct50.drop keep).map (fun A => A.comap g) := by
  subst hE
  subst hB
  rw [List.map_append, List.map_drop]

private theorem of_scheme_sheaf_lem_40 {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData} (hI : I = I') (hm : m = m') (hE : E = E') :
    AuxNs6492.mk k X q I m E = AuxNs6492.mk k X q I' m' E' := by
  subst hI
  subst hm
  subst hE
  rfl

private theorem of_scheme_lem_322 {X' X : Scheme.{u}} {g g' : X' ⟶ X} (h : g = g')
    {t : AuxStruct71 X'} {s : AuxStruct71 X} (hd : AuxNs1146 g t s) :
    AuxNs1146 g' t s := by
  subst h
  exact hd

private theorem aux_lem_6951 {T T' : AuxNs6492.{u}} (h : T = T') (aux_sym_6589 : T'.AuxNs91) :
    T.AuxNs91 := by
  subst h
  exact aux_sym_6589

private theorem aux_lem_22150 (P : ℕ → Prop) {T T' : AuxNs6492.{u}} (h : T = T')
    (hp : P T'.dim) : P T.dim := by
  subst h
  exact hp

private theorem aux_lem_23925 {T T' : AuxNs6492.{u}} (h : T = T')
    (ho : T'.auxDef_7325) : T.auxDef_7325 := by
  subst h
  exact ho

private theorem aux_lt_lem_436 {T T' : AuxNs6492.{u}} (h : T = T') {j : ℕ}
    (hj : j < T'.boundary.length) : j < T.boundary.length := by
  subst h
  exact hj

private theorem aux_lem_9997 {T T' : AuxNs6492.{u}} (h : T = T')
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535)
    (h_step_37316 : AlgebraicGeometry.LocallyOfFiniteType T'.aux_sym_535)
    (hd : T'.auxDef_9185 h_step_37316) : T.auxDef_9185 hft := by
  subst h
  exact hd

private theorem of_scheme_lem_404 (A : AuxNs588.{u})
    {T T' : AuxNs6492.{u}} (h : T = T')
    {X : Scheme.{u}} {B : AuxStruct71 X} {φ : T.scheme ⟶ X} {φ' : T'.scheme ⟶ X} (hφ : HEq φ φ')
    (hd : AuxNs1146 φ (A T).toAuxStruct71 B) :
    AuxNs1146 φ' (A T').toAuxStruct71 B := by
  subst h
  cases hφ
  exact hd

private def schemeDef_83 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : AuxStruct71 X'} {s s' : AuxStruct71 X} (ht : t = t') (hs : s = s')
    (D : AuxNs3524 g t s) : AuxNs3524 g t' s' := by
  subst ht
  subst hs
  exact D

private theorem of_scheme_sheaf_lem_218 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    {a b : AuxNs3839 p I m E} {a' b' : AuxNs3839 p' I' m' E'}
    (ha : a = b) (ha' : a' = b')
    (H : AuxNs1146 g a'.auxDef_2183.toAuxStruct71 a.auxDef_2183.toAuxStruct71) :
    AuxNs1146 g b'.auxDef_2183.toAuxStruct71 b.auxDef_2183.toAuxStruct71 := by
  subst ha
  subst ha'
  exact H

def schemeSheafRingHomDef : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    (X Y : Scheme.{u}) (aux_sym_861 : X ⟶ Spec (CommRingCat.of k)) (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth aux_sym_861] [AlgebraicGeometry.LocallyOfFiniteType aux_sym_861]
    [AlgebraicGeometry.Smooth aux_sym_9633] [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (q : Y ⟶ X),
    IsPullback q aux_sym_9633 aux_sym_861 (schemeRingHomDef_25 k L f) →
      ∀ (r : ℕ) (I : X.IdealSheafData),
        schemeSheafDef_58 L aux_sym_9633 r (I.comap q) = (schemeSheafDef_58 k aux_sym_861 r I).comap q

theorem comap_eq_of_scheme_sheaf_lem_138 (hderiv : schemeSheafRingHomDef.{u})
    (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    {X Y : Scheme.{u}} (aux_sym_861 : X ⟶ Spec (CommRingCat.of k)) (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth aux_sym_861] [AlgebraicGeometry.LocallyOfFiniteType aux_sym_861]
    [AlgebraicGeometry.Smooth aux_sym_9633] [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (q : Y ⟶ X) (hq : IsPullback q aux_sym_9633 aux_sym_861 (schemeRingHomDef_25 k L f))
    (I : X.IdealSheafData) (m : ℕ) :
    schemeSheafDef_39 L aux_sym_9633 (I.comap q) m = (schemeSheafDef_39 k aux_sym_861 I m).comap q := by
  rw [eq_of_scheme_sheaf_lem_143, eq_of_scheme_sheaf_lem_143, finset_list_le_of_scheme_lem, finset_list_le_of_scheme_lem, Scheme.IdealSheafData.comap_i_sup_eq_of_scheme_lem]
  refine iSup_congr fun c => ?_
  rw [← comap_prod_eq_of_scheme_lem_2 q, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  simp [Function.comp_apply, hderiv k L f X Y aux_sym_861 aux_sym_9633 q hq r I,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]

namespace AuxNs3839

theorem of_scheme_sheaf_lem_89 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (s : AuxNs3839 p I m E)
    (u : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (s' : AuxNs3839 p' I' m' E')
    (u' : AuxNs3839 (s'.proj s'.length ≫ p') (s'.ideal s'.length) m'
      (s'.boundary s'.length))
    (hinv : SchemeSheafListStruct6.{u})
    (D : AuxNs3524 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (D' : AuxNs3524 D.auxDef_109 u'.auxDef_2183.toAuxStruct71 u.auxDef_2183.toAuxStruct71) :
    AuxNs1146 g ((s'.auxDef_279 u' hinv).auxDef_2183.toAuxStruct71)
      ((s.auxDef_279 u hinv).auxDef_2183.toAuxStruct71) :=
  AuxNs6572.of_scheme_lem_459 (g := g) s.toAuxStruct155 u.toAuxStruct155 s'.toAuxStruct155
    u'.toAuxStruct155 D D'

end AuxNs3839

namespace AuxNs1396

variable (S : AuxNs6492.{u}) (L : Type u) [Field L] (f : S.base →+* L)
  (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
  (t : AuxNs3839 (S.aux_sym_125 L f).aux_sym_535 (S.aux_sym_125 L f).ideal
      (S.aux_sym_125 L f).mult (S.aux_sym_125 L f).boundary)

theorem aux_eq_lem_15500
    (D : AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71) :
    t.length = s.length := by
  have h : t.auxDef_2183.length = s.auxDef_2183.length := D.length_eq
  rw [AuxNs3839.aux_eq_lem_10399, AuxNs3839.aux_eq_lem_10399] at h
  exact h

noncomputable def auxDef_1032
    (D : AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71) :
    t.obj t.length ⟶ s.obj s.length :=
  D.auxDef_109

theorem aux_eq_lem_15913
    (D : AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71) :
    auxDef_1032 S L f s t D = D.auxDef_109 := rfl

@[reducible] noncomputable def sheafListComapDef_5
    (D : AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (aux_sym_899 : List (s.obj s.length).IdealSheafData) : List (t.obj t.length).IdealSheafData :=
  aux_sym_899.map (fun A => A.comap (auxDef_1032 S L f s t D))

theorem sheaf_comap_nonempty_of_list_lem_2
    (D : AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    [CharZero L]
    [AlgebraicGeometry.Flat (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))]
    (hderiv : schemeSheafRingHomDef.{u}) (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (A : ℕ → AuxNs588.{u}) (aux_sym_10112 : AuxNs588.{u}) (j : ℕ)
    (hspec : AuxNs6162 P j (A j) aux_sym_10112)
    (T T' : AuxNs6492.{u})
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535))
    (hV : S.AuxNs91) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_38299 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (S.aux_sym_125 L f).AuxNs91)
    (h_step_27837 : ∀ x : ↥(S.aux_sym_125 L f).scheme,
      aux_sym_9990 (S.aux_sym_125 L f).ideal x ≤ ((S.aux_sym_125 L f).mult : ℕ∞))
    (h_step_41961 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).dim ≤ T.dim)
    (hP : P (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).dim)
    (hVc : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).AuxNs91)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ aux_sym_4569 ∈ (s.boundary s.length).take keep,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (aux_sym_4569.support : Set ↥(s.obj s.length)) = ∅)
    (h_step_302 : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep).dim ≤ T'.dim)
    (hP' : P (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep).dim)
    (h_step_4037 : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep).AuxNs91)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (sheafListComapDef_5 S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (h_step_54826 : ∀ aux_sym_4569 ∈ (t.boundary t.length).take keep,
      aux_sym_2398 (t.ideal t.length) (S.aux_sym_125 L f).mult ∩
        (aux_sym_4569.support : Set ↥(t.obj t.length)) = ∅)
    (h_step_13759 : ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).AuxNs91)
    (hPb : P ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).dim)
    (h_step_48929 : ∀ x : ↥((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).scheme,
      aux_sym_9990 ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).ideal x ≤
        ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).mult : ℕ∞))
    (h_step_46571 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).aux_sym_535,
      ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).auxDef_9185 hft) :
    Nonempty (AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      (AuxNs2495.sheafDef_19 hinv T' (fun S' _ i => A i S') (S.aux_sym_125 L f) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109)
        keep j).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') S s extra keep
        j).auxDef_2183.toAuxStruct71) := by
  classical
  have hlen : t.length = s.length := aux_eq_lem_15500 S L f s t D
  have hm' : 1 ≤ (S.aux_sym_125 L f).mult := hm
  have hbe : sheafListComapDef_5 S L f s t D extra = extra.map (fun A => A.comap D.auxDef_109) := rfl
  obtain ⟨h_step_45975, heq1, -⟩ :=
    AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A aux_sym_10112 j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) S hV hm hO s extra keep h_step_37070 hdim hP hVc hj hsep
  obtain ⟨h_step_22536, heq2, -⟩ :=
    AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T' P A aux_sym_10112 j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) (S.aux_sym_125 L f) hV' hm' h_step_27837 t (sheafListComapDef_5 S L f s t D extra) keep
      h_step_18158 h_step_302 hP' h_step_4037 hj' h_step_54826
  have hcz : CharZero S.base := hV.charZero
  have h_step_42859 : AlgebraicGeometry.Smooth
      ((s.proj s.length ≫ S.aux_sym_535 : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hVc.smooth
  have h_step_30411 : AlgebraicGeometry.Smooth
      ((t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535 :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    h_step_4037.smooth
  have h_step_9412 : AlgebraicGeometry.LocallyOfFiniteType
      ((s.proj s.length ≫ S.aux_sym_535 : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    h_step_37070
  have h_step_13670 : AlgebraicGeometry.LocallyOfFiniteType
      ((t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535 :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    h_step_18158
  have hbase : IsPullback (D.comp t.length le_rfl)
      (t.auxDef_2183.toAuxStruct71.aux_sym_535 t.length)
      (s.auxDef_2183.toAuxStruct71.aux_sym_535 t.length)
      (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)) :=
    le_of_scheme_lem_16
      (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71 t.length D.comp D.comp_zero D.pullback
      t.length le_rfl
  have h_step_40994 := of_scheme_lem_510 s.auxDef_2183.toAuxStruct71 hlen hbase
  have h_step_30135 := h_step_40994.paste_vert
    (IsPullback.of_hasPullback S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
  have e1 : t.auxDef_2183.toAuxStruct71.aux_sym_535 t.length = t.proj t.length :=
    AuxNs3839.aux_eq_lem_9523 t t.length
  have e2 : s.auxDef_2183.toAuxStruct71.aux_sym_535 s.length = s.proj s.length :=
    AuxNs3839.aux_eq_lem_9523 s s.length
  have hsq : IsPullback D.auxDef_109 (t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535)
      (s.proj s.length ≫ S.aux_sym_535) (schemeRingHomDef_25 S.base L f) := by
    rw [← e1, ← e2]
    exact h_step_30135
  have h_step_50534 : IsPullback D.auxDef_109 (t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535)
      (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535
      (schemeRingHomDef_25 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).base L f) := hsq
  obtain ⟨ι, hfst, hsnd⟩ :
      ∃ e : t.obj t.length ≅ pullback (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).base L f),
        (e.hom ≫ pullback.fst (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535
            (schemeRingHomDef_25 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).base L f) = D.auxDef_109) ∧
          (e.hom ≫ pullback.snd (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535
              (schemeRingHomDef_25 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).base L f)
            = t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535) :=
    ⟨h_step_50534.isoPullback, h_step_50534.isoPullback_hom_fst, h_step_50534.isoPullback_hom_snd⟩
  have h_step_10957 : IsIso ι.hom := inferInstance
  have h_step_33169 : AlgebraicGeometry.Smooth ι.hom := inferInstance
  have h_step_38798 : AlgebraicGeometry.Surjective ι.hom := inferInstance
  have aux_sym_2075 := (AuxNs3839.of_scheme_sheaf_lem_259 s).aux_sym_1817
  have hpi := AuxNs3839.comap_eq_of_sheaf_lem_8 (d := s.toAuxStruct155) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)) t D aux_sym_2075
    t.length le_rfl
  have hpb := AuxNs3839.comap_eq_lem_18 (d := s.toAuxStruct155) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)) t D h_step_38299 h_step_41961
    t.length le_rfl
  have aux_sym_6094 : AuxNs3839.comapDef_16 (q := (S.aux_sym_125 L f).aux_sym_535)
      (g := pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)) (I := S.ideal) (m := S.mult)
      (E := S.boundary) (d := s.toAuxStruct155) t D t.length le_rfl ≫
        eqToHom (congrArg (fun n => s.obj n) hlen) = D.auxDef_109 := rfl
  have h_step_2754 : t.ideal t.length = (s.ideal s.length).comap D.auxDef_109 := by
    refine hpi.trans ?_
    rw [AuxNs3839.eq_of_scheme_sheaf_lem_193 s t.length (le_of_eq hlen),
      AuxNs3839.comap_eq_lem_20 s hlen, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => (s.ideal s.length).comap q) aux_sym_6094
  have h_step_56155 : t.boundary t.length
      = (s.boundary s.length).map (fun A => A.comap D.auxDef_109) := by
    refine hpb.trans ?_
    rw [AuxNs3839.eq_of_scheme_sheaf_lem_253 s t.length (le_of_eq hlen),
      AuxNs3839.comap_lem_3 s hlen, List.map_map]
    refine List.map_congr_left fun A _ => ?_
    simp only [Function.comp_apply, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => A.comap q) aux_sym_6094
  have h_step_44906 := comap_eq_of_scheme_sheaf_lem_138 hderiv S.base L f
    (s.proj s.length ≫ S.aux_sym_535) (t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535)
    D.auxDef_109 hsq (s.ideal s.length) S.mult
  have aux_sym_8526 : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
        (sheafListComapDef_5 S L f s t D extra) keep).ideal
      = ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).ideal.comap ι.hom := by
    have hA : ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).ideal.comap ι.hom
        = (AuxNs1396.sheafDef_21 S s h_step_37070).comap D.auxDef_109 := by
      refine Eq.trans (congrArg (fun I => I.comap ι.hom)
        (AuxNs6492.comap_of_ring_hom_lem (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep) L f)) ?_
      refine Eq.trans (Scheme.IdealSheafData.comap_comp _ _ _).symm ?_
      refine Eq.trans (congrArg
        (fun m => (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).ideal.comap m) hfst) ?_
      exact congrArg (fun I => I.comap D.auxDef_109)
        (AuxNs1396.eq_of_sheaf_list_lem_25 S s h_step_37070 extra keep)
    have hB : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
          (sheafListComapDef_5 S L f s t D extra) keep).ideal
        = (AuxNs1396.sheafDef_21 S s h_step_37070).comap D.auxDef_109 := by
      rw [AuxNs1396.eq_of_sheaf_list_lem_25 (S.aux_sym_125 L f) t h_step_18158 (sheafListComapDef_5 S L f s t D extra) keep,
        AuxNs1396.aux_lem_24933 (S.aux_sym_125 L f) t h_step_18158, AuxNs1396.aux_lem_24933 S s h_step_37070,
        h_step_2754]
      exact h_step_44906
    exact hB.trans hA.symm
  have aux_sym_7917 : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
        (sheafListComapDef_5 S L f s t D extra) keep).boundary
      = (((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).boundary).map
          (fun aux_sym_4569 => aux_sym_4569.comap ι.hom) := by
    have r1 : (((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).boundary).map
          (fun aux_sym_4569 => aux_sym_4569.comap ι.hom)
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.auxDef_109) := by
      refine Eq.trans (congrArg (fun l => l.map (fun aux_sym_4569 => aux_sym_4569.comap ι.hom))
        (AuxNs6492.comap_of_ring_hom_lem_6
          (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep) L f)) ?_
      refine Eq.trans (comap_eq_of_scheme_sheaf_lem_90 ι.hom
        (pullback.fst (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535
          (schemeRingHomDef_25 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).base L f))
        (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).boundary) ?_
      refine Eq.trans (congrArg (fun m =>
        (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).boundary.map
          (fun A => A.comap m)) hfst) ?_
      exact congrArg (fun l => l.map (fun A => A.comap D.auxDef_109))
        (AuxNs3509.eq_of_sheaf_list_lem S s h_step_37070 extra keep)
    have r2 : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
          (sheafListComapDef_5 S L f s t D extra) keep).boundary
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.auxDef_109) := by
      refine Eq.trans (AuxNs3509.eq_of_sheaf_list_lem (S.aux_sym_125 L f) t h_step_18158
        (sheafListComapDef_5 S L f s t D extra) keep) ?_
      exact comap_eq_of_scheme_sheaf_lem_84 D.auxDef_109 extra (s.boundary s.length)
        (sheafListComapDef_5 S L f s t D extra) (t.boundary t.length) keep hbe h_step_56155
    exact r2.trans r1.symm
  have h_step_1483 : ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).aux_sym_1880
        (t.obj t.length)
        (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
          (sheafListComapDef_5 S L f s t D extra) keep).aux_sym_535 ι.hom
      = AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158 (sheafListComapDef_5 S L f s t D extra) keep :=
    of_scheme_sheaf_lem_40 _ aux_sym_8526.symm rfl aux_sym_7917.symm
  have h_step_51384 : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535 := hVc.fld_2769
  have h_step_33471 : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).auxDef_7325 :=
    AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S hV hm hO s h_step_37070 extra keep hVc
  have hD1 : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).auxDef_9185 h_step_51384 :=
    AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S hV hm hO s h_step_37070 extra keep hVc
  have hj1 : j < (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).boundary.length :=
    lt_of_lt_of_eq hj (congrArg List.length
      (AuxNs3509.eq_of_sheaf_list_lem S s h_step_37070 extra keep)).symm
  have h_step_18005 : ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 _).mpr h_step_48929
  have h_step_8544 : ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).boundary.length
      = (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).boundary.length :=
    (congrArg List.length
      (AuxNs6492.comap_of_ring_hom_lem_6 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep) L f)).trans
      (List.length_map _)
  have h_step_20150 :
      j < ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f).boundary.length :=
    lt_of_lt_of_eq hj1 h_step_8544.symm
  have hbc := hspec.of_ring_hom_lem_120 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep)
    hVc hP h_step_33471 hD1 hj1 L f h_step_13759 hPb h_step_18005 (h_step_46571 h_step_13759.fld_2769) h_step_20150
  have h_step_4870 : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep).auxDef_7325 :=
    AuxNs1396.of_sheaf_list_lem_13 h_step_14244 (S.aux_sym_125 L f) hV' hm' h_step_27837 t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep h_step_4037
  have h_step_53662 : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep).auxDef_9185 h_step_4037.fld_2769 :=
    AuxNs1396.of_sheaf_list_lem_41 h_step_14244 (S.aux_sym_125 L f) hV' hm' h_step_27837 t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep h_step_4037
  have hj2 : j < (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep).boundary.length :=
    lt_of_lt_of_eq hj' (congrArg List.length
      (AuxNs3509.eq_of_sheaf_list_lem (S.aux_sym_125 L f) t h_step_18158
        (sheafListComapDef_5 S L f s t D extra) keep)).symm
  have h_step_5860 := @AuxNs6162.of_scheme_lem_18 P j (A j) aux_sym_10112 hspec
    ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f) h_step_13759 hPb h_step_18005
    (h_step_46571 h_step_13759.fld_2769) h_step_20150 (t.obj t.length)
    (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep).aux_sym_535
    ι.hom h_step_33169 h_step_38798 hsnd
    (aux_lem_6951 h_step_1483 h_step_4037) (aux_lem_22150 P h_step_1483 hP')
    (aux_lem_23925 h_step_1483 h_step_4870)
    (aux_lem_9997 h_step_1483 _ _ h_step_53662)
    (aux_lt_lem_436 h_step_1483 hj2)
  have h_step_45398 : AuxNs1146 ι.hom
      (A j (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
        (sheafListComapDef_5 S L f s t D extra) keep)).toAuxStruct71
      (A j ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_125 L f)).toAuxStruct71 :=
    of_scheme_lem_404 (A j) h_step_1483 (HEq.refl ι.hom) h_step_5860
  have hcomp := of_scheme_lem_322 hfst (h_step_45398.comp hbc)
  have h_step_485 := (hcomp.of_scheme_lem_298 (AuxStruct155.of_scheme_lem_515 _).symm).of_scheme_lem_358
    (AuxStruct155.of_scheme_lem_515 _).symm
  have aux_sym_4735 := AuxStruct155.aux_eq_lem_1208
    (AuxStruct155.auxDef_8343 (A j (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep)).toAuxStruct71)
    (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult (s.boundary s.length) h_step_45975
  have aux_sym_2947 := AuxStruct155.aux_eq_lem_1208
    (AuxStruct155.auxDef_8343 (A j (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (sheafListComapDef_5 S L f s t D extra) keep)).toAuxStruct71)
    (t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535) (t.ideal t.length) (S.aux_sym_125 L f).mult
    (t.boundary t.length) h_step_22536
  have aux_sym_8433 := schemeDef_83 aux_sym_2947.symm aux_sym_4735.symm h_step_485.schemeDef_24
  have main := of_scheme_sheaf_lem_218 heq1.symm heq2.symm
    (AuxNs3839.of_scheme_sheaf_lem_89
      (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)) s _ t _ hinv D aux_sym_8433)
  exact ⟨main.schemeDef_24⟩

end AuxNs1396

end AuxNs6572

end
