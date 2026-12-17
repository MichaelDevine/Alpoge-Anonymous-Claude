import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafRingHomEq
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq12
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeListComapNonempty
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafRingHom21
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

def ringHomDef_78 (P : ℕ → Prop) : Prop :=
  ∀ (R : AuxNs6492.{u}) (L : Type u) [Field L] [CharZero L] (f : R.base →+* L),
    R.AuxNs91 → P R.dim →
    (∀ x : ↥R.scheme, aux_sym_9990 R.ideal x ≤ (R.mult : ℕ∞)) →
    (∀ hft : AlgebraicGeometry.LocallyOfFiniteType R.aux_sym_535, R.auxDef_9185 hft) →
      (R.aux_sym_125 L f).AuxNs91 ∧
      P (R.aux_sym_125 L f).dim ∧
      (∀ x : ↥(R.aux_sym_125 L f).scheme,
        aux_sym_9990 (R.aux_sym_125 L f).ideal x ≤ (R.mult : ℕ∞)) ∧
      (∀ hft : AlgebraicGeometry.LocallyOfFiniteType (R.aux_sym_125 L f).aux_sym_535,
        (R.aux_sym_125 L f).auxDef_9185 hft)

theorem AuxNs6492.eq_of_ring_hom_lem_57 (S : AuxNs6492.{u}) (L : Type u) [Field L]
    (f : S.base →+* L) :
    (S.aux_sym_125 L f).boundary.length = S.boundary.length := by
  have h : (S.aux_sym_125 L f).boundary.length
      = (List.map (fun D => D.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)))
          S.boundary).length :=
    congrArg List.length (S.comap_of_ring_hom_lem_6 L f)
  rw [h]
  simp

namespace SchemeSheafNs26

private theorem sheaf_list_lt_lem_2 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h : (s.boundary s.length).length = S.boundary.length + s.length :=
    s.aux_eq_lem_52 s.length le_rfl
  have h2 : (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length
      = S.boundary.length + s.length := by
    simp [h]
  rw [h2]
  omega

private theorem nonempty_of_scheme_lem_9 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : AuxStruct71 X') (s : AuxStruct71 X) (ht : t.length = 0) (hs : s.length = 0) :
    Nonempty (AuxNs3524 g t s) :=
  ⟨{ comp := fun i hi =>
        eqToHom (congrArg t.auxDef_136 (show i = 0 by omega)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.auxDef_136 (show (0 : ℕ) = i by omega))
     comp_zero := by simp
     pullback := fun i hi => absurd hi (by omega)
     length_eq := by rw [ht, hs]
     center_eq := fun i hi => absurd hi (by omega) }⟩

private theorem eq_of_scheme_sheaf_lem_214
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : AuxNs3839 p I m E) (t : AuxNs3839 p' I' m' E')
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71) :
    t.length = s.length := by
  have h := D.length_eq
  rwa [AuxNs3839.aux_eq_lem_10399, AuxNs3839.aux_eq_lem_10399] at h

private def schemeSheafListDef_11
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : AuxNs3839 p I m E) (t : AuxNs3839 p' I' m' E')
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ s.obj i :=
  D.comp i (t.le_of_scheme_sheaf_lem_31 hi)

private theorem eq_of_scheme_sheaf_lem_217
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : AuxNs3839 p I m E) (t : AuxNs3839 p' I' m' E')
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h0 : 0 ≤ t.length) :
    schemeSheafListDef_11 s t D 0 h0 ≫ s.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

private theorem comap_eq_of_scheme_sheaf_lem_113 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (H : X.IdealSheafData) (a b : ℕ) (hab : a = b)
    (hh : s.obj a = s.obj b) :
    (AuxNs2495.sheafComapDef_15 s H b).comap (eqToHom hh) = AuxNs2495.sheafComapDef_15 s H a := by
  subst hab
  simp

private theorem comap_le_of_scheme_sheaf_lem_14
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (aux_sym_10493 : AlgebraicGeometry.Flat g)
    (s : AuxNs3839 p I m E) (t : AuxNs3839 p' I' m' E')
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_38299 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_step_41961 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      AuxNs2495.sheafComapDef_15 t (H.comap g) i
        = (AuxNs2495.sheafComapDef_15 s H i).comap (schemeSheafListDef_11 s t D i hi) := by
  have := aux_sym_10493
  have hlen := eq_of_scheme_sheaf_lem_214 s t D
  intro i
  induction i with
  | zero =>
    intro hi
    rw [AuxNs2495.comap_eq_of_sheaf_lem_21, AuxNs2495.comap_eq_of_sheaf_lem_21,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      eq_of_scheme_sheaf_lem_217 s t D hi]
  | succ i ih =>
    intro hi
    have hlt : i < t.length := hi
    have hle : i ≤ t.length := le_of_lt hlt
    have := h_step_38299 (i + 1) (by omega)
    have := h_step_41961 (i + 1) (by omega)
    have h_step_24710 : AlgebraicGeometry.Flat (schemeSheafListDef_11 s t D i hle) :=
      D.aux_lem_5390 i (t.le_of_scheme_sheaf_lem_31 hle)
    have := h_step_24710
    have hsq : IsPullback (schemeSheafListDef_11 s t D (i + 1) hi) (t.map i) (s.map i)
        (schemeSheafListDef_11 s t D i hle) := by
      have h := D.pullback i (t.lt_of_scheme_sheaf_lem_10 hlt)
      have key : ∀ (a : t.obj (i + 1) ⟶ t.obj i) (b : s.obj (i + 1) ⟶ s.obj i),
          a = t.map i → b = s.map i →
          IsPullback (schemeSheafListDef_11 s t D (i + 1) hi) a b (schemeSheafListDef_11 s t D i hle) →
          IsPullback (schemeSheafListDef_11 s t D (i + 1) hi) (t.map i) (s.map i) (schemeSheafListDef_11 s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (AuxNs3839.aux_eq_lem_12104 t i)
        (AuxNs3839.aux_eq_lem_12104 s i) h
    have hc : t.center i = (s.center i).comap (schemeSheafListDef_11 s t D i hle) := by
      have h := D.center_eq i (t.lt_of_scheme_sheaf_lem_10 hlt)
      have key : ∀ (a : (t.obj i).IdealSheafData) (b : (s.obj i).IdealSheafData),
          a = t.center i → b = s.center i →
          a = b.comap (schemeSheafListDef_11 s t D i hle) →
          t.center i = (s.center i).comap (schemeSheafListDef_11 s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (AuxNs3839.aux_eq_lem_8556 t i)
        (AuxNs3839.aux_eq_lem_8556 s i) h
    have key := comap_eq_of_scheme_sheaf_lem_159 (s.map i)
      (schemeSheafListDef_11 s t D i hle) (t.map i) (schemeSheafListDef_11 s t D (i + 1) hi) hsq (s.center i)
      (AuxNs2495.sheafComapDef_15 s H i) (s.fld_1324 i (by omega))
    rw [AuxNs2495.of_sheaf_lem_24, AuxNs2495.of_sheaf_lem_24, key, ih hle, hc]

private theorem comap_eq_of_scheme_sheaf_lem_206
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (aux_sym_10493 : AlgebraicGeometry.Flat g)
    (s : AuxNs3839 p I m E) (t : AuxNs3839 p' I' m' E')
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_38299 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_step_41961 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData)
    (top : t.obj t.length ⟶ s.obj s.length)
    (htop : top = schemeSheafListDef_11 s t D t.length le_rfl
      ≫ eqToHom (congrArg s.obj (eq_of_scheme_sheaf_lem_214 s t D))) :
    AuxNs2495.sheafDef_29 t (H.comap g)
      = (AuxNs2495.sheafDef_29 s H).comap top := by
  have h1 := comap_le_of_scheme_sheaf_lem_14 aux_sym_10493 s t D h_step_38299 h_step_41961 H t.length le_rfl
  rw [AuxNs2495.eq_of_sheaf_lem_16, AuxNs2495.eq_of_sheaf_lem_16, htop,
    Scheme.IdealSheafData.comap_comp,
    comap_eq_of_scheme_sheaf_lem_113 s H t.length s.length (eq_of_scheme_sheaf_lem_214 s t D)
      (congrArg s.obj (eq_of_scheme_sheaf_lem_214 s t D))]
  exact h1

private theorem nonempty_of_sheaf_ring_hom_lem
    (hderiv : schemeSheafRingHomDef.{u}) (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T T' : AuxNs6492.{u}) (h_step_44540 : P T.dim) (h_step_51731 : P T'.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_30676 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))]
    (hV' : (S.aux_sym_125 L f).AuxNs91)
    (h_step_27837 : ∀ x : ↥(S.aux_sym_125 L f).scheme,
      aux_sym_9990 (S.aux_sym_125 L f).ideal x ≤ ((S.aux_sym_125 L f).mult : ℕ∞))
    (h_step_49495 : (S.aux_sym_125 L f).dim ≤ T'.dim)
    (hbc : ringHomDef_78.{u} P)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (t : AuxNs3839 (S.aux_sym_125 L f).aux_sym_535 (S.aux_sym_125 L f).ideal
      (S.aux_sym_125 L f).mult (S.aux_sym_125 L f).boundary)
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535))
    (D : AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (extra : List (s.obj s.length).IdealSheafData)
    (extra' : List (t.obj t.length).IdealSheafData)
    (h_step_35041 : extra' = extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109)
    (keep j : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).AuxNs91)
    (h_step_4037 : (AuxNs3509.sheafListDef_2 (S.aux_sym_125 L f) t h_step_18158
      (AuxNs1396.sheafListComapDef_5 S L f s t D extra) keep).AuxNs91)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (AuxNs1396.sheafListComapDef_5 S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hsep : ∀ aux_sym_4569 ∈ (s.boundary s.length).take keep,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (aux_sym_4569.support : Set ↥(s.obj s.length)) = ∅)
    (h_step_54826 : ∀ aux_sym_4569 ∈ (t.boundary t.length).take keep,
      aux_sym_2398 (t.ideal t.length) (S.aux_sym_125 L f).mult ∩
        (aux_sym_4569.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      (AuxNs2495.sheafDef_19 hinv T' (fun S' _ i => A i S') (S.aux_sym_125 L f) t extra'
        keep j).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') S s extra keep
        j).auxDef_2183.toAuxStruct71) := by
  subst h_step_35041
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hdim := h_step_14244.le_of_sheaf_list_lem_5 hV s h_step_37070 extra keep h_step_30676
  have h_step_16001 := h_step_14244.le_of_sheaf_list_lem_5 hV' t h_step_18158 (AuxNs1396.sheafListComapDef_5 S L f s t D extra) keep h_step_49495
  have hP := hmono _ _ hdim h_step_44540
  have hP2 := hmono _ _ h_step_16001 h_step_51731
  have h_step_35763 : ∀ x : ↥(AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).scheme,
      aux_sym_9990 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).ideal x
        ≤ ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).mult : ℕ∞) :=
    (AuxNs6492.aux_iff_lem_225 _).mp
      (AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S hV hm hO s h_step_37070 extra keep hVc)
  have h_step_24062 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535,
      (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).auxDef_9185 hft :=
    fun _ => AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S hV hm hO s h_step_37070 extra keep hVc
  obtain ⟨h_step_13759, hPb, h_step_48929, h_step_46571⟩ :=
    hbc (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep) L f hVc hP h_step_35763 h_step_24062
  exact AuxNs1396.sheaf_comap_nonempty_of_list_lem_2 S L f s t D hderiv h_step_14244 hinv P A B j
    (hspec j) T T' extra keep h_step_37070 h_step_18158 hV hm hO
    (SchemeSheafNs17.aux_sym_9691 h_step_14244 S hV s) hV' h_step_27837
    (SchemeSheafNs17.aux_sym_9691 h_step_14244 (S.aux_sym_125 L f) hV' t) hdim hP hVc hj hsep
    h_step_16001 hP2 h_step_4037 hj' h_step_54826 h_step_13759 hPb h_step_48929 h_step_46571

private theorem le_of_ring_hom_lem_3
    (hderiv : schemeSheafRingHomDef.{u}) (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T T' : AuxNs6492.{u}) (h_step_44540 : P T.dim) (h_step_51731 : P T'.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_30676 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))]
    (hV' : (S.aux_sym_125 L f).AuxNs91)
    (h_step_27837 : ∀ x : ↥(S.aux_sym_125 L f).scheme,
      aux_sym_9990 (S.aux_sym_125 L f).ideal x ≤ ((S.aux_sym_125 L f).mult : ℕ∞))
    (h_step_49495 : (S.aux_sym_125 L f).dim ≤ T'.dim)
    (hbc : ringHomDef_78.{u} P) :
    ∀ j : ℕ, j ≤ S.boundary.length →
      Nonempty (AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
        (AuxNs2495.auxDef_1477 hinv T' (fun S' _ i => A i S')
          (S.aux_sym_125 L f) j).auxDef_2183.toAuxStruct71
        (AuxNs2495.auxDef_1477 hinv T (fun S' _ i => A i S') S
          j).auxDef_2183.toAuxStruct71) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [AuxNs3509.aux_lem_2755, AuxNs3509.aux_lem_2755]
    exact nonempty_of_scheme_lem_9 _ _ _
      (eq_zero_of_scheme_sheaf_lem_6 _ _ _ _) (eq_zero_of_scheme_sheaf_lem_6 _ _ _ _)
  | succ j ih =>
    intro hj
    obtain ⟨D⟩ := ih (by omega)
    rw [AuxNs3509.aux_lem_18004, AuxNs3509.aux_lem_18004]
    have h_step_37070 := AuxNs1715.aux_lem_32272 h_step_14244 S hV
      (AuxNs2495.auxDef_1477 hinv T (fun S' _ i => A i S') S j) _ le_rfl
    have h_step_18158 := AuxNs1715.aux_lem_32272 h_step_14244 (S.aux_sym_125 L f) hV'
      (AuxNs2495.auxDef_1477 hinv T' (fun S' _ i => A i S') (S.aux_sym_125 L f) j) _ le_rfl
    exact nonempty_of_sheaf_ring_hom_lem hderiv h_step_14244 hinv P hmono A B hspec T T' h_step_44540 h_step_51731 S
      hV hO h_step_30676 L f hV' h_step_27837 h_step_49495 hbc _ _ h_step_37070 h_step_18158 D [] [] rfl 0 j
      (SchemeSheafNs17.sheaf_list_lem_5 h_step_14244 S hV _ h_step_37070)
      (SchemeSheafNs17.sheaf_list_lem_5 h_step_14244 (S.aux_sym_125 L f) hV' _ h_step_18158)
      (sheaf_list_lt_lem_2 S _ j (by omega))
      (sheaf_list_lt_lem_2 (S.aux_sym_125 L f) _ j
        (by rw [AuxNs6492.eq_of_ring_hom_lem_57]; omega))
      (SchemeSheafNs17.aux_eq_lem_2588 S _) (SchemeSheafNs17.aux_eq_lem_2588 (S.aux_sym_125 L f) _)

private theorem comap_of_sheaf_ring_hom_lem
    (hderiv : schemeSheafRingHomDef.{u}) (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T T' : AuxNs6492.{u}) (h_step_44540 : P T.dim) (h_step_51731 : P T'.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_30676 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))]
    (hV' : (S.aux_sym_125 L f).AuxNs91)
    (h_step_27837 : ∀ x : ↥(S.aux_sym_125 L f).scheme,
      aux_sym_9990 (S.aux_sym_125 L f).ideal x ≤ ((S.aux_sym_125 L f).mult : ℕ∞))
    (h_step_49495 : (S.aux_sym_125 L f).dim ≤ T'.dim)
    (hbc : ringHomDef_78.{u} P)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (h_step_36233 : AuxNs918 S.aux_sym_535 [H])
    (h_step_47210 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.aux_sym_125 L f).aux_sym_535],
      AuxNs4589 (S.aux_sym_125 L f).base (S.aux_sym_125 L f).aux_sym_535
        (S.aux_sym_125 L f).ideal (S.aux_sym_125 L f).mult
        (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))))
    (h_step_54377 : AuxNs918 (S.aux_sym_125 L f).aux_sym_535
      [H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))])
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (t : AuxNs3839 (S.aux_sym_125 L f).aux_sym_535 (S.aux_sym_125 L f).ideal
      (S.aux_sym_125 L f).mult (S.aux_sym_125 L f).boundary)
    (D : AuxNs3524 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (hsep : ∀ aux_sym_4569 ∈ (s.boundary s.length).take S.boundary.length,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (aux_sym_4569.support : Set ↥(s.obj s.length)) = ∅)
    (h_step_54826 : ∀ aux_sym_4569 ∈ (t.boundary t.length).take S.boundary.length,
      aux_sym_2398 (t.ideal t.length) (S.aux_sym_125 L f).mult ∩
        (aux_sym_4569.support : Set ↥(t.obj t.length)) = ∅) :
    AuxNs1146 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      (AuxNs2495.sheafDef_19 hinv T' (fun S' _ i => A i S') (S.aux_sym_125 L f) t
        [AuxNs2495.sheafDef_29 t
          (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)))]
        S.boundary.length 0).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') S s
        [AuxNs2495.sheafDef_29 s H] S.boundary.length 0).auxDef_2183.toAuxStruct71 := by
  have := hV.fld_2769
  have := hV'.fld_2769
  have hlen : (S.aux_sym_125 L f).boundary.length = S.boundary.length :=
    AuxNs6492.eq_of_ring_hom_lem_57 S L f
  have h_step_37070 := AuxNs1715.aux_lem_32272 h_step_14244 S hV s _ le_rfl
  have h_step_18158 := AuxNs1715.aux_lem_32272 h_step_14244 (S.aux_sym_125 L f) hV' t _
    le_rfl
  have h_step_38299 := SchemeSheafNs17.aux_sym_9691 h_step_14244 S hV s
  have h_step_41961 := SchemeSheafNs17.aux_sym_9691 h_step_14244 (S.aux_sym_125 L f) hV' t
  have htop : AuxNs1396.auxDef_1032 S L f s t D
      = schemeSheafListDef_11 s t D t.length le_rfl
        ≫ eqToHom (congrArg s.obj (eq_of_scheme_sheaf_lem_214 s t D)) :=
    D.eq_of_scheme_lem_501
  have hE : (AuxNs2495.sheafDef_29 s H).comap (AuxNs1396.auxDef_1032 S L f s t D)
      = AuxNs2495.sheafDef_29 t
        (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))) :=
    (comap_eq_of_scheme_sheaf_lem_206
      ‹AlgebraicGeometry.Flat (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))›
      s t D h_step_38299 h_step_41961 H (AuxNs1396.auxDef_1032 S L f s t D) htop).symm
  have h_step_26270 : AuxNs1396.sheafListComapDef_5 S L f s t D [AuxNs2495.sheafDef_29 s H]
      = [AuxNs2495.sheafDef_29 t
          (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)))] := by
    show [(AuxNs2495.sheafDef_29 s H).comap (AuxNs1396.auxDef_1032 S L f s t D)] = _
    rw [hE]
  have h_step_41884 : AuxNs918 (s.proj s.length ≫ S.aux_sym_535)
      ([AuxNs2495.sheafDef_29 s H] ++ (s.boundary s.length).drop S.boundary.length) := by
    rw [AuxNs2495.eq_of_sheaf_lem_16]
    exact of_sheaf_lem_16 h_step_14244 S hV hO H hH s
      (AuxNs1715.of_sheaf_lem_26 S s H h_step_36233) s.length le_rfl
  have h_step_31281 : AuxNs918 (t.proj t.length ≫ (S.aux_sym_125 L f).aux_sym_535)
      (AuxNs1396.sheafListComapDef_5 S L f s t D [AuxNs2495.sheafDef_29 s H] ++
        (t.boundary t.length).drop S.boundary.length) := by
    rw [h_step_26270, AuxNs2495.eq_of_sheaf_lem_16, ← hlen]
    exact of_sheaf_lem_16 h_step_14244 (S.aux_sym_125 L f) hV' h_step_27837
      (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))) h_step_47210 t
      (AuxNs1715.of_sheaf_lem_26 (S.aux_sym_125 L f) t
        (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))) h_step_54377) t.length le_rfl
  have h_step_32112 := AuxNs1715.of_sheaf_list_lem_4 h_step_14244 S hV s h_step_37070
    [AuxNs2495.sheafDef_29 s H] S.boundary.length h_step_41884
  have h_step_4900 := AuxNs1715.of_sheaf_list_lem_4 h_step_14244 (S.aux_sym_125 L f) hV' t h_step_18158
    (AuxNs1396.sheafListComapDef_5 S L f s t D [AuxNs2495.sheafDef_29 s H]) S.boundary.length h_step_31281
  obtain ⟨D2⟩ := nonempty_of_sheaf_ring_hom_lem hderiv h_step_14244 hinv P hmono A B hspec T T' h_step_44540
    h_step_51731 S hV hO h_step_30676 L f hV' h_step_27837 h_step_49495 hbc s t h_step_37070 h_step_18158 D [AuxNs2495.sheafDef_29 s H]
    [AuxNs2495.sheafDef_29 t
      (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f)))]
    h_step_26270.symm S.boundary.length 0 h_step_32112 h_step_4900 (by simp) (by simp [AuxNs1396.sheafListComapDef_5]) hsep h_step_54826
  exact D2.aux_sym_4903

theorem comap_of_sheaf_ring_hom_lem_5
    (hderiv : schemeSheafRingHomDef.{u}) (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T T' : AuxNs6492.{u}) (h_step_44540 : P T.dim) (h_step_51731 : P T'.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_30676 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))]
    (hV' : (S.aux_sym_125 L f).AuxNs91)
    (h_step_27837 : ∀ x : ↥(S.aux_sym_125 L f).scheme,
      aux_sym_9990 (S.aux_sym_125 L f).ideal x ≤ ((S.aux_sym_125 L f).mult : ℕ∞))
    (h_step_302 : (S.aux_sym_125 L f).dim ≤ T'.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (h_step_36233 : AuxNs918 S.aux_sym_535 [H])
    (h_step_47210 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.aux_sym_125 L f).aux_sym_535],
      AuxNs4589 (S.aux_sym_125 L f).base (S.aux_sym_125 L f).aux_sym_535
        (S.aux_sym_125 L f).ideal (S.aux_sym_125 L f).mult
        (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))))
    (h_step_54377 : AuxNs918 (S.aux_sym_125 L f).aux_sym_535
      [H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))])
    (hbc : ringHomDef_78.{u} P) :
    AuxNs1146 (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))
      (AuxNs2495.sheafDef_7 hinv T' (fun S' _ i => A i S') (S.aux_sym_125 L f)
        (H.comap (pullback.fst S.aux_sym_535
          (schemeRingHomDef_25 S.base L f)))).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') S H).auxDef_2183.toAuxStruct71 := by
  have hlen : (S.aux_sym_125 L f).boundary.length = S.boundary.length :=
    AuxNs6492.eq_of_ring_hom_lem_57 S L f
  obtain ⟨D⟩ := le_of_ring_hom_lem_3 hderiv h_step_14244 hinv P hmono A B hspec T T'
    h_step_44540 h_step_51731 S hV hO h_step_30676 L f hV' h_step_27837 h_step_302 hbc S.boundary.length le_rfl
  have h_step_45116 := SchemeSheafNs17.aux_lem_10635 h_step_14244 hinv P hmono A B hspec T h_step_44540
    S hV hO h_step_30676 H h_step_36233 S.boundary.length le_rfl
  have h_step_601 := SchemeSheafNs17.aux_lem_10635 h_step_14244 hinv P hmono A B hspec T'
    h_step_51731 (S.aux_sym_125 L f) hV' h_step_27837 h_step_302
    (H.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 S.base L f))) h_step_54377
    (S.aux_sym_125 L f).boundary.length le_rfl
  rw [hlen] at h_step_601
  rw [AuxNs3509.of_sheaf_lem_10, AuxNs3509.of_sheaf_lem_10, hlen]
  exact comap_of_sheaf_ring_hom_lem hderiv h_step_14244 hinv P hmono A B hspec T T' h_step_44540 h_step_51731 S hV
    hO h_step_30676 L f hV' h_step_27837 h_step_302 hbc H hH h_step_36233 h_step_47210 h_step_54377
    (AuxNs2495.auxDef_1477 hinv T (fun S' _ i => A i S') S S.boundary.length)
    (AuxNs2495.auxDef_1477 hinv T' (fun S' _ i => A i S') (S.aux_sym_125 L f)
      S.boundary.length)
    D (SchemeSheafNs17.aux_eq_lem_3191 S _ S.boundary.length h_step_45116.1)
    (SchemeSheafNs17.aux_eq_lem_3191 (S.aux_sym_125 L f) _ S.boundary.length h_step_601.1)

end SchemeSheafNs26

end AuxNs6572

end
