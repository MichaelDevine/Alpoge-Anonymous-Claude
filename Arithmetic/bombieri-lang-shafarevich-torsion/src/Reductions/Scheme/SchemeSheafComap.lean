import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeSheafComapEq15
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

abbrev schemeDef_236 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : AuxStruct71 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.fst g g) (t.aux_sym_535 i)

abbrev schemeDef_105 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : AuxStruct71 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.snd g g) (t.aux_sym_535 i)

private theorem of_scheme_lem_476 {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {h : C ⟶ D} (H : IsPullback p q f h) [AlgebraicGeometry.Flat h] :
    AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) H.flip inferInstance

private theorem of_scheme_lem_206 {P P' A B C : Scheme.{u}} {pf : P' ⟶ A} {aux_sym_6886 : P' ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (H : IsPullback pf aux_sym_6886 f g) (e : P ≅ P') :
    IsPullback (e.hom ≫ pf) (e.hom ≫ aux_sym_6886) f g := by
  have E : IsPullback e.hom (e.hom ≫ aux_sym_6886) aux_sym_6886 (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := E.paste_horiz H
  rwa [Category.id_comp] at h

theorem comap_eq_of_scheme_lem_21 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) (n : ℕ) {X : Scheme.{u}} (π : X ⟶ Y)
    (γ : t.auxDef_136 n ⟶ X) [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.QuasiCompact γ]
    (hsq : IsPullback γ (t.aux_sym_535 n) π g)
    (e : schemeDef_236 g t n ≅ schemeDef_105 g t n)
    (h_step_12407 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.aux_sym_535 n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.aux_sym_535 n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.aux_sym_535 n)
      = pullback.fst (pullback.fst g g) (t.aux_sym_535 n))
    (h_step_32710 : e.hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.aux_sym_535 n) ≫ γ) :
    ((t.center n).map γ).comap γ = t.center n := by
  have h_step_2770 : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n))
      (pullback.fst (pullback.fst g g) (t.aux_sym_535 n)) (t.aux_sym_535 n) (pullback.snd g g) := by
    have h := of_scheme_lem_206
      (IsPullback.of_hasPullback (pullback.snd g g) (t.aux_sym_535 n)).flip e
    rwa [hbase] at h
  have aux_sym_6058 := h_step_2770.paste_vert (IsPullback.of_hasPullback g g).flip
  have h_step_28198 : pullback.fst (pullback.fst g g) (t.aux_sym_535 n) ≫ pullback.fst g g
      = pullback.snd (pullback.fst g g) (t.aux_sym_535 n) ≫ t.aux_sym_535 n := pullback.condition
  rw [h_step_28198, ← hsq.w] at aux_sym_6058
  have comm : (e.hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n)) ≫ γ
      = pullback.snd (pullback.fst g g) (t.aux_sym_535 n) ≫ γ := by
    rw [Category.assoc]
    exact h_step_32710
  have key : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n))
      (pullback.snd (pullback.fst g g) (t.aux_sym_535 n)) γ γ :=
    IsPullback.of_bot aux_sym_6058 comm hsq
  refine comap_eq_of_scheme_sheaf_lem_193 γ key (t.center n) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact h_step_12407

theorem eq_of_scheme_comap_lem_4 {W X : Scheme.{u}} {t : AuxStruct71 W} {n : ℕ}
    (hn : n < t.length) {γ : t.auxDef_136 n ⟶ X} (aux_sym_10493 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    ∃ q : t.auxDef_136 (n + 1) ⟶ AuxNs4921 ((t.center n).map γ),
      q ≫ AuxNs4921.proj ((t.center n).map γ) = t.aux_sym_1013 n ≫ γ ∧
        IsPullback q (t.aux_sym_1013 n) (AuxNs4921.proj ((t.center n).map γ)) γ := by
  have := aux_sym_10493
  have h' : AuxNs5124 (t.aux_sym_1013 n) (((t.center n).map γ).comap γ) := by
    rw [hc]
    exact t.aux_lem_28122 n hn
  exact (AuxNs4921.of_scheme_sheaf_lem_57 ((t.center n).map γ)).eq_of_scheme_sheaf_lem_219 γ h'

def schemeComapDef_9 {W X : Scheme.{u}} {t : AuxStruct71 W} {n : ℕ}
    (hn : n < t.length) {γ : t.auxDef_136 n ⟶ X} (aux_sym_10493 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    t.auxDef_136 (n + 1) ⟶ AuxNs4921 ((t.center n).map γ) :=
  (eq_of_scheme_comap_lem_4 hn aux_sym_10493 hc).choose

theorem eq_of_scheme_comap_lem_7 {W X : Scheme.{u}} {t : AuxStruct71 W} {n : ℕ}
    (hn : n < t.length) {γ : t.auxDef_136 n ⟶ X} (aux_sym_10493 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    schemeComapDef_9 hn aux_sym_10493 hc ≫ AuxNs4921.proj ((t.center n).map γ) = t.aux_sym_1013 n ≫ γ :=
  (eq_of_scheme_comap_lem_4 hn aux_sym_10493 hc).choose_spec.1

theorem of_scheme_comap_lem_6 {W X : Scheme.{u}} {t : AuxStruct71 W} {n : ℕ}
    (hn : n < t.length) {γ : t.auxDef_136 n ⟶ X} (aux_sym_10493 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    IsPullback (schemeComapDef_9 hn aux_sym_10493 hc) (t.aux_sym_1013 n)
      (AuxNs4921.proj ((t.center n).map γ)) γ :=
  (eq_of_scheme_comap_lem_4 hn aux_sym_10493 hc).choose_spec.2

theorem of_scheme_comap_lem {W Y X : Scheme.{u}} (g : W ⟶ Y) (t : AuxStruct71 W)
    {n : ℕ} (hn : n < t.length) (π : X ⟶ Y) {γ : t.auxDef_136 n ⟶ X}
    (aux_sym_10493 : AlgebraicGeometry.Flat γ) (hc : ((t.center n).map γ).comap γ = t.center n)
    (hsq : IsPullback γ (t.aux_sym_535 n) π g) :
    IsPullback (schemeComapDef_9 hn aux_sym_10493 hc) (t.aux_sym_535 (n + 1))
      (AuxNs4921.proj ((t.center n).map γ) ≫ π) g := by
  have h := (of_scheme_comap_lem_6 hn aux_sym_10493 hc).paste_vert hsq
  rwa [← t.aux_eq_lem_14680 n] at h

theorem eq_of_scheme_comap_lem_6 {W Y X : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) {n : ℕ} (hn : n < t.length) (π : X ⟶ Y)
    {γ : t.auxDef_136 n ⟶ X} (aux_sym_10493 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n)
    (h_step_31014 : IsPullback γ (t.aux_sym_535 n) π g)
    (e : schemeDef_236 g t n ≅ schemeDef_105 g t n)
    (e' : schemeDef_236 g t (n + 1) ≅ schemeDef_105 g t (n + 1))
    (hee : e'.hom ≫ t.schemeDef_5 (pullback.snd g g) (Nat.le_succ n)
      = t.schemeDef_5 (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (h_step_32710 : e.hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.aux_sym_535 n) ≫ γ) :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 (n + 1)) ≫ schemeComapDef_9 hn aux_sym_10493 hc
      = pullback.snd (pullback.fst g g) (t.aux_sym_535 (n + 1)) ≫ schemeComapDef_9 hn aux_sym_10493 hc := by
  have := aux_sym_10493
  have hfst : AlgebraicGeometry.Flat (pullback.fst g g) :=
    of_scheme_lem_476 (IsPullback.of_hasPullback g g)
  have hdc : AlgebraicGeometry.Flat (schemeComapDef_9 hn aux_sym_10493 hc) :=
    of_scheme_lem_476 (of_scheme_comap_lem_6 hn aux_sym_10493 hc)
  have h_step_26929 : pullback.snd (pullback.fst g g) (t.aux_sym_535 (n + 1)) ≫ t.aux_sym_1013 n
      = t.schemeDef_5 (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.aux_sym_535 n) :=
    (t.eq_of_scheme_lem_5 (pullback.fst g g) (Nat.le_succ n)).symm
  have h_step_54396 : pullback.snd (pullback.snd g g) (t.aux_sym_535 (n + 1)) ≫ t.aux_sym_1013 n
      = t.schemeDef_5 (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n) :=
    (t.eq_of_scheme_lem_5 (pullback.snd g g) (Nat.le_succ n)).symm
  have h_step_4735 : pullback.snd (pullback.fst g g) (t.aux_sym_535 (n + 1)) ≫ t.aux_sym_1013 n ≫ γ
      = t.schemeDef_5 (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.aux_sym_535 n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, h_step_26929]
  have h_step_41402 : pullback.snd (pullback.snd g g) (t.aux_sym_535 (n + 1)) ≫ t.aux_sym_1013 n ≫ γ
      = t.schemeDef_5 (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, h_step_54396]
  have hk : AuxNs5008 (((t.center n).map γ).comap
      (pullback.snd (pullback.fst g g) (t.aux_sym_535 (n + 1)) ≫
        schemeComapDef_9 hn aux_sym_10493 hc ≫ AuxNs4921.proj ((t.center n).map γ))) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact AuxNs5008.comap_of_scheme_sheaf_lem_103
      (AuxNs5008.comap_of_scheme_sheaf_lem_103 (AuxNs4921.of_scheme_sheaf_lem_57 ((t.center n).map γ)).1
        (schemeComapDef_9 hn aux_sym_10493 hc)) _
  refine AuxNs5124.aux_eq_lem_244 (AuxNs4921.of_scheme_sheaf_lem_57 ((t.center n).map γ)) hk ?_ ?_
  · simp only [Category.assoc]
    rw [eq_of_scheme_comap_lem_7 hn aux_sym_10493 hc, h_step_41402, h_step_4735, ← Category.assoc, hee,
      Category.assoc, h_step_32710]
  · rw [Category.assoc]

structure SchemeSheafComapStruct2 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : AuxStruct71 W) (n : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.auxDef_136 n ⟶ X)
    (e' : schemeDef_236 g t (n + 1) ≅ schemeDef_105 g t (n + 1)) where
  total : Scheme.{u}
  fld_3 : total ⟶ Y
  down : total ⟶ X
  aux_sym_4984 : X.IdealSheafData
  fld_617 : t.auxDef_136 (n + 1) ⟶ total
  fld_176 : aux_sym_4984.comap γ = t.center n
  fld_2014 : AuxNs5124 down aux_sym_4984
  aux_sym_6298 : fld_617 ≫ down = t.aux_sym_1013 n ≫ γ
  fld_293 : IsPullback fld_617 (t.aux_sym_1013 n) down γ
  fld_483 : IsPullback fld_617 (t.aux_sym_535 (n + 1)) fld_3 g
  h_step_43762 :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 (n + 1)) ≫ fld_617
      = pullback.snd (pullback.fst g g) (t.aux_sym_535 (n + 1)) ≫ fld_617
  fld_1074 : fld_3 = down ≫ π

def aux_decl_733 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) {n : ℕ} (hn : n < t.length)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.auxDef_136 n ⟶ X)
    (hsq : IsPullback γ (t.aux_sym_535 n) π g)
    (e : schemeDef_236 g t n ≅ schemeDef_105 g t n)
    (e' : schemeDef_236 g t (n + 1) ≅ schemeDef_105 g t (n + 1))
    (hee : e'.hom ≫ t.schemeDef_5 (pullback.snd g g) (Nat.le_succ n)
      = t.schemeDef_5 (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (h_step_12407 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.aux_sym_535 n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.aux_sym_535 n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.aux_sym_535 n)
      = pullback.fst (pullback.fst g g) (t.aux_sym_535 n))
    (h_step_32710 : e.hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.aux_sym_535 n) ≫ γ) :
    SchemeSheafComapStruct2 g t n π γ e' :=
  haveI hfl : AlgebraicGeometry.Flat γ := of_scheme_lem_476 hsq
  haveI h_step_466 : AlgebraicGeometry.QuasiCompact γ := of_scheme_lem_446 hsq.flip
  have hc : ((t.center n).map γ).comap γ = t.center n :=
    comap_eq_of_scheme_lem_21 g t n π γ hsq e h_step_12407 hbase h_step_32710
  { total := AuxNs4921 ((t.center n).map γ)
    fld_3 := AuxNs4921.proj ((t.center n).map γ) ≫ π
    down := AuxNs4921.proj ((t.center n).map γ)
    aux_sym_4984 := (t.center n).map γ
    fld_617 := schemeComapDef_9 hn hfl hc
    fld_176 := hc
    fld_2014 := AuxNs4921.of_scheme_sheaf_lem_57 ((t.center n).map γ)
    aux_sym_6298 := eq_of_scheme_comap_lem_7 hn hfl hc
    fld_293 := of_scheme_comap_lem_6 hn hfl hc
    fld_483 := of_scheme_comap_lem g t hn π hfl hc hsq
    h_step_43762 := eq_of_scheme_comap_lem_6 g t hn π hfl hc hsq e e' hee h_step_32710
    fld_1074 := rfl }

end AuxNs6572
