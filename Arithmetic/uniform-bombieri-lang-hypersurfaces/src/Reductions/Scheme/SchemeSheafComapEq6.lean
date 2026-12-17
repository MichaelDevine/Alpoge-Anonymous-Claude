import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComap
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_lem_413 {X X' : Scheme.{u}} (s : AuxStruct71 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeComapDef_4 φ).aux_sym_535 i = pullback.fst φ (s.aux_sym_535 i) := by
  induction i with
  | zero =>
    rw [AuxStruct71.aux_eq_lem_621, AuxStruct71.eq_of_scheme_lem_257]
  | succ n ih =>
    have hb : (s.schemeComapDef_4 φ).aux_sym_1013 n ≫ (s.schemeComapDef_4 φ).aux_sym_535 n
        = (s.schemeComapDef_4 φ).aux_sym_535 (n + 1) := by
      rw [AuxStruct71.aux_eq_lem_9810]
      exact AuxStruct71.aux_eq_lem_4611 _ _
    rw [← hb, ih, AuxStruct71.eq_of_scheme_lem_121]
    exact AuxStruct71.eq_of_scheme_lem_138 s φ _

theorem AuxStruct71.eq_of_scheme_lem_118 {X X' : Scheme.{u}} (s : AuxStruct71 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeComapDef_4 φ).aux_sym_535 i
      = eqToHom (s.eq_of_scheme_lem_426 φ i) ≫ pullback.fst φ (s.aux_sym_535 i) := by
  rw [eq_of_scheme_lem_413]
  exact (Category.id_comp _).symm

structure SchemeComapStruct3 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : AuxStruct71 W) where
  iso : ∀ i : ℕ, i ≤ t.length → (schemeDef_236 g t i ≅ schemeDef_105 g t i)
  comp_fst : ∀ (i : ℕ) (hi : i ≤ t.length),
    (iso i hi).hom ≫ pullback.fst (pullback.snd g g) (t.aux_sym_535 i)
      = pullback.fst (pullback.fst g g) (t.aux_sym_535 i)
  fld_176 : ∀ (i : ℕ) (hi : i < t.length),
    ((t.center i).comap (pullback.snd (pullback.snd g g) (t.aux_sym_535 i))).comap
        (iso i hi.le).hom
      = (t.center i).comap (pullback.snd (pullback.fst g g) (t.aux_sym_535 i))
  aux_sym_9987 : ∀ (i : ℕ) (hi : i < t.length),
    (iso (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ t.schemeDef_5 (pullback.snd g g) (Nat.le_succ i)
      = t.schemeDef_5 (pullback.fst g g) (Nat.le_succ i) ≫ (iso i hi.le).hom

private structure SchemeStruct6 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : AuxStruct71 W)
    (D : SchemeComapStruct3 g t) (n : ℕ) where
  X : Scheme.{u}
  str : X ⟶ Y
  aux_sym_9676 : t.auxDef_136 n ⟶ X
  hsq : n ≤ t.length → IsPullback aux_sym_9676 (t.aux_sym_535 n) str g
  aux_sym_2022 : ∀ hn : n ≤ t.length,
    (D.iso n hn).hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 n) ≫ aux_sym_9676
      = pullback.snd (pullback.fst g g) (t.aux_sym_535 n) ≫ aux_sym_9676

private structure SchemeSheafComapStruct {W Y : Scheme.{u}} (g : W ⟶ Y) (t : AuxStruct71 W)
    (D : SchemeComapStruct3 g t) (n : ℕ) (P : SchemeStruct6 g t D n) where
  next : SchemeStruct6 g t D (n + 1)
  down : next.X ⟶ P.X
  aux_sym_5619 : P.X.IdealSheafData
  aux_sym_3522 : n < t.length → AuxNs5124 down aux_sym_5619
  hpb : n < t.length → IsPullback next.aux_sym_9676 (t.aux_sym_1013 n) down P.aux_sym_9676
  aux_sym_4296 : n < t.length → t.center n = aux_sym_5619.comap P.aux_sym_9676

private def schemeDef_228 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : AuxStruct71 W)
    (D : SchemeComapStruct3 g t) : SchemeStruct6 g t D 0 where
  X := Y
  str := 𝟙 Y
  aux_sym_9676 := t.aux_sym_535 0 ≫ g
  hsq := fun _ => (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  aux_sym_2022 := fun h0 => by
    have c1 : pullback.fst (pullback.fst g g) (t.aux_sym_535 0) ≫ pullback.fst g g
        = pullback.snd (pullback.fst g g) (t.aux_sym_535 0) ≫ t.aux_sym_535 0 := pullback.condition
    have c2 : pullback.fst (pullback.snd g g) (t.aux_sym_535 0) ≫ pullback.snd g g
        = pullback.snd (pullback.snd g g) (t.aux_sym_535 0) ≫ t.aux_sym_535 0 := pullback.condition
    have aux_sym_10146 : pullback.fst g g ≫ g = pullback.snd g g ≫ g := pullback.condition
    have hf := D.comp_fst 0 h0
    calc (D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 0) ≫
          (t.aux_sym_535 0 ≫ g)
        = ((D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.aux_sym_535 0) ≫
            t.aux_sym_535 0) ≫ g := by
          simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst g g) (t.aux_sym_535 0) ≫ pullback.snd g g) ≫ g := by
          rw [← c2, ← Category.assoc, hf]
      _ = (pullback.fst (pullback.fst g g) (t.aux_sym_535 0) ≫ pullback.fst g g) ≫ g := by
          rw [Category.assoc, Category.assoc, aux_sym_10146]
      _ = pullback.snd (pullback.fst g g) (t.aux_sym_535 0) ≫ (t.aux_sym_535 0 ≫ g) := by
          rw [c1, Category.assoc]

private def schemeDef_186 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) (D : SchemeComapStruct3 g t)
    (n : ℕ) (P : SchemeStruct6 g t D n) : SchemeSheafComapStruct g t D n P :=
  if hn : n < t.length then
    let S := aux_decl_733 g t hn P.str P.aux_sym_9676 (P.hsq hn.le) (D.iso n hn.le)
      (D.iso (n + 1) (Nat.succ_le_of_lt hn)) (D.aux_sym_9987 n hn) (D.fld_176 n hn)
      (D.comp_fst n hn.le) (P.aux_sym_2022 hn.le)
    { next :=
        { X := S.total
          str := S.fld_3
          aux_sym_9676 := S.fld_617
          hsq := fun _ => S.fld_483
          aux_sym_2022 := fun _ => S.h_step_43762 }
      down := S.down
      aux_sym_5619 := S.aux_sym_4984
      aux_sym_3522 := fun _ => S.fld_2014
      hpb := fun _ => S.fld_293
      aux_sym_4296 := fun _ => S.fld_176.symm }
  else
    { next :=
        { X := t.auxDef_136 (n + 1)
          str := t.aux_sym_535 (n + 1) ≫ g
          aux_sym_9676 := 𝟙 (t.auxDef_136 (n + 1))
          hsq := fun hle => absurd (Nat.lt_of_succ_le hle) hn
          aux_sym_2022 := fun hle => absurd (Nat.lt_of_succ_le hle) hn }
      down := t.aux_sym_1013 n ≫ P.aux_sym_9676
      aux_sym_5619 := ⊤
      aux_sym_3522 := fun hlt => absurd hlt hn
      hpb := fun hlt => absurd hlt hn
      aux_sym_4296 := fun hlt => absurd hlt hn }

private def schemeDef_283 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) (D : SchemeComapStruct3 g t)
    (n : ℕ) : SchemeStruct6 g t D n :=
  Nat.rec (motive := fun m => SchemeStruct6 g t D m) (schemeDef_228 g t D)
    (fun m P => (schemeDef_186 g t D m P).next) n

private def schemeDef_117 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) (D : SchemeComapStruct3 g t)
    (n : ℕ) : Scheme.{u} :=
  (schemeDef_283 g t D n).X

private def schemeDef_149 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) (D : SchemeComapStruct3 g t)
    (n : ℕ) : schemeDef_117 g t D (n + 1) ⟶ schemeDef_117 g t D n :=
  (schemeDef_186 g t D n (schemeDef_283 g t D n)).down

private def schemeDef_87 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) (D : SchemeComapStruct3 g t) :
    ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (schemeDef_149 g t D)

private def schemeDef_116 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W) (D : SchemeComapStruct3 g t) :
    AuxStruct71 Y where
  length := t.length
  aux_sym_8097 := schemeDef_87 g t D
  isoZero := Iso.refl Y
  center := fun i => (schemeDef_186 g t D i (schemeDef_283 g t D i)).aux_sym_5619
  fld_1324 := fun i hi => by
    have aux_sym_5060 : (schemeDef_87 g t D).map (homOfLE (Nat.le_succ i)).op = schemeDef_149 g t D i :=
      Functor.ofOpSequence_map_homOfLE_succ (schemeDef_149 g t D) i
    rw [aux_sym_5060]
    exact (schemeDef_186 g t D i (schemeDef_283 g t D i)).aux_sym_3522 hi

private theorem exists_of_scheme_lem_2 {W Y : Scheme.{u}} (g : W ⟶ Y)
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W)
    (D : SchemeComapStruct3 g t) : ∃ s : AuxStruct71 Y, AuxNs1146 g t s := by
  refine ⟨schemeDef_116 g t D, rfl, fun i _ => (schemeDef_283 g t D i).aux_sym_9676, ?_, ?_, ?_⟩
  · show (schemeDef_283 g t D 0).aux_sym_9676 ≫ (schemeDef_116 g t D).isoZero.hom = t.isoZero.hom ≫ g
    have h0 : (schemeDef_283 g t D 0).aux_sym_9676 = t.aux_sym_535 0 ≫ g := rfl
    rw [h0, AuxStruct71.aux_eq_lem_621]
    exact Category.comp_id _
  · intro i hi
    have aux_sym_5060 : (schemeDef_116 g t D).aux_sym_1013 i = schemeDef_149 g t D i := by
      rw [AuxStruct71.aux_eq_lem_9810, AuxStruct71.aux_eq_lem_11837]
      exact Functor.ofOpSequence_map_homOfLE_succ (schemeDef_149 g t D) i
    rw [aux_sym_5060]
    exact (schemeDef_186 g t D i (schemeDef_283 g t D i)).hpb hi
  · intro i hi
    exact (schemeDef_186 g t D i (schemeDef_283 g t D i)).aux_sym_4296 hi

theorem exists_of_scheme_lem_4 {W Y : Scheme.{u}}
    (g : W ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : AuxStruct71 W)
    (h : (t.schemeComapDef_4 (pullback.fst g g)).AuxNs202 (t.schemeComapDef_4 (pullback.snd g g))) :
    ∃ s : AuxStruct71 Y, AuxNs1146 g t s := by
  obtain ⟨-, e, aux_sym_6647, aux_sym_5024, aux_sym_4296⟩ := h
  have aux_sym_2101 : (t.schemeComapDef_4 (pullback.fst g g)).length = t.length :=
    t.eq_of_scheme_lem_229 (pullback.fst g g)
  refine exists_of_scheme_lem_2 g t
    { iso := fun i hi => e i (by rw [aux_sym_2101]; exact hi)
      comp_fst := ?_
      fld_176 := ?_
      aux_sym_9987 := ?_ }
  · intro i hi
    have key := AuxStruct71.le_of_scheme_lem_21 (t.schemeComapDef_4 (pullback.fst g g))
      (t.schemeComapDef_4 (pullback.snd g g)) _ e aux_sym_5024 aux_sym_6647 i (by rw [aux_sym_2101]; exact hi)
    rw [eq_of_scheme_lem_413, eq_of_scheme_lem_413] at key
    exact key
  · intro i hi
    have key := aux_sym_4296 i (by rw [aux_sym_2101]; exact hi)
    rw [AuxStruct71.comap_eq_of_scheme_lem_23, AuxStruct71.comap_eq_of_scheme_lem_23] at key
    exact key
  · intro i hi
    have key := aux_sym_5024 i (by rw [aux_sym_2101]; exact hi)
    rw [AuxStruct71.eq_of_scheme_lem_121, AuxStruct71.eq_of_scheme_lem_121] at key
    exact key

end AuxNs6572
