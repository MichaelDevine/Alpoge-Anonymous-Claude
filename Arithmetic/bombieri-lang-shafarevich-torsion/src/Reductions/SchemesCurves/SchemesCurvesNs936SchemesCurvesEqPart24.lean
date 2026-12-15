import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme46
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_926 {X X' : Scheme.{u}} (s : SchemesCurvesNs174 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeDef_66 φ).schemesCurvesDef_52 i = pullback.fst φ (s.schemesCurvesDef_52 i) := by
  induction i with
  | zero =>
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_120, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_560]
  | succ n ih =>
    have hb : (s.schemeDef_66 φ).schemesCurvesDef_78 n ≫ (s.schemeDef_66 φ).schemesCurvesDef_52 n
        = (s.schemeDef_66 φ).schemesCurvesDef_52 (n + 1) := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
      exact SchemesCurvesNs174.schemes_curves_eq_lem_1100 _ _
    rw [← hb, ih, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_252]
    exact SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_292 s φ _

theorem SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_242 {X X' : Scheme.{u}} (s : SchemesCurvesNs174 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeDef_66 φ).schemesCurvesDef_52 i
      = eqToHom (s.schemes_curves_eq_of_scheme_lem_948 φ i) ≫ pullback.fst φ (s.schemesCurvesDef_52 i) := by
  rw [schemes_curves_eq_of_scheme_lem_926]
  exact (Category.id_comp _).symm

structure SchemeStruct82 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SchemesCurvesNs174 W) where
  iso : ∀ i : ℕ, i ≤ t.length → (schemeSchemeDef_46 g t i ≅ schemeSchemeDef_20 g t i)
  comp_fst : ∀ (i : ℕ) (hi : i ≤ t.length),
    (iso i hi).hom ≫ pullback.fst (pullback.snd g g) (t.schemesCurvesDef_52 i)
      = pullback.fst (pullback.fst g g) (t.schemesCurvesDef_52 i)
  prop_fld_154 : ∀ (i : ℕ) (hi : i < t.length),
    ((t.center i).comap (pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 i))).comap
        (iso i hi.le).hom
      = (t.center i).comap (pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 i))
  abs_le_lem_2240 : ∀ (i : ℕ) (hi : i < t.length),
    (iso (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ t.schemeDef_2 (pullback.snd g g) (Nat.le_succ i)
      = t.schemeDef_2 (pullback.fst g g) (Nat.le_succ i) ≫ (iso i hi.le).hom

private structure SchemeStruct40 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SchemesCurvesNs174 W)
    (D : SchemeStruct82 g t) (n : ℕ) where
  X : Scheme.{u}
  str : X ⟶ Y
  artinGaloisDef_1432 : t.IsAbsEqPred4 n ⟶ X
  hsq : n ≤ t.length → IsPullback artinGaloisDef_1432 (t.schemesCurvesDef_52 n) str g
  val_fld_1074 : ∀ hn : n ≤ t.length,
    (D.iso n hn).hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n) ≫ artinGaloisDef_1432
      = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n) ≫ artinGaloisDef_1432

private structure SchemeStruct20 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SchemesCurvesNs174 W)
    (D : SchemeStruct82 g t) (n : ℕ) (P : SchemeStruct40 g t D n) where
  next : SchemeStruct40 g t D (n + 1)
  down : next.X ⟶ P.X
  cen : P.X.IdealSheafData
  val_fld_2040 : n < t.length → SchemesCurvesNs742 down cen
  hpb : n < t.length → IsPullback next.artinGaloisDef_1432 (t.schemesCurvesDef_78 n) down P.artinGaloisDef_1432
  prop_fld_860 : n < t.length → t.center n = cen.comap P.artinGaloisDef_1432

private def schemeDef_234 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SchemesCurvesNs174 W)
    (D : SchemeStruct82 g t) : SchemeStruct40 g t D 0 where
  X := Y
  str := 𝟙 Y
  artinGaloisDef_1432 := t.schemesCurvesDef_52 0 ≫ g
  hsq := fun _ => (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  val_fld_1074 := fun h0 => by
    have c1 : pullback.fst (pullback.fst g g) (t.schemesCurvesDef_52 0) ≫ pullback.fst g g
        = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 0) ≫ t.schemesCurvesDef_52 0 := pullback.condition
    have c2 : pullback.fst (pullback.snd g g) (t.schemesCurvesDef_52 0) ≫ pullback.snd g g
        = pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 0) ≫ t.schemesCurvesDef_52 0 := pullback.condition
    have matrix_linear_eq_lem_12938 : pullback.fst g g ≫ g = pullback.snd g g ≫ g := pullback.condition
    have hf := D.comp_fst 0 h0
    calc (D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 0) ≫
          (t.schemesCurvesDef_52 0 ≫ g)
        = ((D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 0) ≫
            t.schemesCurvesDef_52 0) ≫ g := by
          simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst g g) (t.schemesCurvesDef_52 0) ≫ pullback.snd g g) ≫ g := by
          rw [← c2, ← Category.assoc, hf]
      _ = (pullback.fst (pullback.fst g g) (t.schemesCurvesDef_52 0) ≫ pullback.fst g g) ≫ g := by
          rw [Category.assoc, Category.assoc, matrix_linear_eq_lem_12938]
      _ = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 0) ≫ (t.schemesCurvesDef_52 0 ≫ g) := by
          rw [c1, Category.assoc]

private def schemeDef_174 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) (D : SchemeStruct82 g t)
    (n : ℕ) (P : SchemeStruct40 g t D n) : SchemeStruct20 g t D n P :=
  if hn : n < t.length then
    let S := sum_exists_lem_172 g t hn P.str P.artinGaloisDef_1432 (P.hsq hn.le) (D.iso n hn.le)
      (D.iso (n + 1) (Nat.succ_le_of_lt hn)) (D.abs_le_lem_2240 n hn) (D.prop_fld_154 n hn)
      (D.comp_fst n hn.le) (P.val_fld_1074 hn.le)
    { next :=
        { X := S.total
          str := S.val_fld_16
          artinGaloisDef_1432 := S.val_fld_1346
          hsq := fun _ => S.val_fld_1048
          val_fld_1074 := fun _ => S.val_fld_5330 }
      down := S.down
      cen := S.idealSchemeDef_50
      val_fld_2040 := fun _ => S.val_fld_4588
      hpb := fun _ => S.val_fld_634
      prop_fld_860 := fun _ => S.prop_fld_154.symm }
  else
    { next :=
        { X := t.IsAbsEqPred4 (n + 1)
          str := t.schemesCurvesDef_52 (n + 1) ≫ g
          artinGaloisDef_1432 := 𝟙 (t.IsAbsEqPred4 (n + 1))
          hsq := fun hle => absurd (Nat.lt_of_succ_le hle) hn
          val_fld_1074 := fun hle => absurd (Nat.lt_of_succ_le hle) hn }
      down := t.schemesCurvesDef_78 n ≫ P.artinGaloisDef_1432
      cen := ⊤
      val_fld_2040 := fun hlt => absurd hlt hn
      hpb := fun hlt => absurd hlt hn
      prop_fld_860 := fun hlt => absurd hlt hn }

private def schemeDef_280 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) (D : SchemeStruct82 g t)
    (n : ℕ) : SchemeStruct40 g t D n :=
  Nat.rec (motive := fun m => SchemeStruct40 g t D m) (schemeDef_234 g t D)
    (fun m P => (schemeDef_174 g t D m P).next) n

private def schemeSchemeDef_24 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) (D : SchemeStruct82 g t)
    (n : ℕ) : Scheme.{u} :=
  (schemeDef_280 g t D n).X

private def schemeDef_132 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) (D : SchemeStruct82 g t)
    (n : ℕ) : schemeSchemeDef_24 g t D (n + 1) ⟶ schemeSchemeDef_24 g t D n :=
  (schemeDef_174 g t D n (schemeDef_280 g t D n)).down

private def schemeSchemeDef_14 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) (D : SchemeStruct82 g t) :
    ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (schemeDef_132 g t D)

private def schemeDef_108 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) (D : SchemeStruct82 g t) :
    SchemesCurvesNs174 Y where
  length := t.length
  tower := schemeSchemeDef_14 g t D
  isoZero := Iso.refl Y
  center := fun i => (schemeDef_174 g t D i (schemeDef_280 g t D i)).cen
  prop_fld_1030 := fun i hi => by
    have mvpoly_poly_coeff_eq_lem_106 : (schemeSchemeDef_14 g t D).map (homOfLE (Nat.le_succ i)).op = schemeDef_132 g t D i :=
      Functor.ofOpSequence_map_homOfLE_succ (schemeDef_132 g t D) i
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact (schemeDef_174 g t D i (schemeDef_280 g t D i)).val_fld_2040 hi

private theorem schemes_curves_prop_of_scheme_lem_208 {W Y : Scheme.{u}} (g : W ⟶ Y)
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W)
    (D : SchemeStruct82 g t) : ∃ s : SchemesCurvesNs174 Y, SchemesCurvesNs138 g t s := by
  refine ⟨schemeDef_108 g t D, rfl, fun i _ => (schemeDef_280 g t D i).artinGaloisDef_1432, ?_, ?_, ?_⟩
  · show (schemeDef_280 g t D 0).artinGaloisDef_1432 ≫ (schemeDef_108 g t D).isoZero.hom = t.isoZero.hom ≫ g
    have h0 : (schemeDef_280 g t D 0).artinGaloisDef_1432 = t.schemesCurvesDef_52 0 ≫ g := rfl
    rw [h0, SchemesCurvesNs174.schemes_curves_eq_lem_120]
    exact Category.comp_id _
  · intro i hi
    have mvpoly_poly_coeff_eq_lem_106 : (schemeDef_108 g t D).schemesCurvesDef_78 i = schemeDef_132 g t D i := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434, SchemesCurvesNs174.schemes_curves_eq_lem_2892]
      exact Functor.ofOpSequence_map_homOfLE_succ (schemeDef_132 g t D) i
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact (schemeDef_174 g t D i (schemeDef_280 g t D i)).hpb hi
  · intro i hi
    exact (schemeDef_174 g t D i (schemeDef_280 g t D i)).prop_fld_860 hi

theorem schemes_curves_prop_of_scheme_lem_440 {W Y : Scheme.{u}}
    (g : W ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W)
    (h : (t.schemeDef_66 (pullback.fst g g)).SchemesCurvesNs26 (t.schemeDef_66 (pullback.snd g g))) :
    ∃ s : SchemesCurvesNs174 Y, SchemesCurvesNs138 g t s := by
  obtain ⟨-, e, witt_subspace_eq_zero_lem_174, core_arithmetic_exists_lem_630, prop_fld_860⟩ := h
  have combinatorics_graph_ne_zero_lem_98 : (t.schemeDef_66 (pullback.fst g g)).length = t.length :=
    t.schemes_curves_eq_of_scheme_lem_500 (pullback.fst g g)
  refine schemes_curves_prop_of_scheme_lem_208 g t
    { iso := fun i hi => e i (by rw [combinatorics_graph_ne_zero_lem_98]; exact hi)
      comp_fst := ?_
      prop_fld_154 := ?_
      abs_le_lem_2240 := ?_ }
  · intro i hi
    have key := SchemesCurvesNs174.schemes_curves_le_of_scheme_lem_30 (t.schemeDef_66 (pullback.fst g g))
      (t.schemeDef_66 (pullback.snd g g)) _ e core_arithmetic_exists_lem_630 witt_subspace_eq_zero_lem_174 i (by rw [combinatorics_graph_ne_zero_lem_98]; exact hi)
    rw [schemes_curves_eq_of_scheme_lem_926, schemes_curves_eq_of_scheme_lem_926] at key
    exact key
  · intro i hi
    have key := prop_fld_860 i (by rw [combinatorics_graph_ne_zero_lem_98]; exact hi)
    rw [SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_528, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_528] at key
    exact key
  · intro i hi
    have key := core_arithmetic_exists_lem_630 i (by rw [combinatorics_graph_ne_zero_lem_98]; exact hi)
    rw [SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_252, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_252] at key
    exact key

end SchemesCurvesNs936
