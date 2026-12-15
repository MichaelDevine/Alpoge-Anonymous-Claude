import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

abbrev schemeSchemeDef_46 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SchemesCurvesNs174 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.fst g g) (t.schemesCurvesDef_52 i)

abbrev schemeSchemeDef_20 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SchemesCurvesNs174 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.snd g g) (t.schemesCurvesDef_52 i)

private theorem schemes_curves_prop_of_scheme_lem_780 {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {h : C ⟶ D} (H : IsPullback p q f h) [AlgebraicGeometry.Flat h] :
    AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) H.flip inferInstance

private theorem schemes_curves_prop_of_scheme_lem_356 {P P' A B C : Scheme.{u}} {pf : P' ⟶ A} {mvpolyPolyIdealDef_138 : P' ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (H : IsPullback pf mvpolyPolyIdealDef_138 f g) (e : P ≅ P') :
    IsPullback (e.hom ≫ pf) (e.hom ≫ mvpolyPolyIdealDef_138) f g := by
  have E : IsPullback e.hom (e.hom ≫ mvpolyPolyIdealDef_138) mvpolyPolyIdealDef_138 (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := E.paste_horiz H
  rwa [Category.id_comp] at h

theorem schemes_curves_prop_of_scheme_lem_334 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) (n : ℕ) {X : Scheme.{u}} (π : X ⟶ Y)
    (γ : t.IsAbsEqPred4 n ⟶ X) [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.QuasiCompact γ]
    (hsq : IsPullback γ (t.schemesCurvesDef_52 n) π g)
    (e : schemeSchemeDef_46 g t n ≅ schemeSchemeDef_20 g t n)
    (h_exists_hyp_110 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.schemesCurvesDef_52 n)
      = pullback.fst (pullback.fst g g) (t.schemesCurvesDef_52 n))
    (h_step_hyp_37024 : e.hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n) ≫ γ) :
    ((t.center n).map γ).comap γ = t.center n := by
  have h_step_hyp_3208 : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n))
      (pullback.fst (pullback.fst g g) (t.schemesCurvesDef_52 n)) (t.schemesCurvesDef_52 n) (pullback.snd g g) := by
    have h := schemes_curves_prop_of_scheme_lem_356
      (IsPullback.of_hasPullback (pullback.snd g g) (t.schemesCurvesDef_52 n)).flip e
    rwa [hbase] at h
  have ContainsSpecialLinear := h_step_hyp_3208.paste_vert (IsPullback.of_hasPullback g g).flip
  have h_diff_on_diff_eventually_hyp : pullback.fst (pullback.fst g g) (t.schemesCurvesDef_52 n) ≫ pullback.fst g g
      = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n) ≫ t.schemesCurvesDef_52 n := pullback.condition
  rw [h_diff_on_diff_eventually_hyp, ← hsq.w] at ContainsSpecialLinear
  have comm : (e.hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n)) ≫ γ
      = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n) ≫ γ := by
    rw [Category.assoc]
    exact h_step_hyp_37024
  have key : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n))
      (pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n)) γ γ :=
    IsPullback.of_bot ContainsSpecialLinear comm hsq
  refine schemes_curves_eq_of_ideal_scheme_lem_950 γ key (t.center n) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact h_exists_hyp_110

theorem schemes_curves_eq_of_scheme_lem_688 {W X : Scheme.{u}} {t : SchemesCurvesNs174 W} {n : ℕ}
    (hn : n < t.length) {γ : t.IsAbsEqPred4 n ⟶ X} (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    ∃ q : t.IsAbsEqPred4 (n + 1) ⟶ SchemesCurvesNs690 ((t.center n).map γ),
      q ≫ SchemesCurvesNs690.proj ((t.center n).map γ) = t.schemesCurvesDef_78 n ≫ γ ∧
        IsPullback q (t.schemesCurvesDef_78 n) (SchemesCurvesNs690.proj ((t.center n).map γ)) γ := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  have h' : SchemesCurvesNs742 (t.schemesCurvesDef_78 n) (((t.center n).map γ).comap γ) := by
    rw [hc]
    exact t.schemes_curves_prop_lem_1402 n hn
  exact (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 ((t.center n).map γ)).schemes_curves_eq_of_ideal_scheme_lem_642 γ h'

def schemeDef_224 {W X : Scheme.{u}} {t : SchemesCurvesNs174 W} {n : ℕ}
    (hn : n < t.length) {γ : t.IsAbsEqPred4 n ⟶ X} (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    t.IsAbsEqPred4 (n + 1) ⟶ SchemesCurvesNs690 ((t.center n).map γ) :=
  (schemes_curves_eq_of_scheme_lem_688 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc).choose

theorem schemes_curves_eq_of_scheme_lem_922 {W X : Scheme.{u}} {t : SchemesCurvesNs174 W} {n : ℕ}
    (hn : n < t.length) {γ : t.IsAbsEqPred4 n ⟶ X} (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    schemeDef_224 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc ≫ SchemesCurvesNs690.proj ((t.center n).map γ) = t.schemesCurvesDef_78 n ≫ γ :=
  (schemes_curves_eq_of_scheme_lem_688 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc).choose_spec.1

theorem schemes_curves_prop_of_scheme_lem_694 {W X : Scheme.{u}} {t : SchemesCurvesNs174 W} {n : ℕ}
    (hn : n < t.length) {γ : t.IsAbsEqPred4 n ⟶ X} (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    IsPullback (schemeDef_224 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc) (t.schemesCurvesDef_78 n)
      (SchemesCurvesNs690.proj ((t.center n).map γ)) γ :=
  (schemes_curves_eq_of_scheme_lem_688 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc).choose_spec.2

theorem schemes_curves_prop_of_scheme_lem_22 {W Y X : Scheme.{u}} (g : W ⟶ Y) (t : SchemesCurvesNs174 W)
    {n : ℕ} (hn : n < t.length) (π : X ⟶ Y) {γ : t.IsAbsEqPred4 n ⟶ X}
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat γ) (hc : ((t.center n).map γ).comap γ = t.center n)
    (hsq : IsPullback γ (t.schemesCurvesDef_52 n) π g) :
    IsPullback (schemeDef_224 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc) (t.schemesCurvesDef_52 (n + 1))
      (SchemesCurvesNs690.proj ((t.center n).map γ) ≫ π) g := by
  have h := (schemes_curves_prop_of_scheme_lem_694 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc).paste_vert hsq
  rwa [← t.schemes_curves_eq_lem_3602 n] at h

theorem schemes_curves_prop_of_scheme_lem_666 {W Y X : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) {n : ℕ} (hn : n < t.length) (π : X ⟶ Y)
    {γ : t.IsAbsEqPred4 n ⟶ X} (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n)
    (h_step_hyp_35172 : IsPullback γ (t.schemesCurvesDef_52 n) π g)
    (e : schemeSchemeDef_46 g t n ≅ schemeSchemeDef_20 g t n)
    (e' : schemeSchemeDef_46 g t (n + 1) ≅ schemeSchemeDef_20 g t (n + 1))
    (hee : e'.hom ≫ t.schemeDef_2 (pullback.snd g g) (Nat.le_succ n)
      = t.schemeDef_2 (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (h_step_hyp_37024 : e.hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n) ≫ γ) :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 (n + 1)) ≫ schemeDef_224 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc
      = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 (n + 1)) ≫ schemeDef_224 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  have hfst : AlgebraicGeometry.Flat (pullback.fst g g) :=
    schemes_curves_prop_of_scheme_lem_780 (IsPullback.of_hasPullback g g)
  have hdc : AlgebraicGeometry.Flat (schemeDef_224 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc) :=
    schemes_curves_prop_of_scheme_lem_780 (schemes_curves_prop_of_scheme_lem_694 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc)
  have h_step_hyp_30510 : pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 (n + 1)) ≫ t.schemesCurvesDef_78 n
      = t.schemeDef_2 (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n) :=
    (t.schemes_curves_eq_of_scheme_lem_4 (pullback.fst g g) (Nat.le_succ n)).symm
  have h_step_hyp_61472 : pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 (n + 1)) ≫ t.schemesCurvesDef_78 n
      = t.schemeDef_2 (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n) :=
    (t.schemes_curves_eq_of_scheme_lem_4 (pullback.snd g g) (Nat.le_succ n)).symm
  have h_step_hyp_5390 : pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 (n + 1)) ≫ t.schemesCurvesDef_78 n ≫ γ
      = t.schemeDef_2 (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, h_step_hyp_30510]
  have h_step_hyp_46862 : pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 (n + 1)) ≫ t.schemesCurvesDef_78 n ≫ γ
      = t.schemeDef_2 (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, h_step_hyp_61472]
  have hk : SchemesCurvesNs714 (((t.center n).map γ).comap
      (pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 (n + 1)) ≫
        schemeDef_224 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc ≫ SchemesCurvesNs690.proj ((t.center n).map γ))) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact SchemesCurvesNs714.schemes_curves_prop_of_ideal_scheme_lem_542
      (SchemesCurvesNs714.schemes_curves_prop_of_ideal_scheme_lem_542 (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 ((t.center n).map γ)).1
        (schemeDef_224 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc)) _
  refine SchemesCurvesNs742.inj_eq_of_mvpoly_poly_lem (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 ((t.center n).map γ)) hk ?_ ?_
  · simp only [Category.assoc]
    rw [schemes_curves_eq_of_scheme_lem_922 hn matrix_linear_exists_of_mvpoly_poly_lem_80 hc, h_step_hyp_46862, h_step_hyp_5390, ← Category.assoc, hee,
      Category.assoc, h_step_hyp_37024]
  · rw [Category.assoc]

structure SchemeStruct22 {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SchemesCurvesNs174 W) (n : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.IsAbsEqPred4 n ⟶ X)
    (e' : schemeSchemeDef_46 g t (n + 1) ≅ schemeSchemeDef_20 g t (n + 1)) where
  total : Scheme.{u}
  val_fld_16 : total ⟶ Y
  down : total ⟶ X
  idealSchemeDef_50 : X.IdealSheafData
  val_fld_1346 : t.IsAbsEqPred4 (n + 1) ⟶ total
  prop_fld_154 : idealSchemeDef_50.comap γ = t.center n
  val_fld_4588 : SchemesCurvesNs742 down idealSchemeDef_50
  det_ne_zero_of_matrix_lem_30 : val_fld_1346 ≫ down = t.schemesCurvesDef_78 n ≫ γ
  val_fld_634 : IsPullback val_fld_1346 (t.schemesCurvesDef_78 n) down γ
  val_fld_1048 : IsPullback val_fld_1346 (t.schemesCurvesDef_52 (n + 1)) val_fld_16 g
  val_fld_5330 :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 (n + 1)) ≫ val_fld_1346
      = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 (n + 1)) ≫ val_fld_1346
  h_step_hyp_21852 : val_fld_16 = down ≫ π

def sum_exists_lem_172 {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SchemesCurvesNs174 W) {n : ℕ} (hn : n < t.length)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.IsAbsEqPred4 n ⟶ X)
    (hsq : IsPullback γ (t.schemesCurvesDef_52 n) π g)
    (e : schemeSchemeDef_46 g t n ≅ schemeSchemeDef_20 g t n)
    (e' : schemeSchemeDef_46 g t (n + 1) ≅ schemeSchemeDef_20 g t (n + 1))
    (hee : e'.hom ≫ t.schemeDef_2 (pullback.snd g g) (Nat.le_succ n)
      = t.schemeDef_2 (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (h_exists_hyp_110 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.schemesCurvesDef_52 n)
      = pullback.fst (pullback.fst g g) (t.schemesCurvesDef_52 n))
    (h_step_hyp_37024 : e.hom ≫ pullback.snd (pullback.snd g g) (t.schemesCurvesDef_52 n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.schemesCurvesDef_52 n) ≫ γ) :
    SchemeStruct22 g t n π γ e' :=
  haveI hfl : AlgebraicGeometry.Flat γ := schemes_curves_prop_of_scheme_lem_780 hsq
  haveI h_step_hyp_582 : AlgebraicGeometry.QuasiCompact γ := schemes_curves_prop_of_scheme_lem_746 hsq.flip
  have hc : ((t.center n).map γ).comap γ = t.center n :=
    schemes_curves_prop_of_scheme_lem_334 g t n π γ hsq e h_exists_hyp_110 hbase h_step_hyp_37024
  { total := SchemesCurvesNs690 ((t.center n).map γ)
    val_fld_16 := SchemesCurvesNs690.proj ((t.center n).map γ) ≫ π
    down := SchemesCurvesNs690.proj ((t.center n).map γ)
    idealSchemeDef_50 := (t.center n).map γ
    val_fld_1346 := schemeDef_224 hn hfl hc
    prop_fld_154 := hc
    val_fld_4588 := SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 ((t.center n).map γ)
    det_ne_zero_of_matrix_lem_30 := schemes_curves_eq_of_scheme_lem_922 hn hfl hc
    val_fld_634 := schemes_curves_prop_of_scheme_lem_694 hn hfl hc
    val_fld_1048 := schemes_curves_prop_of_scheme_lem_22 g t hn π hfl hc hsq
    val_fld_5330 := schemes_curves_prop_of_scheme_lem_666 g t hn π hfl hc hsq e e' hee h_step_hyp_37024
    h_step_hyp_21852 := rfl }

end SchemesCurvesNs936
