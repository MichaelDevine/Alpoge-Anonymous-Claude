import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart51
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart27
import Reductions.SchemesCurves.SchemesCurvesNs936Surj26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq106
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart86
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs886

def schemesCurvesDef_486 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (SchemesCurvesNs346.schemesCurvesDef_4 T).base →+* L := f

def schemesCurvesDef_734 (A : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : A.CoreArithmeticModelNs) (L : Type u) [Field L]
    (f : A.base →+* L) : (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base →+* L := f

theorem schemes_curves_eq_lem_2110 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 = SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52 :=
  SchemesCurvesNs504.schemes_curves_eq_lem_124 T core_arithmetic_eq_lem_15176

theorem surj_prop_lem_54 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) :
    AlgebraicGeometry.Surjective (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
    (CategoryTheory.IsPullback.of_hasPullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)).flip
    (SchemesCurvesNs936.val_fld_3386 T.base L f)

theorem schemes_curves_eq_lem_312 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L]
    (f : T.base →+* L)
    (h_step_hyp_30152 : ∀ y : ↥(T.injDef L f).scheme,
      idealIdealDef_62 (T.injDef L f).ideal y
        = idealIdealDef_62 T.ideal ((pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) y))
    (hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    IsIdealAbsIdealIffPred2 (T.injDef L f).ideal T.mult = (∅ : Set ↥(T.injDef L f).scheme) := by
  apply Set.subset_empty_iff.mp
  intro y hy
  have h1 := (schemes_curves_iff_of_ideal_lem_38 (T.injDef L f).ideal T.mult y).1 hy
  rw [h_step_hyp_30152 y] at h1
  have h2 : (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) y ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult :=
    (schemes_curves_iff_of_ideal_lem_38 T.ideal T.mult _).2 h1
  rw [hemp] at h2
  simp at h2

def IsSchemesCurvesEqPred48 : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.CoreArithmeticModelNs → (T.injDef L f).CoreArithmeticModelNs

def IsSchemesCurvesEqPred304 : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.CoreArithmeticModelNs → ∀ y : ↥(T.injDef L f).scheme,
      idealIdealDef_62 (T.injDef L f).ideal y
        = idealIdealDef_62 T.ideal ((pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) y)

def IsIdealEqPred20 : Prop :=
  ∀ (S : SchemesCurvesNs932.{u}) (L : Type u) [Field L] [CharZero L] (f : S.base →+* L),
    S.CoreArithmeticModelNs → (S.injDef L f).CoreArithmeticModelNs →
    ∀ H : S.scheme.IdealSheafData,
      (∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
        SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H) →
      SchemesCurvesNs108 S.schemesCurvesDef_52 [H] →
      ((∀ [AlgebraicGeometry.LocallyOfFiniteType (S.injDef L f).schemesCurvesDef_52],
          SchemesCurvesNs646 (S.injDef L f).base (S.injDef L f).schemesCurvesDef_52
            (S.injDef L f).ideal (S.injDef L f).mult
            (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)))) ∧
        SchemesCurvesNs108 (S.injDef L f).schemesCurvesDef_52
          [H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))])

private theorem schemes_curves_eq_of_scheme_lem_782 {X Y Z W V : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ W) (b : Y ⟶ Z) (c : Z ⟶ W) (r : X ⟶ V) (s : V ⟶ W)
    (hq : q = b ≫ c) (h : p ≫ q = r ≫ s) :
    (p ≫ b) ≫ c = r ≫ s := by
  rw [Category.assoc, ← hq]
  exact h

theorem schemes_curves_eq_lem_616 (A : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : A.CoreArithmeticModelNs) (L : Type u) [Field L]
    (f : A.base →+* L) :
    (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
        ≫ SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176) ≫ A.schemesCurvesDef_52
      = pullback.snd (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
        ≫ schemesCurvesDef_646 A.base L f :=
  schemes_curves_eq_of_scheme_lem_782
    (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)))
    (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
    (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176)
    A.schemesCurvesDef_52
    (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)))
    (schemesCurvesDef_646 A.base L f)
    (schemes_curves_eq_lem_2110 A core_arithmetic_eq_lem_15176)
    pullback.condition

def schemesCurvesDef_732 (A : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : A.CoreArithmeticModelNs) (L : Type u) [Field L]
    (f : A.base →+* L) :
    ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).scheme ⟶
      (A.injDef L f).scheme :=
  pullback.lift
    (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
        (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
      ≫ SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176)
    (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)))
    (schemes_curves_eq_lem_616 A core_arithmetic_eq_lem_15176 L f)

abbrev schemeDef_136 (A : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : A.CoreArithmeticModelNs) (L : Type u) [Field L]
    (f : A.base →+* L) (hv' : (A.injDef L f).CoreArithmeticModelNs) : Scheme.{u} :=
  pullback (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)

private theorem schemes_curves_iff_lem_128 (p : Prop) (i : Decidable p) :
    (@decide p i = true) ↔ p := by
  cases i with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hp => absurd hp h⟩

private theorem schemes_curves_iff_lem_54 (p : Prop) (i : Decidable p) :
    ((!(@decide p i)) = true) ↔ ¬ p := by
  cases i with
  | isTrue h => exact ⟨fun hb => Bool.noConfusion hb, fun hn => absurd h hn⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_1004 {X : Scheme.{u}}
    {q : X.IdealSheafData → Bool} (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (E : List X.IdealSheafData) :
    SchemesCurvesNs932.idealSchemeIdealDef E = List.filter q E := by
  unfold SchemesCurvesNs932.idealSchemeIdealDef
  refine congrArg (fun r => List.filter r E) (funext fun D => ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [hq D]
  exact schemes_curves_iff_lem_54 _ _

private theorem schemes_curves_eq_of_ideal_scheme_lem_636 {X Y : Scheme.{u}} (g : X ⟶ Y)
    (p : Y.IdealSheafData → Bool) (q : X.IdealSheafData → Bool)
    (hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D) (E : List Y.IdealSheafData) :
    List.filter q (List.map (fun D => D.comap g) E)
      = List.map (fun D => D.comap g) (List.filter p E) := by
  induction E with
  | nil => simp
  | cons D E ih =>
      cases hD : p D
      · simp [hpq D, hD, ih]
      · simp [hpq D, hD, ih]

private theorem schemes_curves_eq_of_ideal_surj_lem_8 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.Surjective g]
    {p : Y.IdealSheafData → Bool} {q : X.IdealSheafData → Bool}
    {E : List Y.IdealSheafData} {E' : List X.IdealSheafData}
    (hp : ∀ D : Y.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (h_step_hyp_336 : SchemesCurvesNs932.idealSchemeIdealDef (List.map (fun D => D.comap g) E)
      = SchemesCurvesNs932.idealSchemeIdealDef E') :
    List.filter q E' = List.map (fun D => D.comap g) (List.filter p E) := by
  have hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D := by
    intro D
    refine Bool.eq_iff_iff.mpr ?_
    rw [hq, hp]
    exact schemes_curves_iff_of_ideal_surj_lem g D
  have h1 : List.filter q (List.map (fun D => D.comap g) E) = List.filter q E' := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_1004 hq (List.map (fun D => D.comap g) E),
      ← schemes_curves_eq_of_ideal_scheme_lem_1004 hq E']
    exact h_step_hyp_336
  rw [← h1]
  exact schemes_curves_eq_of_ideal_scheme_lem_636 g p q hpq E

theorem schemes_curves_eq_of_ideal_lem_496 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) (E' : List (T.injDef L f).scheme.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E') :
    SchemesCurvesNs346.schemesCurvesDef_4 ((T.injDef L f).idealDef_138 E')
      = (SchemesCurvesNs346.schemesCurvesDef_4 T).injDef L (schemesCurvesDef_486 T L f) := by
  have hsurj : AlgebraicGeometry.Surjective
      (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) :=
    surj_prop_lem_54 T L f
  have hb : (SchemesCurvesNs346.schemesCurvesDef_4 ((T.injDef L f).idealDef_138 E')).boundary
      = List.map (fun D => D.comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
          (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary := by
    rw [SchemesCurvesNs346.schemes_curves_ne_lem_8, SchemesCurvesNs346.schemes_curves_ne_lem_8,
      SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_486]
    refine schemes_curves_eq_of_ideal_surj_lem_8
      (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) ?_ ?_ ?_
    · intro _
      exact schemes_curves_iff_lem_128 _ _
    · intro _
      exact schemes_curves_iff_lem_128 _ _
    · have h := (SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 ((T.injDef L f).boundary) E').mp hE
      rw [SchemesCurvesNs932.schemes_curves_eq_lem_1090] at h
      exact h
  exact congrArg (fun E : List (T.injDef L f).scheme.IdealSheafData =>
    (T.injDef L f).idealDef_138 E) hb

private theorem schemes_curves_eq_of_ideal_scheme_lem_580 {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (I : X.IdealSheafData) : ((I.comap p).comap c).comap q = I.comap (q ≫ c ≫ p) := by
  simp [Scheme.IdealSheafData.comap_comp]

private theorem schemes_curves_eq_of_ideal_scheme_lem_202 {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (E : List X.IdealSheafData) :
    List.map (fun D => D.comap q)
        (List.map (fun D => D.comap c) (List.map (fun D => D.comap p) E))
      = List.map (fun D => D.comap (q ≫ c ≫ p)) E := by
  induction E with
  | nil => rfl
  | cons D artinGaloisDef_162 ih => simp only [List.map_cons, schemes_curves_eq_of_ideal_scheme_lem_580, ih]

private theorem schemes_curves_eq_of_ideal_scheme_lem_204 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (I : X.IdealSheafData) (I₁ : S₁.IdealSheafData) (I₂ : S₂.IdealSheafData)
    (h₁ : I₁ = (I.comap p₁).comap c₁) (h₂ : I₂ = (I.comap p₂).comap c₂)
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    I₁.comap q₁ = I₂.comap q₂ := by
  subst h₁
  subst h₂
  rw [schemes_curves_eq_of_ideal_scheme_lem_580, schemes_curves_eq_of_ideal_scheme_lem_580, hk]

private theorem schemes_curves_eq_of_ideal_scheme_lem_292 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (E : List X.IdealSheafData) (E₁ : List S₁.IdealSheafData) (E₂ : List S₂.IdealSheafData)
    (h₁ : E₁ = List.map (fun D => D.comap c₁) (List.map (fun D => D.comap p₁) E))
    (h₂ : E₂ = List.map (fun D => D.comap c₂) (List.map (fun D => D.comap p₂) E))
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    List.map (fun D => D.comap q₁) E₁ = List.map (fun D => D.comap q₂) E₂ := by
  subst h₁
  subst h₂
  rw [schemes_curves_eq_of_ideal_scheme_lem_202, schemes_curves_eq_of_ideal_scheme_lem_202, hk]

private theorem schemes_curves_eq_of_scheme_lem_1034 {Q S₁ S₂ Y W : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y) (c₂ : S₂ ⟶ Y) (sY : Y ⟶ W)
    (s₁ : S₁ ⟶ W) (s₂ : S₂ ⟶ W)
    (h₁ : s₁ = c₁ ≫ sY) (h₂ : c₂ ≫ sY = s₂) (hpc : q₁ ≫ c₁ = q₂ ≫ c₂) :
    q₁ ≫ s₁ = q₂ ≫ s₂ := by
  subst h₁
  subst h₂
  rw [← Category.assoc, hpc, Category.assoc]

private theorem schemes_curves_eq_of_scheme_lem_438 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (cc : S₂ ⟶ Y₁)
    (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (hpc : q₁ ≫ c₁ = q₂ ≫ cc) (hcf : cc ≫ p₁ = c₂ ≫ p₂) :
    q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂ := by
  rw [← Category.assoc, hpc, Category.assoc, hcf]

private theorem schemes_curves_eq_of_ideal_scheme_lem_546 (k : Type u) [Field k] (Y : Scheme.{u})
    (q q' : Y ⟶ Spec (CommRingCat.of k)) (I I' : Y.IdealSheafData) (m : ℕ)
    (E E' : List Y.IdealSheafData) (hq : q = q') (hI : I = I') (hE : E = E') :
    SchemesCurvesNs932.mk k Y q I m E = SchemesCurvesNs932.mk k Y q' I' m E' := by
  subst hq
  subst hI
  subst hE
  rfl

theorem schemes_curves_prop_of_deriv_lem_2 (hderiv : SchemeStruct32.{u})
    (A : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : A.CoreArithmeticModelNs) (L : Type u) [Field L] [CharZero L]
    (f : A.base →+* L) (hv' : (A.injDef L f).CoreArithmeticModelNs) :
    (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').schemeDef_36
        (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv')
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
          ≫ (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').schemesCurvesDef_52)
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      = ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).schemeDef_36
        (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv')
        (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
          ≫ ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L
              (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).schemesCurvesDef_52)
        (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)) := by
  have hcf : schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f ≫ pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)
      = pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
        ≫ SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176 := by
    unfold schemesCurvesDef_732
    exact pullback.lift_fst _ _ _
  have hcs : schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f ≫ (A.injDef L f).schemesCurvesDef_52
      = ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).schemesCurvesDef_52 := by
    simp only [SchemesCurvesNs932.schemes_curves_eq_lem_2878]
    unfold schemesCurvesDef_732
    exact pullback.lift_snd _ _ _
  have hT : SchemesCurvesNs504.IsIdealIdealLePred (A.injDef L f) hv'
      = (SchemesCurvesNs504.IsIdealIdealLePred A core_arithmetic_eq_lem_15176).comap
        (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)) := by
    have : CharZero A.base := core_arithmetic_eq_lem_15176.charZero
    have : AlgebraicGeometry.Smooth A.schemesCurvesDef_52 := core_arithmetic_eq_lem_15176.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType A.schemesCurvesDef_52 := core_arithmetic_eq_lem_15176.val_fld_6262
    have : AlgebraicGeometry.Smooth (pullback.snd A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)) :=
      hv'.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)) := hv'.val_fld_6262
    exact schemes_curves_prop_of_deriv_scheme_lem hderiv A.base L f A.schemesCurvesDef_52
      (pullback.snd A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f))
      (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f))
      (IsPullback.of_hasPullback A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)) A.ideal A.mult
  have h_eq_hyp_322 :
      pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
          ≫ SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv'
            ≫ pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)
        = pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
          ≫ pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
              (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
            ≫ SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176 :=
    schemes_curves_eq_of_scheme_lem_438 _ _ _ _ (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f) _ _ pullback.condition hcf
  have hI1 : (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').ideal
      = ((SchemesCurvesNs504.IsIdealIdealLePred A core_arithmetic_eq_lem_15176).comap
          (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f))).comap
        (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') := by
    rw [SchemesCurvesNs504.schemes_curves_eq_lem_2140, hT]
    exact rfl
  have hI2 : ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).ideal
      = ((SchemesCurvesNs504.IsIdealIdealLePred A core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176)).comap
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))) := by
    rw [SchemesCurvesNs932.schemes_curves_eq_lem_98, SchemesCurvesNs504.schemes_curves_eq_lem_2140]
    exact rfl
  have val_fld_2826 : (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').boundary
      = List.map (fun D => D.comap (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv'))
        (List.map (fun D => D.comap (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)))
          A.boundary) := by
    rw [SchemesCurvesNs504.schemes_curves_eq_lem_3782, SchemesCurvesNs932.schemes_curves_eq_lem_1090]
    exact rfl
  have val_fld_1674 : ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).boundary
      = List.map (fun D => D.comap
            (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
              (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))))
        (List.map (fun D => D.comap (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176)) A.boundary) := by
    rw [SchemesCurvesNs932.schemes_curves_eq_lem_1090, SchemesCurvesNs504.schemes_curves_eq_lem_3782]
    exact rfl
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 :
      pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
          ≫ (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').schemesCurvesDef_52
        = pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
          ≫ ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L
              (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).schemesCurvesDef_52 :=
    schemes_curves_eq_of_scheme_lem_1034 _ _ _ _ _ _ _
      (SchemesCurvesNs504.schemes_curves_eq_lem_124 (A.injDef L f) hv') hcs pullback.condition
  have core_arithmetic_eq_of_sum_lem_78 :
      (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').ideal.comap
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
        = ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).ideal.comap
          (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)) :=
    schemes_curves_eq_of_ideal_scheme_lem_204 _ _ _ _ _ _ _ _ _ hI1 hI2 h_eq_hyp_322
  have supp_coeff_le_of_mvpoly_poly_lem_80 :
      List.map
          (fun D => D.comap (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
          (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').boundary
        = List.map
          (fun D => D.comap (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
          ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).boundary :=
    schemes_curves_eq_of_ideal_scheme_lem_292 _ _ _ _ _ _ _ _ _ val_fld_2826 val_fld_1674 h_eq_hyp_322
  exact schemes_curves_eq_of_ideal_scheme_lem_546 L (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv') _ _ _ _
    (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').mult _ _ polynomial_rings_eq_of_mvpoly_poly_lem_560 core_arithmetic_eq_of_sum_lem_78 supp_coeff_le_of_mvpoly_poly_lem_80

private theorem schemes_curves_prop_of_scheme_lem_728 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Flat b) : AlgebraicGeometry.Flat fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip hb

private theorem surj_prop_of_scheme_lem_14 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Surjective b) : AlgebraicGeometry.Surjective fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq.flip hb

private theorem schemes_curves_prop_of_scheme_lem_602 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Smooth b) : AlgebraicGeometry.Smooth fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip hb

private theorem schemes_curves_prop_of_scheme_lem_750 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd h_step_hyp_38558 : W ⟶ Y}
    {a a' : X ⟶ Z} {b : Y ⟶ Z} (h : CategoryTheory.IsPullback fst snd a b)
    (hs : h_step_hyp_38558 = snd) (ha : a = a') : CategoryTheory.IsPullback fst h_step_hyp_38558 a' b := by
  subst hs
  subst ha
  exact h

private theorem schemes_curves_prop_lem_1400 (A : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : A.CoreArithmeticModelNs)
    (L : Type u) [Field L] (f : A.base →+* L) :
    CategoryTheory.IsPullback
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
        (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)))
      (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
      (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176)
      (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)) := by
  have hfst : schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f ≫ pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)
      = pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
        ≫ SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176 := pullback.lift_fst _ _ _
  have hsnd : schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f ≫ pullback.snd A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)
      = pullback.snd (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)) :=
    pullback.lift_snd _ _ _
  refine CategoryTheory.IsPullback.of_bot ?_ hfst.symm
    (CategoryTheory.IsPullback.of_hasPullback A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f))
  exact schemes_curves_prop_of_scheme_lem_750
    (CategoryTheory.IsPullback.of_hasPullback (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)))
    hsnd (schemes_curves_eq_lem_2110 A core_arithmetic_eq_lem_15176)

private theorem schemes_curves_prop_of_ideal_lem_260 (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (H : S.scheme.IdealSheafData) (h_step_hyp_59650 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H]) :
    (S.idealDef_138 [H]).CoreArithmeticModelNs :=
  ⟨hV.charZero, hV.val_fld_6262, hV.val_fld_2740, hV.one_le_mult,
    hV.quasiCompact, hV.smooth, h_step_hyp_59650⟩

private theorem schemes_curves_prop_of_surj_scheme_lem_12
    {MatrixLinearNs642 IsCoreArithmeticLePred434 h_step_hyp_53482 h_step_hyp_37390 h_step_hyp_27488 h_scheme_hyp_18 : Scheme.{u}}
    (hh : IsCoreArithmeticLePred434 ⟶ MatrixLinearNs642) (g : h_step_hyp_53482 ⟶ MatrixLinearNs642) (g' : h_step_hyp_37390 ⟶ IsCoreArithmeticLePred434) (p : h_step_hyp_27488 ⟶ IsCoreArithmeticLePred434) (polynomial_rings_eq_lem_1446 : h_step_hyp_27488 ⟶ h_step_hyp_53482)
    (q₁ : h_scheme_hyp_18 ⟶ h_step_hyp_37390) (q₂ : h_scheme_hyp_18 ⟶ h_step_hyp_27488)
    (hfh : AlgebraicGeometry.Flat hh) (hfq : AlgebraicGeometry.Flat q₁)
    (hfg' : AlgebraicGeometry.Flat g')
    (hsq : AlgebraicGeometry.Surjective q₁) (h_surj_hyp_10 : AlgebraicGeometry.Surjective g')
    (h_step_hyp_57098 : q₁ ≫ g' = q₂ ≫ p) (h_step_hyp_56404 : p ≫ hh = polynomial_rings_eq_lem_1446 ≫ g)
    (u : SchemesCurvesNs174 h_scheme_hyp_18) (artin_galois_le_lem_508 : SchemesCurvesNs174 h_step_hyp_37390) (h_step_hyp_61956 : SchemesCurvesNs174 h_step_hyp_27488) (coreArithmeticDef_2880 : SchemesCurvesNs174 h_step_hyp_53482)
    (dA : SchemesCurvesNs174 MatrixLinearNs642) (h_le_hyp_2858 : SchemesCurvesNs174 IsCoreArithmeticLePred434)
    (hX : SchemesCurvesNs138 q₁ u artin_galois_le_lem_508) (hY : SchemesCurvesNs138 q₂ u h_step_hyp_61956)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs138 polynomial_rings_eq_lem_1446 h_step_hyp_61956 coreArithmeticDef_2880)
    (h_sum_le_hyp_20 : SchemesCurvesNs138 g coreArithmeticDef_2880 dA) (h_step_hyp_38314 : SchemesCurvesNs138 g' artin_galois_le_lem_508 h_le_hyp_2858) :
    SchemesCurvesNs138 hh h_le_hyp_2858 dA := by
  have := hfh
  have := hfq
  have := hfg'
  have := hsq
  have := h_surj_hyp_10
  have hfc : AlgebraicGeometry.Flat (q₁ ≫ g') := inferInstance
  have mvpoly_poly_supp_mem_lem_114 : AlgebraicGeometry.Surjective (q₁ ≫ g') := inferInstance
  have MatrixLinearNs328 : SchemesCurvesNs138 (q₁ ≫ g') u h_le_hyp_2858 := hX.comp h_step_hyp_38314
  have M2 : SchemesCurvesNs138 (q₂ ≫ (polynomial_rings_eq_lem_1446 ≫ g)) u dA := hY.comp (IsConvexMeasureExistsPred82.comp h_sum_le_hyp_20)
  have hcomp : (q₁ ≫ g') ≫ hh = q₂ ≫ (polynomial_rings_eq_lem_1446 ≫ g) := by
    rw [h_step_hyp_57098, Category.assoc, h_step_hyp_56404]
  have h_step_hyp_26750 : SchemesCurvesNs138 ((q₁ ≫ g') ≫ hh) u dA := M2.schemes_curves_prop_of_scheme_lem_4 hcomp.symm
  have LinearRecurrenceNs110 : SchemesCurvesNs138 (q₁ ≫ g') u (dA.schemeDef_66 hh) := h_step_hyp_26750.schemes_curves_prop_of_scheme_lem_10
  have heqv : h_le_hyp_2858.SchemesCurvesNs26 (dA.schemeDef_66 hh) := MatrixLinearNs328.core_arithmetic_prop_lem_28 LinearRecurrenceNs110 (SchemesCurvesNs174.closed_scheme_lt_lem u)
  exact (schemes_curves_prop_of_scheme_lem_712 dA hh).schemes_curves_prop_of_scheme_lem_502 heqv.symm

private theorem schemes_curves_prop_of_deriv_lem_4
    (hderiv : SchemeStruct32.{u}) (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (ConvexMeasureNs1988 : ℕ → SchemesCurvesNs54.{u}) (IsAbsLtPred38 : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (ConvexMeasureNs1988 j) IsAbsLtPred38)
    (h_step_hyp_18206 : IsSchemesCurvesLePred16.{u} P)
    (h_step_hyp_39526 : IsSchemesCurvesEqPred48.{u}) (h_step_hyp_18464 : IsSchemesCurvesEqPred304.{u}) (h_step_hyp_27586 : IsIdealEqPred20.{u})
    (A : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : A.CoreArithmeticModelNs) (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))))
    (h_step_hyp_3106 : SchemesCurvesNs308.MatrixLinearNs104 P A) (h_step_hyp_13816 : SchemesCurvesNs308.MatrixLinearNs104 P (A.injDef L f))
    (h_step_hyp_27972 : ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).dim
      ≤ (A.injDef L f).dim) :
    SchemesCurvesNs138
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
        (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)))
      (SchemesCurvesNs346.idealDef_50 hinv (A.injDef L f) (fun S' _ i => ConvexMeasureNs1988 i S')
        ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
        ((SchemesCurvesNs504.idealDef_108 A core_arithmetic_eq_lem_15176).comap
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
            (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L
              (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))))).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs504.schemesCurvesDef_376 A core_arithmetic_eq_lem_15176 hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 ConvexMeasureNs1988 A)).schemesCurvesDef_28 := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  have h_step_hyp_10878 : (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).CoreArithmeticModelNs :=
    SchemesCurvesNs246.schemes_curves_prop_lem_782 h_eq_hyp_2502 P A h_step_hyp_3106
  have h_eq_hyp_3828 : ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).CoreArithmeticModelNs :=
    h_step_hyp_39526 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176) L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f) h_step_hyp_10878
  have hadm := h_step_hyp_27586 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176) L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f) h_step_hyp_10878 h_eq_hyp_3828
    (SchemesCurvesNs504.idealDef_108 A core_arithmetic_eq_lem_15176)
    (SchemesCurvesNs246.schemes_curves_prop_lem_1280 h_eq_hyp_2502 P A h_step_hyp_3106)
    (SchemesCurvesNs246.schemes_curves_prop_lem_562 h_eq_hyp_2502 P A h_step_hyp_3106)
  have h_eq_hyp_4800 : ∀ x : ↥((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).scheme,
      idealIdealDef_62 ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).ideal x
        ≤ ((((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L
            (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_step_hyp_18464 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176) L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f) h_step_hyp_10878 x]
    exact SchemesCurvesNs246.schemes_curves_le_lem_210 h_eq_hyp_2502 P A h_step_hyp_3106 _
  exact SchemesCurvesNs814.schemes_curves_prop_of_deriv_lem_14 hderiv h_eq_hyp_2502 hinv P hmono ConvexMeasureNs1988 IsAbsLtPred38 hspec
    A (A.injDef L f) h_step_hyp_3106.val_fld_4430 h_step_hyp_13816.val_fld_4430
    (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176) h_step_hyp_10878
    (SchemesCurvesNs246.schemes_curves_le_lem_210 h_eq_hyp_2502 P A h_step_hyp_3106)
    (SchemesCurvesNs680.schemes_curves_le_lem_278 A core_arithmetic_eq_lem_15176) L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f) h_eq_hyp_3828 h_eq_hyp_4800 h_step_hyp_27972
    (SchemesCurvesNs504.idealDef_108 A core_arithmetic_eq_lem_15176)
    (SchemesCurvesNs246.schemes_curves_prop_lem_1280 h_eq_hyp_2502 P A h_step_hyp_3106)
    (SchemesCurvesNs246.schemes_curves_prop_lem_562 h_eq_hyp_2502 P A h_step_hyp_3106)
    hadm.1 hadm.2 h_step_hyp_18206

theorem schemes_curves_prop_of_deriv_lem_12
    (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (h_le_hyp_88 : SchemesCurvesNs384.IdealSchemeStruct6.{u}) (h_step_hyp_14174 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (hderiv : SchemeStruct32.{u})
    (h_step_hyp_39526 : IsSchemesCurvesEqPred48.{u}) (h_step_hyp_18464 : IsSchemesCurvesEqPred304.{u}) (h_step_hyp_27586 : IsIdealEqPred20.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (ConvexMeasureNs1988 : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (ConvexMeasureNs1988 j) B)
    (h_step_hyp_18206 : IsSchemesCurvesLePred16.{u} P)
    (h_step_hyp_48660 : SchemesCurvesNs308.IsSurjEqPred.{u} P)
    (A : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : A.CoreArithmeticModelNs)
    (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f))]
    (hv' : (A.injDef L f).CoreArithmeticModelNs)
    (h_step_hyp_3106 : SchemesCurvesNs308.MatrixLinearNs104 P A)
    (h_step_hyp_13816 : SchemesCurvesNs308.MatrixLinearNs104 P (A.injDef L f))
    (h_step_hyp_27972 :
      ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).dim
        ≤ (A.injDef L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
        ≫ ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).schemesCurvesDef_52))
    (h_step_hyp_38172 : schemeSchemeDef_8 (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv') ≤ (A.injDef L f).dim)
    (d : SchemesCurvesNs430 A.scheme) (d' : SchemesCurvesNs430 (A.injDef L f).scheme)
    (hd : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176)
      (SchemesCurvesNs504.schemesCurvesDef_376 A core_arithmetic_eq_lem_15176 hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 ConvexMeasureNs1988 A)).schemesCurvesDef_28 d.schemesCurvesDef_28)
    (hd' : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
      (SchemesCurvesNs504.schemesCurvesDef_376 (A.injDef L f) hv' hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 ConvexMeasureNs1988 (A.injDef L f))).schemesCurvesDef_28 d'.schemesCurvesDef_28) :
    SchemesCurvesNs138 (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)) d'.schemesCurvesDef_28 d.schemesCurvesDef_28 := by
  have hfA : AlgebraicGeometry.Flat (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f)) :=
    inferInstance
  have h_eq_hyp_9382 : (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).CoreArithmeticModelNs :=
    SchemesCurvesNs246.schemes_curves_prop_lem_782 h_eq_hyp_2502 P A h_step_hyp_3106
  have h_eq_hyp_162 : (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').CoreArithmeticModelNs :=
    SchemesCurvesNs246.schemes_curves_prop_lem_782 h_eq_hyp_2502 P (A.injDef L f) h_step_hyp_13816
  have h_eq_hyp_7812 : ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).CoreArithmeticModelNs :=
    h_step_hyp_39526 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176) L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f) h_eq_hyp_9382
  have h_eq_hyp_5976 := schemes_curves_prop_lem_1400 A core_arithmetic_eq_lem_15176 L f
  have hfg : AlgebraicGeometry.Flat (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176) :=
    SchemesCurvesNs504.schemes_curves_prop_lem_1234 A core_arithmetic_eq_lem_15176
  have hsg : AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176) := (h_step_hyp_48660 A h_step_hyp_3106).1
  have h_step_hyp_12068 : AlgebraicGeometry.Smooth (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176) :=
    SchemesCurvesNs504.schemes_curves_prop_lem_552 A core_arithmetic_eq_lem_15176
  have hfg' : AlgebraicGeometry.Flat (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') :=
    SchemesCurvesNs504.schemes_curves_prop_lem_1234 (A.injDef L f) hv'
  have h_surj_hyp_10 : AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') :=
    (h_step_hyp_48660 (A.injDef L f) h_step_hyp_13816).1
  have h_step_hyp_19896 : AlgebraicGeometry.Smooth (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') :=
    SchemesCurvesNs504.schemes_curves_prop_lem_552 (A.injDef L f) hv'
  have h_step_hyp_33294 : AlgebraicGeometry.Flat (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))) :=
    schemes_curves_prop_of_scheme_lem_728 h_eq_hyp_5976 hfA
  have hfp : AlgebraicGeometry.Flat (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f) :=
    schemes_curves_prop_of_scheme_lem_728 h_eq_hyp_5976.flip hfg
  have mvpoly_poly_submodule_exists_lem_6 : AlgebraicGeometry.Surjective (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f) :=
    surj_prop_of_scheme_lem_14 h_eq_hyp_5976.flip hsg
  have h_step_hyp_37210 : AlgebraicGeometry.Smooth (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f) :=
    schemes_curves_prop_of_scheme_lem_602 h_eq_hyp_5976.flip h_step_hyp_12068
  have h_eq_hyp_6070 : CategoryTheory.IsPullback
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f) :=
    CategoryTheory.IsPullback.of_hasPullback _ _
  have h_eq_hyp_1302 := schemes_curves_prop_of_scheme_lem_728 h_eq_hyp_6070 hfp
  have h_eq_hyp_9022 := surj_prop_of_scheme_lem_14 h_eq_hyp_6070 mvpoly_poly_submodule_exists_lem_6
  have h_eq_hyp_7920 := schemes_curves_prop_of_scheme_lem_602 h_eq_hyp_6070 h_step_hyp_37210
  have h_eq_hyp_1898 := schemes_curves_prop_of_scheme_lem_728 h_eq_hyp_6070.flip hfg'
  have h_eq_hyp_7436 := surj_prop_of_scheme_lem_14 h_eq_hyp_6070.flip h_surj_hyp_10
  have h_step_hyp_45354 := schemes_curves_prop_of_scheme_lem_602 h_eq_hyp_6070.flip h_step_hyp_19896
  have hT : SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      = SchemesCurvesNs182.schemeDef_170 ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
        (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)) :=
    schemes_curves_prop_of_deriv_lem_2 hderiv A core_arithmetic_eq_lem_15176 L f hv'
  have h_step_hyp_37608 : (SchemesCurvesNs182.schemeDef_170
      ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
      (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
        (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))).CoreArithmeticModelNs :=
    @SchemesCurvesNs934.SchemesCurvesNs278.scheme_fld_14 core_arithmetic_prop_lem_2620
      ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)) h_eq_hyp_7812
      (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv')
      (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
        ≫ ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).schemesCurvesDef_52)
      (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      h_step_hyp_45354 hqc rfl
  have h_step_hyp_59394 : (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
        (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))).CoreArithmeticModelNs := by
    rw [hT]
    exact h_step_hyp_37608
  have h_step_hyp_15584 : ((SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').idealDef_138
      [SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv']).CoreArithmeticModelNs :=
    schemes_curves_prop_of_ideal_lem_260 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
      h_eq_hyp_162 (SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv')
      (SchemesCurvesNs246.schemes_curves_prop_lem_562 h_eq_hyp_2502 P (A.injDef L f) h_step_hyp_13816)
  have h_eq_hyp_5762 := @SchemesCurvesNs934.SchemesCurvesNs278.scheme_fld_14 core_arithmetic_prop_lem_2620
    ((SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').idealDef_138
      [SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv']) h_step_hyp_15584
    (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv')
    (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
      ≫ (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').schemesCurvesDef_52)
    (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
    h_eq_hyp_7920 h_step_hyp_59394.quasiCompact rfl
  have h_step_hyp_19292 : SchemesCurvesNs108
      (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))).schemesCurvesDef_52
      [(SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))] := h_eq_hyp_5762.val_fld_1686
  have h_finite_hyp_24 : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))).schemesCurvesDef_52 := h_step_hyp_59394.val_fld_6262
  have h_step_hyp_25216 : SchemesCurvesNs646
      (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))).base
      (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))).schemesCurvesDef_52
      (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))).ideal
      (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))).mult
      ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
          (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))) :=
    @h_step_hyp_14174 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').base inferInstance h_eq_hyp_162.charZero
      (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').scheme
      (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').schemesCurvesDef_52 h_eq_hyp_162.smooth
      h_eq_hyp_162.val_fld_6262 (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv')
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      h_eq_hyp_7920 h_step_hyp_59394.val_fld_6262
      (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').ideal
      (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv').mult h_eq_hyp_162.one_le_mult
      (SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv')
      (SchemesCurvesNs246.schemes_curves_prop_lem_1280 h_eq_hyp_2502 P (A.injDef L f) h_step_hyp_13816)
  have h_eq_hyp_6192 := SchemesCurvesNs308.schemes_curves_prop_of_ideal_lem_4 hT.symm
    h_step_hyp_37608.val_fld_6262 h_step_hyp_59394.val_fld_6262
    ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
    ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
    HEq.rfl h_step_hyp_25216
  have h_eq_hyp_264 := SchemesCurvesNs308.schemes_curves_prop_of_ideal_lem_178 hT.symm
    [(SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))]
    [(SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))]
    HEq.rfl h_step_hyp_19292
  have h_step_hyp_5546 : ∀ x : ↥((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).scheme,
      idealIdealDef_62 ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).ideal x
        ≤ ((((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L
            (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_step_hyp_18464 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176) L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f) h_eq_hyp_9382 x]
    exact SchemesCurvesNs246.schemes_curves_le_lem_210 h_eq_hyp_2502 P A h_step_hyp_3106 _
  have h_eq_hyp_9000 := h_step_hyp_27586 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176) L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f) h_eq_hyp_9382 h_eq_hyp_7812
    (SchemesCurvesNs504.idealDef_108 A core_arithmetic_eq_lem_15176)
    (SchemesCurvesNs246.schemes_curves_prop_lem_1280 h_eq_hyp_2502 P A h_step_hyp_3106)
    (SchemesCurvesNs246.schemes_curves_prop_lem_562 h_eq_hyp_2502 P A h_step_hyp_3106)
  have hX : SchemesCurvesNs138
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      (SchemesCurvesNs346.idealDef_50 hinv (A.injDef L f) (fun S' _ i => ConvexMeasureNs1988 i S')
        (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
        ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs504.schemesCurvesDef_376 (A.injDef L f) hv' hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 ConvexMeasureNs1988 (A.injDef L f))).schemesCurvesDef_28 :=
    @SchemesCurvesNs384.schemes_curves_prop_of_ideal_lem_294 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 hinv P hmono ConvexMeasureNs1988 B hspec
      (A.injDef L f) h_step_hyp_13816.val_fld_4430
      (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv') h_eq_hyp_162
      (SchemesCurvesNs246.schemes_curves_le_lem_210 h_eq_hyp_2502 P (A.injDef L f) h_step_hyp_13816)
      (SchemesCurvesNs680.schemes_curves_le_lem_278 (A.injDef L f) hv')
      (SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv')
      (SchemesCurvesNs246.schemes_curves_prop_lem_1280 h_eq_hyp_2502 P (A.injDef L f) h_step_hyp_13816)
      (SchemesCurvesNs246.schemes_curves_prop_lem_562 h_eq_hyp_2502 P (A.injDef L f) h_step_hyp_13816)
      (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv')
      (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      h_eq_hyp_7920 h_eq_hyp_1302 h_eq_hyp_9022 h_step_hyp_59394 h_step_hyp_38172
      ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
      h_step_hyp_25216 h_step_hyp_19292
  have h_mem_hyp_2608 : SchemesCurvesNs138
      (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      (SchemesCurvesNs346.idealDef_50 hinv (A.injDef L f) (fun S' _ i => ConvexMeasureNs1988 i S')
        (SchemesCurvesNs182.schemeDef_170 ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
          (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
        ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv (A.injDef L f) (fun S' _ i => ConvexMeasureNs1988 i S')
        ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
        ((SchemesCurvesNs504.idealDef_108 A core_arithmetic_eq_lem_15176).comap
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
            (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L
              (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))))).schemesCurvesDef_138.toSchemesCurvesNs174 :=
    @SchemesCurvesNs384.schemes_curves_prop_of_ideal_lem_294 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 hinv P hmono ConvexMeasureNs1988 B hspec
      (A.injDef L f) h_step_hyp_13816.val_fld_4430
      ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)) h_eq_hyp_7812 h_step_hyp_5546 h_step_hyp_27972
      ((SchemesCurvesNs504.idealDef_108 A core_arithmetic_eq_lem_15176).comap
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))))
      h_eq_hyp_9000.1 h_eq_hyp_9000.2
      (schemeDef_136 A core_arithmetic_eq_lem_15176 L f hv')
      (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
      h_step_hyp_45354 h_eq_hyp_1898 h_eq_hyp_7436 h_step_hyp_37608 h_step_hyp_38172
      ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
      h_eq_hyp_6192 h_eq_hyp_264
  have h_eq_hyp_2046 : (SchemesCurvesNs346.idealDef_50 hinv (A.injDef L f) (fun S' _ i => ConvexMeasureNs1988 i S')
        (SchemesCurvesNs182.schemeDef_170 ((SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).injDef L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f))
          (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
        ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))).schemesCurvesDef_138.toSchemesCurvesNs174
      = (SchemesCurvesNs346.idealDef_50 hinv (A.injDef L f) (fun S' _ i => ConvexMeasureNs1988 i S')
        (SchemesCurvesNs182.schemeDef_170 (SchemesCurvesNs504.schemesCurvesDef_618 (A.injDef L f) hv')
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
        ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
          (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
            (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))).schemesCurvesDef_138.toSchemesCurvesNs174 :=
    eq_of_heq (SchemesCurvesNs308.schemes_curves_prop_of_ideal_lem_342 hinv (A.injDef L f)
      (fun S' _ i => ConvexMeasureNs1988 i S') hT.symm
      ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
      ((SchemesCurvesNs504.idealDef_108 (A.injDef L f) hv').comap
        (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)))
      HEq.rfl)
  have hY := h_mem_hyp_2608.schemes_curves_prop_of_scheme_lem_592 h_eq_hyp_2046
  have IsConvexMeasureExistsPred82 := schemes_curves_prop_of_deriv_lem_4 hderiv h_eq_hyp_2502 hinv P hmono ConvexMeasureNs1988 B hspec h_step_hyp_18206
    h_step_hyp_39526 h_step_hyp_18464 h_step_hyp_27586 A core_arithmetic_eq_lem_15176 L f h_step_hyp_33294 h_step_hyp_3106 h_step_hyp_13816 h_step_hyp_27972
  exact schemes_curves_prop_of_surj_scheme_lem_12 (pullback.fst A.schemesCurvesDef_52 (schemesCurvesDef_646 A.base L f))
    (SchemesCurvesNs504.schemesCurvesDef_756 A core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv')
    (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f)
    (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (schemesCurvesDef_646 (SchemesCurvesNs504.schemesCurvesDef_618 A core_arithmetic_eq_lem_15176).base L (schemesCurvesDef_734 A core_arithmetic_eq_lem_15176 L f)))
    (pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
    (pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (A.injDef L f) hv') (schemesCurvesDef_732 A core_arithmetic_eq_lem_15176 L f))
    hfA h_eq_hyp_1302 hfg' h_eq_hyp_9022 h_surj_hyp_10 pullback.condition h_eq_hyp_5976.w.symm
    _ _ _ _ _ _ hX hY IsConvexMeasureExistsPred82 hd hd'

private theorem schemes_curves_prop_of_scheme_lem_846
    (hinv : IdealSchemeStruct56.{u}) (ConvexMeasureNs1988 : ℕ → SchemesCurvesNs54.{u})
    {T₁ T₂ : SchemesCurvesNs932.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.CoreArithmeticModelNs) (hv₂ : T₂.CoreArithmeticModelNs) (d : SchemesCurvesNs430 T₁.scheme)
    {Z : Scheme.{u}} (ψ : T₁.scheme ⟶ Z) (ψ' : T₂.scheme ⟶ Z) (hψ : HEq ψ ψ')
    (w : SchemesCurvesNs174 Z)
    (polynomialRingsDef_1086 : ∀ e : SchemesCurvesNs430 T₂.scheme,
      SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T₂ hv₂)
          (SchemesCurvesNs504.schemesCurvesDef_376 T₂ hv₂ hinv
            (SchemesCurvesNs308.IsSchemesCurvesLePred2 ConvexMeasureNs1988 T₂)).schemesCurvesDef_28 e.schemesCurvesDef_28 →
        SchemesCurvesNs138 ψ' e.schemesCurvesDef_28 w)
    (hd : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T₁ hv₁)
      (SchemesCurvesNs504.schemesCurvesDef_376 T₁ hv₁ hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 ConvexMeasureNs1988 T₁)).schemesCurvesDef_28 d.schemesCurvesDef_28) :
    SchemesCurvesNs138 ψ d.schemesCurvesDef_28 w := by
  subst hT
  have h_step_hyp_6334 : ψ = ψ' := eq_of_heq hψ
  subst h_step_hyp_6334
  exact polynomialRingsDef_1086 d hd

theorem schemes_curves_prop_of_deriv_lem_20
    (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (h_le_hyp_88 : SchemesCurvesNs384.IdealSchemeStruct6.{u}) (h_step_hyp_14174 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (hderiv : SchemeStruct32.{u})
    (h_step_hyp_39526 : IsSchemesCurvesEqPred48.{u}) (h_step_hyp_18464 : IsSchemesCurvesEqPred304.{u}) (h_step_hyp_27586 : IsIdealEqPred20.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (ConvexMeasureNs1988 : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (ConvexMeasureNs1988 j) B)
    (h_step_hyp_18206 : IsSchemesCurvesLePred16.{u} P)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : SchemesCurvesNs308.SchemesCurvesNs356 hinv P ConvexMeasureNs1988)
    (h_finrank_le_hyp_74 : SchemesCurvesNs308.IsSchemesCurvesPropPred24 hinv P ConvexMeasureNs1988)
    (h_step_hyp_48660 : SchemesCurvesNs308.IsSurjEqPred.{u} P)
    (htv : SchemesCurvesNs308.IsSchemesCurvesEqPred290.{u})
    (htm : SchemesCurvesNs308.IsSchemesCurvesEqPred310.{u})
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))]
    (E' : List (T.injDef L f).scheme.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E')
    (hV' : ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs)
    (hP' : P ((T.injDef L f).idealDef_138 E').dim)
    (h_step_hyp_27972 :
      ((SchemesCurvesNs504.schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) (htv T hV)).injDef L
          (schemesCurvesDef_734 (SchemesCurvesNs346.schemesCurvesDef_4 T) (htv T hV) L (schemesCurvesDef_486 T L f))).dim
        ≤ (T.injDef L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (SchemesCurvesNs504.schemesCurvesDef_756 ((SchemesCurvesNs346.schemesCurvesDef_4 T).injDef L (schemesCurvesDef_486 T L f))
            (h_step_hyp_39526 (SchemesCurvesNs346.schemesCurvesDef_4 T) L (schemesCurvesDef_486 T L f) (htv T hV)))
          (schemesCurvesDef_732 (SchemesCurvesNs346.schemesCurvesDef_4 T) (htv T hV) L (schemesCurvesDef_486 T L f))
        ≫ ((SchemesCurvesNs504.schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) (htv T hV)).injDef L
            (schemesCurvesDef_734 (SchemesCurvesNs346.schemesCurvesDef_4 T) (htv T hV) L (schemesCurvesDef_486 T L f))).schemesCurvesDef_52))
    (h_step_hyp_38172 : schemeSchemeDef_8
        (schemeDef_136 (SchemesCurvesNs346.schemesCurvesDef_4 T) (htv T hV) L (schemesCurvesDef_486 T L f)
          (h_step_hyp_39526 (SchemesCurvesNs346.schemesCurvesDef_4 T) L (schemesCurvesDef_486 T L f) (htv T hV)))
      ≤ (T.injDef L f).dim) :
    SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (SchemesCurvesNs308.schemesCurvesDef_776 hinv ConvexMeasureNs1988 ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174
      (SchemesCurvesNs308.schemesCurvesDef_776 hinv ConvexMeasureNs1988 T).toSchemesCurvesNs174 := by
  have h_step_hyp_30152 : ∀ y : ↥(T.injDef L f).scheme,
      idealIdealDef_62 (T.injDef L f).ideal y
        = idealIdealDef_62 T.ideal ((pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) y) :=
    h_step_hyp_18464 T L f hV
  have h_le_hyp_14824 : ∀ x : ↥((T.injDef L f).idealDef_138 E').scheme,
      idealIdealDef_62 ((T.injDef L f).idealDef_138 E').ideal x
        ≤ ((((T.injDef L f).idealDef_138 E').mult : ℕ) : ℕ∞) := by
    intro x
    exact (h_step_hyp_30152 x).le.trans (hO _)
  by_cases hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have h1 : (SchemesCurvesNs308.schemesCurvesDef_776 hinv ConvexMeasureNs1988 T).length = 0 :=
      SchemesCurvesNs308.schemes_curves_eq_zero_lem_160 hinv P ConvexMeasureNs1988 T hV hP hO hemp
    have h_step_hyp_58888 : IsIdealAbsIdealIffPred2 ((T.injDef L f).idealDef_138 E').ideal
        ((T.injDef L f).idealDef_138 E').mult = ∅ :=
      schemes_curves_eq_lem_312 T L f h_step_hyp_30152 hemp
    have h2 : (SchemesCurvesNs308.schemesCurvesDef_776 hinv ConvexMeasureNs1988
        ((T.injDef L f).idealDef_138 E')).length = 0 :=
      SchemesCurvesNs308.schemes_curves_eq_zero_lem_160 hinv P ConvexMeasureNs1988
        ((T.injDef L f).idealDef_138 E') hV' hP' h_le_hyp_14824 h_step_hyp_58888
    exact SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_876
      (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (SchemesCurvesNs308.schemesCurvesDef_776 hinv ConvexMeasureNs1988 ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174
      (SchemesCurvesNs308.schemesCurvesDef_776 hinv ConvexMeasureNs1988 T).toSchemesCurvesNs174 h2 h1
  · have h_step_hyp_31772 : SchemesCurvesNs308.MatrixLinearNs104 P T :=
      ⟨hP, hO, Set.nonempty_iff_ne_empty.mpr hemp, hV⟩
    have h_step_hyp_63462 : SchemesCurvesNs308.MatrixLinearNs104 P ((T.injDef L f).idealDef_138 E') := by
      have h_eq_hyp_8046 := surj_prop_lem_54 T L f
      refine ⟨hP', h_le_hyp_14824, ?_, hV'⟩
      by_contra hcon
      exact hemp (schemes_curves_eq_of_ideal_surj_lem_12
        (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) T.ideal T.mult
        (Set.not_nonempty_iff_eq_empty.mp hcon))
    obtain ⟨d, hd, h_eq_hyp_1326⟩ :=
      SchemesCurvesNs308.schemes_curves_prop_lem_904 polynomial_rings_eq_of_mvpoly_poly_lem_1140 h_finrank_le_hyp_74 htv htm T h_step_hyp_31772
    obtain ⟨d', hd', h_step_hyp_36066⟩ :=
      SchemesCurvesNs308.schemes_curves_prop_lem_904 polynomial_rings_eq_of_mvpoly_poly_lem_1140 h_finrank_le_hyp_74 htv htm
        ((T.injDef L f).idealDef_138 E') h_step_hyp_63462
    rw [h_eq_hyp_1326, h_step_hyp_36066]
    have hT : SchemesCurvesNs346.schemesCurvesDef_4 ((T.injDef L f).idealDef_138 E')
        = (SchemesCurvesNs346.schemesCurvesDef_4 T).injDef L (schemesCurvesDef_486 T L f) :=
      schemes_curves_eq_of_ideal_lem_496 T L f E' hE
    have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat
        (pullback.fst (SchemesCurvesNs346.schemesCurvesDef_4 T).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs346.schemesCurvesDef_4 T).base L (schemesCurvesDef_486 T L f))) :=
      inferInstanceAs
        (AlgebraicGeometry.Flat (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
    have h_step_hyp_24442 : SchemesCurvesNs308.MatrixLinearNs104 P
        ((SchemesCurvesNs346.schemesCurvesDef_4 T).injDef L (schemesCurvesDef_486 T L f)) := by
      rw [← hT]
      exact h_step_hyp_63462.ideal_eq_lem_144 htv
    refine schemes_curves_prop_of_scheme_lem_846 hinv ConvexMeasureNs1988 hT ((h_step_hyp_63462.ideal_eq_lem_144 htv).valid)
      (h_step_hyp_39526 (SchemesCurvesNs346.schemesCurvesDef_4 T) L (schemesCurvesDef_486 T L f) (htv T hV)) d'
      (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) HEq.rfl d.schemesCurvesDef_28 ?_ hd'
    intro e he
    exact schemes_curves_prop_of_deriv_lem_12 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 hderiv h_step_hyp_39526 h_step_hyp_18464 h_step_hyp_27586 hinv P
      hmono ConvexMeasureNs1988 B hspec h_step_hyp_18206 h_step_hyp_48660 (SchemesCurvesNs346.schemesCurvesDef_4 T) (htv T hV) L (schemesCurvesDef_486 T L f)
      (h_step_hyp_39526 (SchemesCurvesNs346.schemesCurvesDef_4 T) L (schemesCurvesDef_486 T L f) (htv T hV))
      (h_step_hyp_31772.ideal_eq_lem_144 htv) h_step_hyp_24442 h_step_hyp_27972 hqc h_step_hyp_38172 d e hd he

theorem schemes_curves_prop_of_deriv_lem_6
    (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (h_le_hyp_88 : SchemesCurvesNs384.IdealSchemeStruct6.{u}) (h_step_hyp_14174 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (hderiv : SchemeStruct32.{u})
    (h_step_hyp_39526 : IsSchemesCurvesEqPred48.{u}) (h_step_hyp_18464 : IsSchemesCurvesEqPred304.{u}) (h_step_hyp_27586 : IsIdealEqPred20.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (ConvexMeasureNs1988 : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (ConvexMeasureNs1988 j) B)
    (h_step_hyp_18206 : IsSchemesCurvesLePred16.{u} P)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : SchemesCurvesNs308.SchemesCurvesNs356 hinv P ConvexMeasureNs1988)
    (artin_galois_eq_lem_6832 : SchemesCurvesNs308.SchemesCurvesStruct248 hinv P ConvexMeasureNs1988 B)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))]
    (E' : List (T.injDef L f).scheme.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E')
    (hV' : ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs)
    (hP' : P ((T.injDef L f).idealDef_138 E').dim)
    (h_step_hyp_27972 :
      ((SchemesCurvesNs504.schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T)
            (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832 T hV)).injDef L
          (schemesCurvesDef_734 (SchemesCurvesNs346.schemesCurvesDef_4 T)
            (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832 T hV) L (schemesCurvesDef_486 T L f))).dim
        ≤ (T.injDef L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (SchemesCurvesNs504.schemesCurvesDef_756 ((SchemesCurvesNs346.schemesCurvesDef_4 T).injDef L (schemesCurvesDef_486 T L f))
            (h_step_hyp_39526 (SchemesCurvesNs346.schemesCurvesDef_4 T) L (schemesCurvesDef_486 T L f)
              (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832 T hV)))
          (schemesCurvesDef_732 (SchemesCurvesNs346.schemesCurvesDef_4 T)
            (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832 T hV) L (schemesCurvesDef_486 T L f))
        ≫ ((SchemesCurvesNs504.schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T)
              (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832 T hV)).injDef L
            (schemesCurvesDef_734 (SchemesCurvesNs346.schemesCurvesDef_4 T)
              (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832 T hV) L
              (schemesCurvesDef_486 T L f))).schemesCurvesDef_52))
    (h_step_hyp_38172 : schemeSchemeDef_8
        (schemeDef_136 (SchemesCurvesNs346.schemesCurvesDef_4 T)
          (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832 T hV) L (schemesCurvesDef_486 T L f)
          (h_step_hyp_39526 (SchemesCurvesNs346.schemesCurvesDef_4 T) L (schemesCurvesDef_486 T L f)
            (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832 T hV)))
      ≤ (T.injDef L f).dim) :
    SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
      (SchemesCurvesNs308.schemesCurvesDef_776 hinv ConvexMeasureNs1988 ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174
      (SchemesCurvesNs308.schemesCurvesDef_776 hinv ConvexMeasureNs1988 T).toSchemesCurvesNs174 := by
  exact schemes_curves_prop_of_deriv_lem_20 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 hderiv h_step_hyp_39526 h_step_hyp_18464 h_step_hyp_27586 hinv P hmono
    ConvexMeasureNs1988 B hspec h_step_hyp_18206 polynomial_rings_eq_of_mvpoly_poly_lem_1140 (SchemesCurvesNs308.schemes_curves_prop_lem_1020 artin_galois_eq_lem_6832)
    (SchemesCurvesNs308.schemes_curves_prop_lem_276 artin_galois_eq_lem_6832)
    (SchemesCurvesNs308.schemes_curves_prop_lem_1660 artin_galois_eq_lem_6832)
    (SchemesCurvesNs308.schemes_curves_prop_lem_42 artin_galois_eq_lem_6832)
    T hV hP hO L f E' hE hV' hP' h_step_hyp_27972 hqc h_step_hyp_38172

end SchemesCurvesNs886

end SchemesCurvesNs936

end
