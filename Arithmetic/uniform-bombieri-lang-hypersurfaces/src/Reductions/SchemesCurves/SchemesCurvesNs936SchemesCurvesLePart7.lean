import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs308

@[reducible] def IsSchemesCurvesLePred2 (A : ℕ → SchemesCurvesNs54.{u}) (T : SchemesCurvesNs932.{u}) :
    ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56 :=
  fun S _ j => A j S

noncomputable def schemesCurvesDef_776 (hinv : IdealSchemeStruct56.{u}) (A : ℕ → SchemesCurvesNs54.{u}) :
    SchemesCurvesNs54.{u} :=
  fun T => SchemesCurvesNs346.IsAbsLePred4 hinv T (IsSchemesCurvesLePred2 A T)

@[simp] theorem schemes_curves_eq_lem_990 (hinv : IdealSchemeStruct56.{u}) (A : ℕ → SchemesCurvesNs54.{u})
    (T : SchemesCurvesNs932.{u}) :
    schemesCurvesDef_776 hinv A T = SchemesCurvesNs346.IsAbsLePred4 hinv T (IsSchemesCurvesLePred2 A T) := rfl

structure MatrixLinearNs104 (P : ℕ → Prop) (T : SchemesCurvesNs932.{u}) : Prop where
  val_fld_4430 : P T.dim
  schemes_curves_prop_of_ideal_scheme_lem_544 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)
  val_fld_3588 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty
  valid : T.CoreArithmeticModelNs

theorem MatrixLinearNs104.schemes_curves_ne_lem_32 {P : ℕ → Prop} {T : SchemesCurvesNs932.{u}} (h : MatrixLinearNs104 P T) :
    IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅ :=
  h.val_fld_3588.ne_empty

def SchemesCurvesNs964 {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)

noncomputable abbrev schemesCurvesDef_60 (hinv : IdealSchemeStruct56.{u}) (A : ℕ → SchemesCurvesNs54.{u})
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    SchemesCurvesDataNs (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).mult
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).boundary :=
  SchemesCurvesNs504.schemesCurvesDef_376 T core_arithmetic_eq_lem_15176 hinv (IsSchemesCurvesLePred2 A T)

structure SchemesCurvesNs356 (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (A : ℕ → SchemesCurvesNs54.{u}) : Prop where
  schemes_curves_ne_of_scheme_lem_2 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T),
    ∀ i < (schemesCurvesDef_60 hinv A T h.valid).length,
      (schemesCurvesDef_60 hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T), T.mult = 1 →
    ∀ i < (schemesCurvesDef_60 hinv A T h.valid).length,
      SchemesCurvesNs130 ((schemesCurvesDef_60 hinv A T h.valid).schemesCurvesDef_138.IsAbsEqPred4 i)
        ((schemesCurvesDef_60 hinv A T h.valid).schemesCurvesDef_138.schemesCurvesDef_52 i ≫
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
        ((schemesCurvesDef_60 hinv A T h.valid).schemesCurvesDef_138.ideal i) 1
        ((schemesCurvesDef_60 hinv A T h.valid).schemesCurvesDef_138.IsSuppIffPred i)
        ((schemesCurvesDef_60 hinv A T h.valid).schemesCurvesDef_138.center i)
  core_arithmetic_eq_lem_21702 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T),
    ∃ d : SchemesCurvesNs430 T.scheme,
      SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
        (schemesCurvesDef_60 hinv A T h.valid).toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28
  ideal_exists_of_mvpoly_poly_lem_16 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.schemesCurvesDef_52 = q →
      IsIdealSchemePropPred2 T.schemesCurvesDef_52 (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).CoreArithmeticModelNs →
      T.ideal = idealSchemeIdealDef_14 e J →
      SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
        (schemesCurvesDef_60 hinv A T h.valid).toSchemesCurvesNs430.schemesCurvesDef_28
        (A 0 (T.idealDef_138 [Scheme.Hom.ker e])).toSchemesCurvesNs174
  schemes_curves_prop_of_ideal_scheme_lem_80 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T),
    IsIdealAbsIdealIffPred2 ((schemesCurvesDef_60 hinv A T h.valid).ideal (schemesCurvesDef_60 hinv A T h.valid).length)
      (SchemesCurvesNs504.schemesCurvesDef_746 T) = ∅

structure SchemesCurvesStruct248 (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u}) : Prop where
  val_fld_6468 : IdealSchemeStruct12.{u}
  prop_fld_2288 : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      SchemesCurvesNs964 g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      SchemesCurvesNs130 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      SchemesCurvesNs130 W p N μ Mem Z
  base_change : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.injDef L f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
      ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.injDef L f).idealDef_138 E').dim →
      (∀ x : ↥((T.injDef L f).idealDef_138 E').scheme,
        idealIdealDef_62 ((T.injDef L f).idealDef_138 E').ideal x ≤ (T.mult : ℕ∞)) →
      SchemesCurvesNs566 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
        (schemesCurvesDef_776 hinv A ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174
        (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174
  val_fld_6256 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.injDef L f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
      ((T.injDef L f).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.injDef L f).idealDef_138 E').dim →
      (∀ x : ↥((T.injDef L f).idealDef_138 E').scheme,
        idealIdealDef_62 ((T.injDef L f).idealDef_138 E').ideal x ≤ (T.mult : ℕ∞)) →
      SchemesCurvesNs138 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
        (schemesCurvesDef_776 hinv A ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174
        (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174
  prop_fld_394 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) (d : SchemesCurvesNs430 T.scheme)
      (D : SchemesCurvesNs506 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
        (schemesCurvesDef_60 hinv A T h.valid).schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
      (i : ℕ) (hi : i ≤ (schemesCurvesDef_60 hinv A T h.valid).length),
      SchemesCurvesNs964
        (D.comp i ((schemesCurvesDef_60 hinv A T h.valid).schemes_curves_le_of_ideal_scheme_lem_50 hi))
  prop_fld_2250 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) (d : SchemesCurvesNs430 T.scheme),
      SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
        (schemesCurvesDef_60 hinv A T h.valid).toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28 →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (schemesCurvesDef_60 hinv A T h.valid).length,
        IsLocallyNoetherian ((schemesCurvesDef_60 hinv A T h.valid).obj i))
  schemes_curves_eq_lem_3018 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) (d : SchemesCurvesNs430 T.scheme),
      SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
        (schemesCurvesDef_60 hinv A T h.valid).toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28 →
      d.SchemesCurvesNs808 T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T h.valid)
        (SchemesCurvesNs504.schemesCurvesDef_746 T) T.boundary
  prop_fld_1404 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (d : SchemesCurvesNs430 T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.SchemesCurvesNs808 T.schemesCurvesDef_52 I m (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary →
      d.SchemesCurvesNs808 T.schemesCurvesDef_52 I m T.boundary
  order_le : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.ArtinGaloisNs56) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (T.mult : ℕ∞)
  val_fld_6136 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.schemesCurvesDef_52 = q →
    ∀ E' : List Y.IdealSheafData,
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q g).boundary E' →
      ((T.schemeDef_36 Y q g).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.schemeDef_36 Y q g).idealDef_138 E').dim →
      (∀ x : ↥((T.schemeDef_36 Y q g).idealDef_138 E').scheme,
        idealIdealDef_62 ((T.schemeDef_36 Y q g).idealDef_138 E').ideal x ≤ (T.mult : ℕ∞)) →
      SchemesCurvesNs566 g
        (schemesCurvesDef_776 hinv A ((T.schemeDef_36 Y q g).idealDef_138 E')).toSchemesCurvesNs174
        (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174
  val_fld_3690 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → P T.dim →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.schemesCurvesDef_52 = q →
    ∀ E' : List Y.IdealSheafData,
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q g).boundary E' →
      ((T.schemeDef_36 Y q g).idealDef_138 E').CoreArithmeticModelNs →
      P ((T.schemeDef_36 Y q g).idealDef_138 E').dim →
      (∀ x : ↥((T.schemeDef_36 Y q g).idealDef_138 E').scheme,
        idealIdealDef_62 ((T.schemeDef_36 Y q g).idealDef_138 E').ideal x ≤ (T.mult : ℕ∞)) →
      SchemesCurvesNs138 g
        (schemesCurvesDef_776 hinv A ((T.schemeDef_36 Y q g).idealDef_138 E')).toSchemesCurvesNs174
        (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174
  prop_fld_1158 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T),
      AlgebraicGeometry.Flat (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
  surj_prop_lem_26 : ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T),
      AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
  prop_fld_2370 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.schemesCurvesDef_52 = q →
    ∀ J : Y.IdealSheafData, (T.subst Y q J ([] : List Y.IdealSheafData)).CoreArithmeticModelNs →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52) (idealSchemeIdealDef_14 ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).CoreArithmeticModelNs ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52) (idealSchemeIdealDef_14 ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).dim =
        (T.subst Y q J ([] : List Y.IdealSheafData)).dim
  prop_fld_1560 : ∀ (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs), T.mult = 1 →
      SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176 = T.ideal
  prop_fld_614 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → (SchemesCurvesNs346.schemesCurvesDef_4 T).CoreArithmeticModelNs
  prop_fld_1672 : ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.schemesCurvesDef_52 = q →
      IsIdealSchemePropPred2 T.schemesCurvesDef_52 (Scheme.Hom.ker e) →
      (T.idealDef_138 [Scheme.Hom.ker e]).CoreArithmeticModelNs

end SchemesCurvesNs308

end SchemesCurvesNs936
