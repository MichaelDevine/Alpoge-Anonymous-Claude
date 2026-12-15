import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

namespace SchemesCurvesNs936

namespace SchemesCurvesNs504

noncomputable def IsIdealIdealLePred (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) : T.scheme.IdealSheafData :=
  @idealIdealSchemeDef_16 T.base _ _ T.scheme T.schemesCurvesDef_52 core_arithmetic_eq_lem_15176.val_fld_6262 T.ideal T.mult

abbrev schemesCurvesDef_746 (T : SchemesCurvesNs932.{u}) : ℕ := IsSchemesCurvesLePred40 T.mult

noncomputable def schemesCurvesDef_562 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    SchemesCurvesNs346.SchemesCurvesNs352 T :=
  SchemesCurvesNs346.idealDef_78 T core_arithmetic_eq_lem_15176.val_fld_6262 (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T)

theorem schemes_curves_prop_of_ideal_lem_232 (T : SchemesCurvesNs932.{u})
    (hft : LocallyOfFiniteType T.schemesCurvesDef_52) (W : T.scheme.IdealSheafData) (μ : ℕ)
    (h : ∃ D : SchemesCurvesNs346.SchemesCurvesNs352 T, SchemesCurvesNs346.IdealStruct76 T D hft W μ) :
    SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs346.idealDef_78 T hft W μ) hft W μ := by
  have he : SchemesCurvesNs346.idealDef_78 T hft W μ = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

theorem schemes_curves_prop_lem_1284 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h : ∃ D : SchemesCurvesNs346.SchemesCurvesNs352 T,
      SchemesCurvesNs346.IdealStruct76 T D core_arithmetic_eq_lem_15176.val_fld_6262 (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T)) :
    SchemesCurvesNs346.IdealStruct76 T (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T) :=
  schemes_curves_prop_of_ideal_lem_232 T core_arithmetic_eq_lem_15176.val_fld_6262 (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T) h

@[reducible] noncomputable def schemesCurvesDef_756 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).matrix_linear_eq_lem_60 ⟶ T.scheme :=
  (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).schemeDef_122

theorem schemes_curves_eq_lem_2752 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 = schemeDef_148 T.scheme (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 := rfl

theorem schemes_curves_prop_lem_812 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    Etale (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
  rw [schemes_curves_eq_lem_2752]
  exact schemes_curves_prop_of_scheme_lem_66 T.scheme (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310

instance h_step_hyp_17700 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    Etale (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) :=
  schemes_curves_prop_lem_812 T core_arithmetic_eq_lem_15176

theorem schemes_curves_prop_lem_552 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.Smooth (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
  have : Etale (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := schemes_curves_prop_lem_812 T core_arithmetic_eq_lem_15176
  infer_instance

instance val_fld_1596 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.Smooth (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) :=
  schemes_curves_prop_lem_552 T core_arithmetic_eq_lem_15176

theorem schemes_curves_prop_lem_1234 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.Flat (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
  have : Etale (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := schemes_curves_prop_lem_812 T core_arithmetic_eq_lem_15176
  infer_instance

instance h_step_hyp_52540 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.Flat (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) :=
  schemes_curves_prop_lem_1234 T core_arithmetic_eq_lem_15176

theorem SchemesCurvesStruct274 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    LocallyOfFiniteType (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
  rw [schemes_curves_eq_lem_2752]
  exact SchemeStruct24 T.scheme (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310

instance h_step_hyp_63068 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    LocallyOfFiniteType (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) :=
  SchemesCurvesStruct274 T core_arithmetic_eq_lem_15176

theorem surj_prop_lem_82 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h : SchemesCurvesNs346.IdealStruct76 T (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T)) :
    Surjective (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
  rw [schemes_curves_eq_lem_2752]
  exact surj_prop_of_scheme_lem_18 T.scheme (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 h.covers

@[reducible] noncomputable def idealDef_108 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).matrix_linear_eq_lem_60.IdealSheafData :=
  (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idealDef_22

noncomputable def schemesCurvesDef_618 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) : SchemesCurvesNs932.{u} :=
  (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idealDef (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T)

@[simp] theorem schemes_curves_eq_lem_322 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme = (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).matrix_linear_eq_lem_60 := rfl

@[simp] theorem schemes_curves_eq_lem_568 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).base = T.base := rfl

@[simp] theorem schemes_curves_eq_lem_124 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 = schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52 := rfl

@[simp] theorem schemes_curves_eq_lem_2140 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal = (IsIdealIdealLePred T core_arithmetic_eq_lem_15176).comap (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := rfl

@[simp] theorem schemes_curves_eq_lem_1834 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).mult = schemesCurvesDef_746 T := rfl

@[simp] theorem schemes_curves_eq_lem_3782 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).boundary = T.boundary.map (fun D => D.comap (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176)) := rfl

@[simp] theorem schemes_curves_eq_lem_2904 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).dim = schemeSchemeDef_8 (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).matrix_linear_eq_lem_60 := rfl

noncomputable def schemesCurvesDef_376 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hinv : IdealSchemeStruct56.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) :
    SchemesCurvesDataNs (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal
      (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).mult (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).boundary :=
  SchemesCurvesNs346.idealDef_50 hinv T rc (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176) (idealDef_108 T core_arithmetic_eq_lem_15176)

theorem schemes_curves_eq_lem_1820 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hinv : IdealSchemeStruct56.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) :
    schemesCurvesDef_376 T core_arithmetic_eq_lem_15176 hinv rc =
      SchemesCurvesNs346.idealDef_50 hinv T rc (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176) (idealDef_108 T core_arithmetic_eq_lem_15176) := rfl

theorem schemes_curves_prop_lem_1510 {T S : SchemesCurvesNs932.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) {d : SchemesCurvesNs430 T.scheme}
    (hd : SchemesCurvesNs346.core_arithmetic_prop_lem_28 T S φ s = some d) :
    SchemesCurvesNs138 φ s.toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28 := by
  by_cases hex : ∃ e : SchemesCurvesNs430 T.scheme, SchemesCurvesNs138 φ s.toSchemesCurvesNs430.schemesCurvesDef_28 e.schemesCurvesDef_28
  · have he : SchemesCurvesNs346.core_arithmetic_prop_lem_28 T S φ s = some hex.choose := dif_pos hex
    rw [he] at hd
    have h2 : hex.choose = d := Option.some.inj hd
    exact h2 ▸ hex.choose_spec
  · have he : SchemesCurvesNs346.core_arithmetic_prop_lem_28 T S φ s = none := dif_neg hex
    rw [he] at hd
    simp at hd

theorem schemes_curves_eq_lem_2192 {T S : SchemesCurvesNs932.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (h : ∃ d : SchemesCurvesNs430 T.scheme, SchemesCurvesNs138 φ s.toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28) :
    ∃ d : SchemesCurvesNs430 T.scheme, SchemesCurvesNs346.core_arithmetic_prop_lem_28 T S φ s = some d :=
  ⟨h.choose, dif_pos h⟩

theorem schemes_curves_eq_lem_3288 {T S : SchemesCurvesNs932.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (h : ¬ ∃ d : SchemesCurvesNs430 T.scheme, SchemesCurvesNs138 φ s.toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28) :
    SchemesCurvesNs346.core_arithmetic_prop_lem_28 T S φ s = none :=
  dif_neg h

theorem schemes_curves_eq_lem_3026 (T : SchemesCurvesNs932.{u}) (d : SchemesCurvesNs430 T.scheme)
    (h : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    SchemesCurvesNs346.schemesCurvesDef_754 T d =
      (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary h).schemesCurvesDef_138 :=
  dif_pos h

theorem schemes_curves_eq_lem_2758 (T : SchemesCurvesNs932.{u}) (d : SchemesCurvesNs430 T.scheme)
    (h : ¬ d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    SchemesCurvesNs346.schemesCurvesDef_754 T d = SchemesCurvesNs346.idealSchemeDef_66 T :=
  dif_neg h

theorem schemes_curves_eq_lem_1196 (T : SchemesCurvesNs932.{u}) (d : SchemesCurvesNs430 T.scheme)
    (h : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (SchemesCurvesNs346.schemesCurvesDef_754 T d).toSchemesCurvesNs174 = d.schemesCurvesDef_28 := by
  rw [schemes_curves_eq_lem_3026 T d h,
    SchemesCurvesNs430.schemes_curves_eq_lem_274]

theorem schemes_curves_prop_lem_806 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (coeff_ne_zero_of_val_lem : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅)
    (h_step_hyp_33068 : (SchemesCurvesNs346.schemesCurvesDef_4 T).CoreArithmeticModelNs) (d : SchemesCurvesNs430 T.scheme)
    (hd : SchemesCurvesNs346.core_arithmetic_prop_lem_28 (SchemesCurvesNs346.schemesCurvesDef_4 T)
        (schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
        (schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
        (schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068 hinv rc) = some d) :
    SchemesCurvesNs346.IsAbsLePred4 hinv T rc = SchemesCurvesNs346.schemesCurvesDef_754 T d := by
  have key : SchemesCurvesNs346.schemesCurvesDef_692 hinv T rc core_arithmetic_eq_lem_15176 = SchemesCurvesNs346.schemesCurvesDef_754 T d := by
    show (match SchemesCurvesNs346.core_arithmetic_prop_lem_28 (SchemesCurvesNs346.schemesCurvesDef_4 T)
            (schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
            (schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
            (schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068 hinv rc) with
          | some e => SchemesCurvesNs346.schemesCurvesDef_754 T e
          | none => SchemesCurvesNs346.idealSchemeDef_66 T) = SchemesCurvesNs346.schemesCurvesDef_754 T d
    rw [hd]
  unfold SchemesCurvesNs346.IsAbsLePred4
  rw [dif_pos core_arithmetic_eq_lem_15176, if_neg coeff_ne_zero_of_val_lem, key]

theorem schemes_curves_prop_lem_1590 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (coeff_ne_zero_of_val_lem : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅)
    (h_step_hyp_33068 : (SchemesCurvesNs346.schemesCurvesDef_4 T).CoreArithmeticModelNs) (d : SchemesCurvesNs430 T.scheme)
    (hd : SchemesCurvesNs346.core_arithmetic_prop_lem_28 (SchemesCurvesNs346.schemesCurvesDef_4 T)
        (schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
        (schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
        (schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068 hinv rc) = some d)
    (hm : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    SchemesCurvesNs346.IsAbsLePred4 hinv T rc =
      (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary hm).schemesCurvesDef_138 := by
  rw [schemes_curves_prop_lem_806 hinv T rc core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem h_step_hyp_33068 d hd, schemes_curves_eq_lem_3026 T d hm]

theorem schemes_curves_eq_lem_1452 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (coeff_ne_zero_of_val_lem : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅)
    (h_step_hyp_33068 : (SchemesCurvesNs346.schemesCurvesDef_4 T).CoreArithmeticModelNs)
    (hd : SchemesCurvesNs346.core_arithmetic_prop_lem_28 (SchemesCurvesNs346.schemesCurvesDef_4 T)
        (schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
        (schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
        (schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068 hinv rc) = none) :
    SchemesCurvesNs346.IsAbsLePred4 hinv T rc = SchemesCurvesNs346.idealSchemeDef_66 T := by
  have key : SchemesCurvesNs346.schemesCurvesDef_692 hinv T rc core_arithmetic_eq_lem_15176 = SchemesCurvesNs346.idealSchemeDef_66 T := by
    show (match SchemesCurvesNs346.core_arithmetic_prop_lem_28 (SchemesCurvesNs346.schemesCurvesDef_4 T)
            (schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
            (schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068)
            (schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068 hinv rc) with
          | some e => SchemesCurvesNs346.schemesCurvesDef_754 T e
          | none => SchemesCurvesNs346.idealSchemeDef_66 T) = SchemesCurvesNs346.idealSchemeDef_66 T
    rw [hd]
  unfold SchemesCurvesNs346.IsAbsLePred4
  rw [dif_pos core_arithmetic_eq_lem_15176, if_neg coeff_ne_zero_of_val_lem, key]

@[simp] theorem schemes_curves_eq_zero_lem_96 (T : SchemesCurvesNs932.{u}) :
    (SchemesCurvesNs346.idealSchemeDef_66 T).length = 0 :=
  schemes_curves_eq_zero_of_ideal_scheme_lem_8 T.schemesCurvesDef_52 T.ideal T.mult T.boundary

section Append

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem schemes_curves_eq_lem_2794 (s : SchemesCurvesDataNs p I m E) (d : SchemesCurvesNs430 (s.obj s.length))
    (h : d.SchemesCurvesNs808 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    SchemesCurvesNs346.schemesCurvesDef_710 s d =
      some (d.idealSchemeDef_92 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h) :=
  dif_pos h

theorem schemes_curves_eq_lem_3880 (s : SchemesCurvesDataNs p I m E) (d : SchemesCurvesNs430 (s.obj s.length))
    (h : ¬ d.SchemesCurvesNs808 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    SchemesCurvesNs346.schemesCurvesDef_710 s d = none :=
  dif_neg h

theorem schemes_curves_eq_lem_2520 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (d : SchemesCurvesNs430 (s.obj s.length))
    (h : d.SchemesCurvesNs808 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    SchemesCurvesNs346.schemesCurvesDef_58 hinv s d =
      s.schemesCurvesDef_40 (d.idealSchemeDef_92 (s.proj s.length ≫ p) (s.ideal s.length) m
        (s.boundary s.length) h) hinv := by
  have hr := schemes_curves_eq_lem_2794 s d h
  show (match SchemesCurvesNs346.schemesCurvesDef_710 s d with
        | some t => s.schemesCurvesDef_40 t hinv
        | none => s) = _
  rw [hr]

theorem schemes_curves_eq_lem_2988 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (d : SchemesCurvesNs430 (s.obj s.length))
    (h : ¬ d.SchemesCurvesNs808 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    SchemesCurvesNs346.schemesCurvesDef_58 hinv s d = s := by
  have hr := schemes_curves_eq_lem_3880 s d h
  show (match SchemesCurvesNs346.schemesCurvesDef_710 s d with
        | some t => s.schemesCurvesDef_40 t hinv
        | none => s) = _
  rw [hr]

end Append

noncomputable def idealDef_54 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : SchemesCurvesNs932.{u} :=
  SchemesCurvesNs346.idealDef_94 S s hft extra keep

@[simp] theorem schemes_curves_eq_of_ideal_lem_100 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (idealDef_54 S s hft extra keep).scheme = s.obj s.length := rfl

@[simp] theorem schemes_curves_eq_of_ideal_lem_106 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (idealDef_54 S s hft extra keep).mult = IsSchemesCurvesLePred40 S.mult := rfl

@[simp] theorem schemes_curves_eq_of_ideal_lem_4 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (idealDef_54 S s hft extra keep).boundary = extra ++ (s.boundary s.length).drop keep := rfl

theorem schemes_curves_eq_of_ideal_lem_142 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (idealDef_54 S s hft extra keep).schemesCurvesDef_52 = s.proj s.length ≫ S.schemesCurvesDef_52 := rfl

theorem schemes_curves_eq_of_ideal_lem_520 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_step_hyp_32892 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (hdim : (idealDef_54 S s hft extra keep).dim ≤ T.dim) :
    SchemesCurvesNs346.idealDef_188 hinv T rc S s extra keep h_step_hyp_32892 =
      SchemesCurvesNs346.schemesCurvesDef_58 hinv s
        (SchemesCurvesNs430.schemesCurvesDef_538 (rc (idealDef_54 S s hft extra keep) hdim h_step_hyp_32892).toSchemesCurvesNs174) := by
  unfold SchemesCurvesNs346.idealDef_188
  rw [dif_pos hft]
  exact dif_pos hdim

theorem schemes_curves_eq_of_ideal_lem_386 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_step_hyp_32892 : ℕ)
    (hft : ¬ LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52)) :
    SchemesCurvesNs346.idealDef_188 hinv T rc S s extra keep h_step_hyp_32892 = s := by
  unfold SchemesCurvesNs346.idealDef_188
  exact dif_neg hft

theorem schemes_curves_eq_of_ideal_lem_390 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_step_hyp_32892 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (hdim : ¬ (idealDef_54 S s hft extra keep).dim ≤ T.dim) :
    SchemesCurvesNs346.idealDef_188 hinv T rc S s extra keep h_step_hyp_32892 = s := by
  unfold SchemesCurvesNs346.idealDef_188
  rw [dif_pos hft]
  exact dif_neg hdim

@[simp] theorem schemes_curves_eq_lem_340 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (S : SchemesCurvesNs932.{u}) :
    SchemesCurvesNs346.idealAbsDef_2 hinv T rc S 0 =
      idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary := rfl

theorem schemes_curves_eq_lem_2236 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (S : SchemesCurvesNs932.{u}) (j : ℕ) :
    SchemesCurvesNs346.idealAbsDef_2 hinv T rc S (j + 1) =
      SchemesCurvesNs346.idealDef_188 hinv T rc S (SchemesCurvesNs346.idealAbsDef_2 hinv T rc S j) [] 0 j := rfl

theorem schemes_curves_eq_of_ideal_lem_112 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (S : SchemesCurvesNs932.{u})
    (H : S.scheme.IdealSheafData) :
    SchemesCurvesNs346.idealDef_50 hinv T rc S H =
      SchemesCurvesNs346.idealDef_188 hinv T rc S
        (SchemesCurvesNs346.idealAbsDef_2 hinv T rc S S.boundary.length)
        [SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs346.idealAbsDef_2 hinv T rc S S.boundary.length) H]
        S.boundary.length 0 := rfl

end SchemesCurvesNs504

end SchemesCurvesNs936
