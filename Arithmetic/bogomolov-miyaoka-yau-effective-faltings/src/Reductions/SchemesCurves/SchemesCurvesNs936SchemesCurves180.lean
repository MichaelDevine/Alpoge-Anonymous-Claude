import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

noncomputable abbrev schemesCurvesDef_180 (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K]
    (f : T.base →+* K) :=
  CategoryTheory.Limits.pullback.fst T.schemesCurvesDef_52 (SchemesCurvesNs936.schemesCurvesDef_646 T.base K f)

theorem schemes_curves_eq_of_ideal_lem_222 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData) (h_le_hyp_9772 : j < E'.length)
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary) :
    E'.get ⟨j, h_le_hyp_9772⟩ = (T.boundary.get ⟨j, hj⟩).comap (schemesCurvesDef_180 T K f) := by
  have hj' : j < (T.injDef K f).boundary.length := by
    have h := congrArg List.length h_step_hyp_61534
    simp only [List.length_take] at h
    omega
  have h1 : E'.get ⟨j, h_le_hyp_9772⟩ = (T.injDef K f).boundary.get ⟨j, hj'⟩ :=
    schemes_curves_eq_lem_1070 E' (T.injDef K f).boundary j h_step_hyp_61534 h_le_hyp_9772 hj'
  have key : ∀ (hh :
      j < (List.map (fun D => D.comap (schemesCurvesDef_180 T K f)) T.boundary).length),
      (List.map (fun D => D.comap (schemesCurvesDef_180 T K f)) T.boundary)[j]'hh
        = (T.boundary[j]'hj).comap (schemesCurvesDef_180 T K f) := by
    intro hh
    simp
  exact h1.trans (key hj')

structure IdealStruct66 : Prop where
  val_fld_6752 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (K : Type u) [Field K] (f : T.base →+* K)
      (E' : List (T.injDef K f).scheme.IdealSheafData) (m : ℕ),
      IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal m =
        (schemesCurvesDef_180 T K f) ⁻¹' IsIdealAbsIdealIffPred2 T.ideal m
  val_fld_5098 :
    ∀ (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (schemesCurvesDef_180 T K f)
  surjective_proj :
    ∀ (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (schemesCurvesDef_180 T K f)
  val_fld_4100 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.injDef K f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E' →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
        List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary →
        ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs →
        SchemesCurvesNs70.idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
          (SchemesCurvesNs70.idealDef_124 T j hj).comap (schemesCurvesDef_180 T K f)

structure IdealStruct16 (n : ℕ) (L : SchemesCurvesNs54.{u}) (j : ℕ) : Prop where
  schemes_curves_prop_of_scheme_lem_866 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
      (h_step_hyp_13184 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
      (h_step_hyp_18022 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.injDef K f).scheme.IdealSheafData)
      (h_step_hyp_36138 : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E')
      (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
      (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
      (h_le_hyp_6184 : ((T.injDef K f).idealDef_138 E').dim ≤ n)
      (h_step_hyp_35888 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesIffPred20)
      (h_step_hyp_49632 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
      (h_le_hyp_9772 : j < E'.length)
      (h_step_hyp_62372 : (IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal T.mult).Nonempty)
      (h_ne_hyp_400 : SchemesCurvesNs70.idealDef_124 T j hj = ⊤)
      (h_step_hyp_21238 : SchemesCurvesNs70.idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 = ⊤),
      SchemesCurvesNs138
        (SchemesCurvesNs70.idealSchemeDef_4 T j hj (SchemesCurvesNs70.idealDef_126 T)
          (SchemesCurvesNs70.idealDef_74 T) (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
          (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534))
        (L (SchemesCurvesNs70.schemesCurvesDef_760 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
        (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).toSchemesCurvesNs174
  schemes_curves_prop_of_scheme_lem_498 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
      (h_step_hyp_13184 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
      (h_step_hyp_18022 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.injDef K f).scheme.IdealSheafData)
      (h_step_hyp_36138 : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E')
      (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
      (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
      (h_le_hyp_6184 : ((T.injDef K f).idealDef_138 E').dim ≤ n)
      (h_step_hyp_35888 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesIffPred20)
      (h_step_hyp_49632 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
      (h_le_hyp_9772 : j < E'.length)
      (h_step_hyp_62372 : (IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal T.mult).Nonempty)
      (h_ne_hyp_400 : SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤)
      (h_step_hyp_21238 : SchemesCurvesNs70.idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
        (SchemesCurvesNs70.idealDef_124 T j hj).comap (schemesCurvesDef_180 T K f)),
      SchemesCurvesNs138
        (SchemesCurvesNs70.idealSchemeDef_4 T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
          (SchemesCurvesNs70.idealDef_294 T j hj) (T.injDef K f).scheme
          (schemesCurvesDef_180 T K f) (E'.get ⟨j, h_le_hyp_9772⟩)
          (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534))
        (L (SchemesCurvesNs70.schemesCurvesDef_400 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
        (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).toSchemesCurvesNs174

theorem schemes_curves_prop_lem_1344 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u}) (h_step_hyp_12150 : IdealStruct66.{u}) (n : ℕ)
    (L : SchemesCurvesNs54.{u}) (j : ℕ) (polynomial_rings_le_of_mvpoly_poly_lem_152 : IdealStruct16 n L j)
    (h_step_hyp_62402 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅ → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
    (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.injDef K f).idealDef_138 E').dim ≤ n)
    (h_eq_hyp_4800 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_eq_hyp_5752 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs138 (schemesCurvesDef_180 T K f)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j ((T.injDef K f).idealDef_138 E')).toSchemesCurvesNs174)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174) := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    SchemesCurvesNs70.schemes_curves_prop_lem_508 T hV
  have h_step_hyp_30866 : AlgebraicGeometry.IsNoetherian ((T.injDef K f).idealDef_138 E').scheme :=
    SchemesCurvesNs70.schemes_curves_prop_lem_508 _ hV'
  have : AlgebraicGeometry.IsNoetherian (T.injDef K f).scheme := h_step_hyp_30866
  have : AlgebraicGeometry.IsNoetherian
      (CategoryTheory.Limits.pullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base K f)) := h_step_hyp_30866
  have : AlgebraicGeometry.Flat (schemesCurvesDef_180 T K f) := h_step_hyp_12150.val_fld_5098 T K f
  have : AlgebraicGeometry.Flat
      (show (T.injDef K f).scheme ⟶ T.scheme from schemesCurvesDef_180 T K f) :=
    h_step_hyp_12150.val_fld_5098 T K f
  have : AlgebraicGeometry.Flat
      (show ((T.injDef K f).idealDef_138 E').scheme ⟶ T.scheme from
        schemesCurvesDef_180 T K f) := h_step_hyp_12150.val_fld_5098 T K f
  have h_surj_hyp_14 : AlgebraicGeometry.Surjective (schemesCurvesDef_180 T K f) :=
    h_step_hyp_12150.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show (T.injDef K f).scheme ⟶ T.scheme from schemesCurvesDef_180 T K f) :=
    h_step_hyp_12150.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show ((T.injDef K f).idealDef_138 E').scheme ⟶ T.scheme from
        schemesCurvesDef_180 T K f) := h_step_hyp_12150.surjective_proj T K f
  have h_step_hyp_6248 : ((T.injDef K f).idealDef_138 E').mult = T.mult := by
    rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_408, SchemesCurvesNs932.schemes_curves_eq_lem_1896]
  have h_step_hyp_31674 : IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal T.mult =
      (schemesCurvesDef_180 T K f) ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult :=
    h_step_hyp_12150.val_fld_6752 T hV K f E' T.mult
  by_cases hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅
  · have h_step_hyp_19162 : IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal
        ((T.injDef K f).idealDef_138 E').mult = ∅ := by
      rw [h_step_hyp_6248, h_step_hyp_31674, hcs]
      exact Set.preimage_empty
    exact SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_876 _ _ _
      (schemes_curves_eq_zero_lem_98 hres n L j _ hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 h_step_hyp_19162)
      (schemes_curves_eq_zero_lem_98 hres n L j T hV hdim hO h_step_hyp_40508 hj hcs)
  · have h_eq_hyp_4042 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hcs
    have h_eq_hyp_5656 : (IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal T.mult).Nonempty := by
      rw [h_step_hyp_31674]
      exact h_eq_hyp_4042.preimage h_surj_hyp_14.surj
    have hcs' : IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal
        ((T.injDef K f).idealDef_138 E').mult ≠ ∅ := by
      rw [h_step_hyp_6248]
      exact Set.nonempty_iff_ne_empty.1 h_eq_hyp_5656
    have hpre : SchemesCurvesNs70.idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
        (SchemesCurvesNs70.idealDef_124 T j hj).comap (schemesCurvesDef_180 T K f) :=
      h_step_hyp_12150.val_fld_4100 T hV K f E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV'
    rw [schemes_curves_eq_lem_576 hres L j ((T.injDef K f).idealDef_138 E'),
      schemes_curves_eq_lem_576 hres L j T]
    rcases SchemesCurvesNs70.schemes_curves_exists_lem_228 hres h_step_hyp_52744 L j T hV hj hO h_step_hyp_40508 hcs with
      ⟨IsConvexMeasureExistsPred82, hpr, h_eq_hyp_7102, heq⟩ | ⟨IsConvexMeasureExistsPred82, hb, hpr, h_eq_hyp_7102, heq⟩
    · have hZ' : SchemesCurvesNs70.idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 = ⊤ := by
        rw [hpre, IsConvexMeasureExistsPred82]
        simp
        rfl
      rcases SchemesCurvesNs70.schemes_curves_exists_lem_228 hres h_step_hyp_52744 L j ((T.injDef K f).idealDef_138 E')
          hV' h_le_hyp_9772 h_eq_hyp_4800 h_eq_hyp_5752 hcs' with ⟨-, h_step_hyp_37208, h_step_hyp_25480, heq2⟩ | ⟨hZ2, -⟩
      · have h_step_hyp_51396 := polynomial_rings_le_of_mvpoly_poly_lem_152.schemes_curves_prop_of_scheme_lem_866 T hV hdim hO h_step_hyp_40508 hj h_eq_hyp_4042 K f E' h_step_hyp_35208
          h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 h_eq_hyp_5656 IsConvexMeasureExistsPred82 hZ'
        have h_eq_hyp_1730 := SchemesCurvesNs138.schemes_curves_prop_lem_1118
          (SchemesCurvesNs70.idealSchemeDef_4 T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) (T.injDef K f).scheme
            (schemesCurvesDef_180 T K f) (E'.get ⟨j, h_le_hyp_9772⟩)
            (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534))
          (L (SchemesCurvesNs70.schemesCurvesDef_760 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772))
          (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) h_step_hyp_51396
        rw [heq h_eq_hyp_7102, heq2 h_step_hyp_25480, SchemesCurvesNs430.schemes_curves_eq_lem_274,
          SchemesCurvesNs430.schemes_curves_eq_lem_274]
        exact h_step_hyp_52744.prop_fld_482 T.scheme (T.injDef K f).scheme
          (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι
          (schemesCurvesDef_180 T K f)
          (SchemesCurvesNs70.idealSchemeDef_4 T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) (T.injDef K f).scheme
            (schemesCurvesDef_180 T K f) (E'.get ⟨j, h_le_hyp_9772⟩)
            (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534))
          ((SchemesCurvesNs70.schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) (T.injDef K f).scheme
            (schemesCurvesDef_180 T K f) (E'.get ⟨j, h_le_hyp_9772⟩)
            (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534)).flip)
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
            (L (SchemesCurvesNs70.schemesCurvesDef_760 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772))).toSchemesCurvesNs430
          hpr h_step_hyp_37208 h_eq_hyp_1730
      · exact absurd hZ' hZ2
    · have hZ' : SchemesCurvesNs70.idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 ≠ ⊤ := by
        rw [hpre]
        exact SchemesCurvesNs70.schemes_curves_ne_of_ideal_surj_lem hbc (schemesCurvesDef_180 T K f)
          (SchemesCurvesNs70.idealDef_124 T j hj) IsConvexMeasureExistsPred82
      rcases SchemesCurvesNs70.schemes_curves_exists_lem_228 hres h_step_hyp_52744 L j ((T.injDef K f).idealDef_138 E')
          hV' h_le_hyp_9772 h_eq_hyp_4800 h_eq_hyp_5752 hcs' with ⟨hZ2, -⟩ | ⟨-, hb2, h_step_hyp_37208, h_step_hyp_25480, heq2⟩
      · exact absurd hZ2 hZ'
      · have h_step_hyp_51396 := polynomial_rings_le_of_mvpoly_poly_lem_152.schemes_curves_prop_of_scheme_lem_498 T hV hdim hO h_step_hyp_40508 hj h_eq_hyp_4042 K f E' h_step_hyp_35208
          h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 h_eq_hyp_5656 IsConvexMeasureExistsPred82 hpre
        have h_eq_hyp_1730 := SchemesCurvesNs138.schemes_curves_prop_lem_1118
          (SchemesCurvesNs70.idealSchemeDef_4 T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
            (SchemesCurvesNs70.idealDef_294 T j hj) (T.injDef K f).scheme
            (schemesCurvesDef_180 T K f) (E'.get ⟨j, h_le_hyp_9772⟩)
            (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534))
          (L (SchemesCurvesNs70.schemesCurvesDef_400 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772))
          (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) h_step_hyp_51396
        have key : SchemesCurvesNs138 (schemesCurvesDef_180 T K f)
            (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704
              ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772
              (SchemesCurvesNs70.idealDef_6 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)
              (SchemesCurvesNs70.idealDef_294 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772))
              h_step_hyp_37208).schemesCurvesDef_28
            (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
              (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr).schemesCurvesDef_28 :=
          h_step_hyp_52744.prop_fld_482 T.scheme (T.injDef K f).scheme
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι
            (schemesCurvesDef_180 T K f)
            (SchemesCurvesNs70.idealSchemeDef_4 T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) (T.injDef K f).scheme
              (schemesCurvesDef_180 T K f) (E'.get ⟨j, h_le_hyp_9772⟩)
              (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534))
            ((SchemesCurvesNs70.schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj
              (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
              (T.injDef K f).scheme (schemesCurvesDef_180 T K f) (E'.get ⟨j, h_le_hyp_9772⟩)
              (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534)).flip)
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
              (L (SchemesCurvesNs70.schemesCurvesDef_400 ((T.injDef K f).idealDef_138 E') j
                h_le_hyp_9772))).toSchemesCurvesNs430
            hpr h_step_hyp_37208 h_eq_hyp_1730
        have hb2' : SchemesCurvesNs742 (𝟙 ((T.injDef K f).idealDef_138 E').scheme)
            (SchemesCurvesNs70.idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772) := hb2
        rw [hpre] at hb2'
        rw [heq h_eq_hyp_7102, heq2 h_step_hyp_25480, SchemesCurvesNs430.schemes_curves_eq_lem_274,
          SchemesCurvesNs430.schemes_curves_eq_lem_274,
          SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1024 hpre hb2 hb2'
            (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704
              ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772
              (SchemesCurvesNs70.idealDef_6 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)
              (SchemesCurvesNs70.idealDef_294 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)) h_step_hyp_37208)]
        exact key.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb hb2'

theorem schemes_curves_prop_lem_1518 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u}) (h_step_hyp_12150 : IdealStruct66.{u}) (n : ℕ)
    (L : SchemesCurvesNs54.{u}) (j : ℕ) (polynomial_rings_le_of_mvpoly_poly_lem_152 : IdealStruct16 n L j)
    (h_step_hyp_22504 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅ → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj)
    (h_step_hyp_54790 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.dim ≤ n → T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → j < T.boundary.length →
      ∀ i, i < ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length →
        ((((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).center i).support.carrier).Nonempty)
    (h_step_hyp_47530 : ∀ (Y : Scheme.{u}) (s : SchemesCurvesNs174 Y),
      (∀ i, i < s.length → s.center i ≠ ⊤) → s.schemesCurvesDef_272.SchemesCurvesNs26 s)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
    (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.injDef K f).idealDef_138 E').dim ≤ n)
    (h_eq_hyp_4800 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_eq_hyp_5752 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs566 (schemesCurvesDef_180 T K f)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j ((T.injDef K f).idealDef_138 E')).toSchemesCurvesNs174)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174) := by
  have hstrict := schemes_curves_prop_lem_1344 hres h_step_hyp_52744 hbc h_step_hyp_12150 n L j polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_22504
    T hV hdim hO h_step_hyp_40508 hj K f E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772
  refine hstrict.schemes_curves_prop_of_scheme_lem_422.core_arithmetic_prop_lem_14 ?_
  refine h_step_hyp_47530 _ _ ?_
  intro i hi
  exact (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_28 _).mp
    (h_step_hyp_54790 ((T.injDef K f).idealDef_138 E') hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 i hi)

end SchemesCurvesNs936
