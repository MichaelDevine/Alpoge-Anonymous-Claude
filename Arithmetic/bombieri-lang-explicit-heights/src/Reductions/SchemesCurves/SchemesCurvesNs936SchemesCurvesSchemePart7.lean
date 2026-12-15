import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936Abs290
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_scheme_lem_218 {X X' : Scheme.{u}} (φ : X' ⟶ X) (B' : SchemesCurvesNs174 X')
    (B : SchemesCurvesNs174 X) (h : SchemesCurvesNs138 φ B' B) :
    SchemesCurvesNs138 φ (SchemesCurvesNs430.schemesCurvesDef_538 B').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 B).schemesCurvesDef_28 := by
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have h_step_hyp_25724 : (SchemesCurvesNs430.schemesCurvesDef_538 B').schemesCurvesDef_28.length = B'.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_eq_lem_852]
  have h_log_le_hyp_1098 : (SchemesCurvesNs430.schemesCurvesDef_538 B).schemesCurvesDef_28.length = B.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_eq_lem_852]
  refine ⟨by rw [h_step_hyp_25724, h_log_le_hyp_1098, hlen], fun i hi => σ i (hi.trans_eq h_step_hyp_25724), ?_, ?_, ?_⟩
  · simp only [SchemesCurvesNs430.schemes_curves_eq_lem_2642, SchemesCurvesNs430.schemes_curves_eq_lem_3472]
    exact h0
  · intro i hi
    simp only [SchemesCurvesNs430.schemes_curves_eq_lem_3706, SchemesCurvesNs430.schemes_curves_eq_lem_2070]
    exact hpb i (hi.trans_eq h_step_hyp_25724)
  · intro i hi
    simp only [SchemesCurvesNs430.schemes_curves_eq_lem_1950, SchemesCurvesNs430.schemes_curves_eq_lem_3862]
    exact hc i (hi.trans_eq h_step_hyp_25724)

theorem SchemesCurvesNs138.schemes_curves_prop_lem_1118 {A B : SchemesCurvesNs932.{u}} (φ : A.scheme ⟶ B.scheme)
    (coreArithmeticDef_2880 : A.ArtinGaloisNs56) (artin_galois_le_lem_508 : B.ArtinGaloisNs56)
    (h : SchemesCurvesNs138 φ coreArithmeticDef_2880.toSchemesCurvesNs174 artin_galois_le_lem_508.toSchemesCurvesNs174) :
    SchemesCurvesNs138 φ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 coreArithmeticDef_2880).toSchemesCurvesNs430.schemesCurvesDef_28
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 artin_galois_le_lem_508).toSchemesCurvesNs430.schemesCurvesDef_28 := by
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2298 coreArithmeticDef_2880,
    SchemesCurvesDataNs.schemes_curves_eq_lem_2298 artin_galois_le_lem_508]
  exact schemes_curves_prop_of_scheme_lem_218 φ _ _ h

theorem SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1024 {X : Scheme.{u}} {Z Z' : X.IdealSheafData} (h_step_hyp_33202 : Z = Z')
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X) Z') (d : SchemesCurvesNs430 X) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28 = (SchemesCurvesNs430.idealSchemeDef_78 Z' hZ' d).schemesCurvesDef_28 := by
  subst h_step_hyp_33202
  rfl

structure SchemeStruct10 : Prop where
  scheme_fld : ∀ (X Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.Smooth f →
    AlgebraicGeometry.Flat f

namespace SchemesCurvesNs70

structure IdealSurjSchemeStruct (n : ℕ) (L : SchemesCurvesNs54.{u}) (j : ℕ) : Prop where
  schemes_curves_prop_of_scheme_lem_866 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
      (h_step_hyp_13184 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
      (h_step_hyp_18022 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
      (h_step_hyp_36138 : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
      (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary)
      (hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs)
      (h_le_hyp_6184 : ((T.schemeDef_36 Y q h).idealDef_138 E').dim ≤ n)
      (h_step_hyp_35888 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20)
      (h_step_hyp_49632 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
      (h_le_hyp_9772 : j < E'.length)
      (h_step_hyp_62372 : (IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult).Nonempty)
      (h_ne_hyp_400 : idealDef_124 T j hj = ⊤)
      (h_step_hyp_21238 : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = ⊤),
      SchemesCurvesNs138
        (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩)
          (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
        (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
        (L (schemesCurvesDef_760 T j hj)).toSchemesCurvesNs174
  schemes_curves_prop_of_scheme_lem_498 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
      (h_step_hyp_13184 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
      (h_step_hyp_18022 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
      (h_step_hyp_36138 : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
      (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary)
      (hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs)
      (h_le_hyp_6184 : ((T.schemeDef_36 Y q h).idealDef_138 E').dim ≤ n)
      (h_step_hyp_35888 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20)
      (h_step_hyp_49632 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
      (h_le_hyp_9772 : j < E'.length)
      (h_step_hyp_62372 : (IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult).Nonempty)
      (h_ne_hyp_400 : idealDef_124 T j hj ≠ ⊤)
      (h_step_hyp_21238 : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 =
        (idealDef_124 T j hj).comap h),
      SchemesCurvesNs138
        (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h (E'.get ⟨j, h_le_hyp_9772⟩)
          (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
        (L (schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
        (L (schemesCurvesDef_400 T j hj)).toSchemesCurvesNs174

def IsSchemesCurvesPropPred6 (hres : SchemesCurvesNs810.{u}) (L : SchemesCurvesNs54.{u}) (j : ℕ)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length) : Prop :=
  letI : AlgebraicGeometry.IsNoetherian T.scheme := schemes_curves_prop_lem_508 T hV
  (idealDef_124 T j hj = ⊤ ∧
      ∃ (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (schemesCurvesDef_760 T j hj))).IsSuppSchemeLtPred)
        (artin_galois_eq_lem_782 : (idealDef_220 hres schemes_curves_eq_lem_3704 T j hj (idealDef_126 T)
            (idealDef_74 T) (L (schemesCurvesDef_760 T j hj)) hpr).SchemesCurvesNs808
            T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
        matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T (fun S _ => L S) j =
          ((idealDef_220 hres schemes_curves_eq_lem_3704 T j hj (idealDef_126 T)
              (idealDef_74 T) (L (schemesCurvesDef_760 T j hj)) hpr).idealSchemeDef_92
              T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138) ∨
    (idealDef_124 T j hj ≠ ⊤ ∧
      ∃ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (schemesCurvesDef_400 T j hj))).IsSuppSchemeLtPred)
        (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
            (idealDef_220 hres schemes_curves_eq_lem_3704 T j hj (idealDef_6 T j hj)
              (idealDef_294 T j hj) (L (schemesCurvesDef_400 T j hj)) hpr)).SchemesCurvesNs808
            T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
        matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T (fun S _ => L S) j =
          ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
              (idealDef_220 hres schemes_curves_eq_lem_3704 T j hj (idealDef_6 T j hj)
                (idealDef_294 T j hj) (L (schemesCurvesDef_400 T j hj)) hpr)).idealSchemeDef_92
              T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138)

theorem schemes_curves_prop_lem_382 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemeIdealSurjStruct.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : SchemeStruct10.{u}) (n : ℕ) (L : SchemesCurvesNs54.{u})
    (j : ℕ) (polynomial_rings_le_of_mvpoly_poly_lem_152 : IdealSurjSchemeStruct n L j)
    (h_step_hyp_22504 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty → IsSchemesCurvesPropPred6 hres L j T hV hj)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary)
    (hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.schemeDef_36 Y q h).idealDef_138 E').dim ≤ n)
    (h_eq_hyp_4800 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_eq_hyp_5752 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs138 h
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j
        ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := schemes_curves_prop_lem_508 T hV
  have : AlgebraicGeometry.IsNoetherian
      ((T.schemeDef_36 Y q h).idealDef_138 E').scheme :=
    schemes_curves_prop_lem_508 _ hV'
  have : AlgebraicGeometry.IsNoetherian Y := schemes_curves_prop_lem_508 _ hV'
  have : AlgebraicGeometry.Flat h := polynomial_rings_eq_of_mvpoly_poly_lem_1140.scheme_fld T.scheme Y h inferInstance
  rw [schemes_curves_eq_lem_576 hres L j ((T.schemeDef_36 Y q h).idealDef_138 E'),
    schemes_curves_eq_lem_576 hres L j T]
  by_cases hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅
  · have h_lt_hyp_688 : IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [schemes_curves_eq_of_ideal_scheme_lem_1042 hbc T hV Y q h hq E' T.mult, hcs] at hx
      exact hx
    rw [schemes_curves_eq_lem_2146 hres schemes_curves_eq_lem_3704
        ((T.schemeDef_36 Y q h).idealDef_138 E') (fun S _ => L S) j h_le_hyp_9772 h_lt_hyp_688,
      schemes_curves_eq_lem_2146 hres schemes_curves_eq_lem_3704 T
        (fun S _ => L S) j hj hcs]
    exact SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_876 h _ _ rfl rfl
  · have h_eq_hyp_4042 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have h_eq_hyp_5656 : (IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult).Nonempty := by
      obtain ⟨x, hx⟩ := h_eq_hyp_4042
      obtain ⟨y, rfl⟩ := h.surjective x
      refine ⟨y, ?_⟩
      rw [schemes_curves_eq_of_ideal_scheme_lem_1042 hbc T hV Y q h hq E' T.mult]
      exact hx
    have hpre : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772
        = (idealDef_124 T j hj).comap h :=
      hbc.prop_fld_1108 T hV Y q h hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV'
    have h_sum_hyp_338 := h_step_hyp_22504 T hV hj hdim hO h_step_hyp_40508 h_eq_hyp_4042
    have h_eq_hyp_2854 := h_step_hyp_22504 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' h_le_hyp_9772 h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_eq_hyp_5656
    unfold IsSchemesCurvesPropPred6 at h_sum_hyp_338 h_eq_hyp_2854
    rcases h_sum_hyp_338 with ⟨IsConvexMeasureExistsPred82, hpr, h_step_hyp_17616, core_arithmetic_exists_lem_630⟩ | ⟨IsConvexMeasureExistsPred82, hb, hpr, h_step_hyp_17616, core_arithmetic_exists_lem_630⟩
    · rcases h_eq_hyp_2854 with ⟨hZ', h_not_hyp_156, h_step_hyp_28958, h_eq_hyp_1420⟩ | ⟨hZ', h_step_hyp_13446, h_step_hyp_3038, h_step_hyp_28958, h_step_hyp_25068⟩
      · rw [core_arithmetic_exists_lem_630, h_eq_hyp_1420, SchemesCurvesNs430.schemes_curves_eq_lem_274,
          SchemesCurvesNs430.schemes_curves_eq_lem_274]
        exact h_step_hyp_52744.prop_fld_482 _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
          (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩)
            (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
          ((schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj (idealDef_126 T) (idealDef_74 T) Y h
            (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534)).flip)
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
            (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772))).toSchemesCurvesNs430
          hpr h_not_hyp_156
          (SchemesCurvesNs138.schemes_curves_prop_lem_1118 _ _ _
            (polynomial_rings_le_of_mvpoly_poly_lem_152.schemes_curves_prop_of_scheme_lem_866 T hV hdim hO h_step_hyp_40508 hj h_eq_hyp_4042 Y q h hq E' h_step_hyp_35208 h_step_hyp_61534
              hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 h_eq_hyp_5656 IsConvexMeasureExistsPred82 hZ'))
      · exfalso
        have htc : (idealDef_124 T j hj).comap h = ⊤ := by
          rw [IsConvexMeasureExistsPred82]
          simp
        exact hZ' (hpre.trans htc)
    · rcases h_eq_hyp_2854 with ⟨hZ', h_step_hyp_3038, h_step_hyp_28958, h_step_hyp_25068⟩ | ⟨h_step_hyp_21238, hb', h_not_hyp_156, h_step_hyp_28958, h_eq_hyp_1420⟩
      · have hcontra : (idealDef_124 T j hj).comap h = ⊤ := by rw [← hpre]; exact hZ'
        exact absurd hcontra (schemes_curves_ne_of_ideal_surj_lem hbc                  h (idealDef_124 T j hj) IsConvexMeasureExistsPred82)
      · rw [core_arithmetic_exists_lem_630, h_eq_hyp_1420, SchemesCurvesNs430.schemes_curves_eq_lem_274,
          SchemesCurvesNs430.schemes_curves_eq_lem_274]
        have h_eq_hyp_5382 : SchemesCurvesNs742 (𝟙 Y) ((idealDef_124 T j hj).comap h) :=
          schemes_curves_prop_of_ideal_scheme_lem_442 hres h_step_hyp_52744 j T Y q h E' hV' hj h_le_hyp_9772 hpre
        have h_eq_hyp_7552 := h_step_hyp_52744.prop_fld_482 _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
          (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
            (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
          ((schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
            (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534)).flip)
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
            (L (schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772))).toSchemesCurvesNs430
          hpr h_not_hyp_156
          (SchemesCurvesNs138.schemes_curves_prop_lem_1118 _ _ _
            (polynomial_rings_le_of_mvpoly_poly_lem_152.schemes_curves_prop_of_scheme_lem_498 T hV hdim hO h_step_hyp_40508 hj h_eq_hyp_4042 Y q h hq E' h_step_hyp_35208 h_step_hyp_61534
              hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 h_eq_hyp_5656 IsConvexMeasureExistsPred82 hpre))
        have key := h_eq_hyp_7552.idealSchemeDef_78 (idealDef_124 T j hj) hb h_eq_hyp_5382
        rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1024 hpre hb' h_eq_hyp_5382
          (idealDef_220 hres schemes_curves_eq_lem_3704
            ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772
            (idealDef_6 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)
            (idealDef_294 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)
            (L (schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)) h_not_hyp_156)]
        exact key

end SchemesCurvesNs70

end SchemesCurvesNs936

end
