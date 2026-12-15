import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart7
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

namespace SchemesCurvesNs70

structure SchemeSchemeStruct6 : Prop where
  schemes_curves_prop_of_ideal_lem_130 :
    ∀ (T : SchemesCurvesNs932.{u}) (_hV : T.CoreArithmeticModelNs) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (idealDef_124 T j hj).comap h = ⊤ →
      (idealDef_6 T j hj).comap h = (idealDef_126 T).comap h
  schemes_curves_prop_of_ideal_lem_32 :
    ∀ (T : SchemesCurvesNs932.{u}) (_hV : T.CoreArithmeticModelNs) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (idealDef_124 T j hj).comap h = ⊤ →
      SchemesCurvesNs932.SchemesCurvesNs256
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j)))

structure SchemesCurvesStruct266 (hres : SchemesCurvesNs810.{u})
    (L : SchemesCurvesNs54.{u}) (j : ℕ) : Prop where
  prop_fld_768 :
    ∀ (T : SchemesCurvesNs932.{u}) (_hV : T.CoreArithmeticModelNs) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.schemesCurvesDef_52 = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
        (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty →
        IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult = ∅ →
        ∀ (B' : SchemesCurvesNs174 Y), B'.length = 0 →
          SchemesCurvesNs566 h B' (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174)
  schemes_curves_prop_of_scheme_lem_480 :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : SchemesCurvesNs174 X') (B : SchemesCurvesNs174 X),
      B'.length = 0 → B.length = 0 → SchemesCurvesNs566 φ B' B
  prop_fld_2000 :
    ∀ (A B : SchemesCurvesNs932.{u}) (φ : A.scheme ⟶ B.scheme) (coreArithmeticDef_2880 : A.ArtinGaloisNs56) (artin_galois_le_lem_508 : B.ArtinGaloisNs56),
      SchemesCurvesNs566 φ coreArithmeticDef_2880.toSchemesCurvesNs174 artin_galois_le_lem_508.toSchemesCurvesNs174 →
      SchemesCurvesNs566 φ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 coreArithmeticDef_2880).toSchemesCurvesNs430.schemesCurvesDef_28
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 artin_galois_le_lem_508).toSchemesCurvesNs430.schemesCurvesDef_28

structure IdealSchemeStruct36 (n : ℕ) (L : SchemesCurvesNs54.{u}) (j : ℕ) : Prop where
  val_fld_4198 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
      (h_step_hyp_13184 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
      (h_step_hyp_18022 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (h_step_hyp_57244 : (idealDef_124 T j hj).comap h = ⊤)
      (h_step_hyp_21238 : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = ⊤),
      SchemesCurvesNs566
        (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
        (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
        (L (schemesCurvesDef_400 T j hj)).toSchemesCurvesNs174
  val_fld_3770 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
      (h_step_hyp_13184 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
      (h_step_hyp_18022 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      SchemesCurvesNs566
        (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩)
          (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
        (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
        (L (schemesCurvesDef_760 T j hj)).toSchemesCurvesNs174
  val_fld_3856 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
      (h_step_hyp_13184 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
      (h_step_hyp_18022 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (h_step_hyp_57244 : (idealDef_124 T j hj).comap h ≠ ⊤)
      (h_step_hyp_21238 : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 =
        (idealDef_124 T j hj).comap h),
      SchemesCurvesNs566
        (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
        (L (schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
        (L (schemesCurvesDef_400 T j hj)).toSchemesCurvesNs174

theorem schemes_curves_prop_lem_314 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemeIdealSurjStruct.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : SchemeStruct10.{u}) (n : ℕ) (L : SchemesCurvesNs54.{u})
    (j : ℕ) (h_step_hyp_28732 : SchemesCurvesStruct266 hres L j)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : IdealSchemeStruct36 n L j)
    (h_step_hyp_22504 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty → IsSchemesCurvesPropPred6 hres L j T hV hj)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary)
    (hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.schemeDef_36 Y q h).idealDef_138 E').dim ≤ n)
    (h_eq_hyp_4800 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_eq_hyp_5752 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs566 h
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j
        ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174) := by
  classical
  have h_step_hyp_6248 : ((T.schemeDef_36 Y q h).idealDef_138 E').mult = T.mult := rfl
  by_cases hcs : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty
  · by_cases hcs' : (IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult).Nonempty
    · have h_step_hyp_1654 : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772
          = (idealDef_124 T j hj).comap h :=
        hbc.prop_fld_1108 T hV Y q h hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV'
      have h_step_hyp_46250 : AlgebraicGeometry.IsNoetherian T.scheme := schemes_curves_prop_lem_508 T hV
      have h_step_hyp_53552 : AlgebraicGeometry.IsNoetherian Y :=
        schemes_curves_prop_lem_508 ((T.schemeDef_36 Y q h).idealDef_138 E') hV'
      have h_step_hyp_12942 : AlgebraicGeometry.Flat h := polynomial_rings_eq_of_mvpoly_poly_lem_1140.scheme_fld T.scheme Y h inferInstance
      rw [schemes_curves_eq_lem_576 hres L j T,
        schemes_curves_eq_lem_576 hres L j ((T.schemeDef_36 Y q h).idealDef_138 E')]
      rcases h_step_hyp_22504 T hV hj hdim hO h_step_hyp_40508 hcs with ⟨IsConvexMeasureExistsPred82, hpr, artin_galois_eq_lem_782, heq⟩ | ⟨IsConvexMeasureExistsPred82, hb, hpr, artin_galois_eq_lem_782, heq⟩
      · rcases h_step_hyp_22504 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' h_le_hyp_9772 h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 hcs' with
          ⟨hZ', h_not_hyp_156, h_le_hyp_5362, heq'⟩ | ⟨hZ', hb', h_not_hyp_156, h_le_hyp_5362, heq'⟩
        · rw [heq, heq', SchemesCurvesNs430.schemes_curves_eq_lem_274,
            SchemesCurvesNs430.schemes_curves_eq_lem_274]
          exact h_step_hyp_52744.prop_fld_1376 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
            (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩)
              (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
            ((schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj (idealDef_126 T) (idealDef_74 T) Y h
              (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534)).flip)
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
              (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772))).toSchemesCurvesNs430
            hpr h_not_hyp_156
            (h_step_hyp_28732.prop_fld_2000
              (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772) (schemesCurvesDef_760 T j hj)
              (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩)
                (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
              (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772))
              (L (schemesCurvesDef_760 T j hj))
              (polynomial_rings_le_of_mvpoly_poly_lem_152.val_fld_3770 T hV hdim hO h_step_hyp_40508 hj hcs Y q h hq E' h_step_hyp_35208 h_step_hyp_61534 hV'
                h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 hZ'))
        · refine absurd ?_ hZ'
          rw [h_step_hyp_1654, IsConvexMeasureExistsPred82]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases h_step_hyp_22504 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' h_le_hyp_9772 h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 hcs' with
          ⟨hZ', h_not_hyp_156, h_le_hyp_5362, heq'⟩ | ⟨hZ', hb', h_not_hyp_156, h_le_hyp_5362, heq'⟩
        · have htop : (idealDef_124 T j hj).comap h = ⊤ := h_step_hyp_1654.symm.trans hZ'
          rw [heq, heq', SchemesCurvesNs430.schemes_curves_eq_lem_274,
            SchemesCurvesNs430.schemes_curves_eq_lem_274]
          refine SchemesCurvesNs566.idealDef_88 ?_ (idealDef_124 T j hj) hb htop
          exact h_step_hyp_52744.prop_fld_1376 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
            (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
              (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
            ((schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj (idealDef_6 T j hj) (idealDef_294 T j hj)
              Y h (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534)).flip)
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
              (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772))).toSchemesCurvesNs430
            hpr h_not_hyp_156
            (h_step_hyp_28732.prop_fld_2000
              (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772) (schemesCurvesDef_400 T j hj)
              (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
                (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
              (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772))
              (L (schemesCurvesDef_400 T j hj))
              (polynomial_rings_le_of_mvpoly_poly_lem_152.val_fld_4198 T hV hdim hO h_step_hyp_40508 hj hcs Y q h hq E' h_step_hyp_35208 h_step_hyp_61534 hV'
                h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 htop hZ'))
        · have coeff_ne_zero_of_val_lem : (idealDef_124 T j hj).comap h ≠ ⊤ := fun hcc => hZ' (h_step_hyp_1654.trans hcc)
          have h_ne_zero_hyp_1932 : SchemesCurvesNs742 (𝟙 Y) ((idealDef_124 T j hj).comap h) :=
            schemes_curves_prop_of_ideal_scheme_lem_442 hres h_step_hyp_52744 j T Y q h E' hV' hj h_le_hyp_9772 h_step_hyp_1654
          rw [heq, heq', SchemesCurvesNs430.schemes_curves_eq_lem_274,
            SchemesCurvesNs430.schemes_curves_eq_lem_274,
            SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1024 h_step_hyp_1654 hb' h_ne_zero_hyp_1932]
          refine SchemesCurvesNs566.idealSchemeDef_78 ?_ (idealDef_124 T j hj) hb h_ne_zero_hyp_1932 coeff_ne_zero_of_val_lem
          exact h_step_hyp_52744.prop_fld_1376 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
            (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
              (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
            ((schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj (idealDef_6 T j hj) (idealDef_294 T j hj)
              Y h (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534)).flip)
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
              (L (schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772))).toSchemesCurvesNs430
            hpr h_not_hyp_156
            (h_step_hyp_28732.prop_fld_2000
              (schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772) (schemesCurvesDef_400 T j hj)
              (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
                (E'.get ⟨j, h_le_hyp_9772⟩) (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
              (L (schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772))
              (L (schemesCurvesDef_400 T j hj))
              (polynomial_rings_le_of_mvpoly_poly_lem_152.val_fld_3856 T hV hdim hO h_step_hyp_40508 hj hcs Y q h hq E' h_step_hyp_35208 h_step_hyp_61534 hV'
                h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem h_step_hyp_1654))
    · have hempty : IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j
          ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174).length = 0 := by
        refine schemes_curves_eq_zero_lem_98 hres n L j _ hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 ?_
        rw [h_step_hyp_6248]
        exact hempty
      exact h_step_hyp_28732.prop_fld_768 T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have h_step_hyp_43668 : IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult = ∅ := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_1042 hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174).length = 0 :=
      schemes_curves_eq_zero_lem_98 hres n L j T hV hdim hO h_step_hyp_40508 hj hempty
    have hlen' : (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j
        ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174).length = 0 := by
      refine schemes_curves_eq_zero_lem_98 hres n L j _ hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 ?_
      rw [h_step_hyp_6248]
      exact h_step_hyp_43668
    exact h_step_hyp_28732.schemes_curves_prop_of_scheme_lem_480 T.scheme Y h _ _ hlen' hlen

end SchemesCurvesNs70

end SchemesCurvesNs936

end
