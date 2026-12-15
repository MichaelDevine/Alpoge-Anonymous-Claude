import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart15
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

theorem schemes_curves_prop_lem_586
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u}) (h_coeff_eq_hyp_48 : SchemesCurvesNs70.IdealSurjStruct.{u})
    (n : ℕ) (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O)
    (h_step_hyp_22504 : ∀ (j : ℕ) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.idealDef_138 L₁).CoreArithmeticModelNs) (hV₂ : (T.idealDef_138 L₂).CoreArithmeticModelNs) :
    SchemesCurvesNs138 (𝟙 T.scheme)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j₂ (T.idealDef_138 L₂)).toSchemesCurvesNs174)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j₁ (T.idealDef_138 L₁)).toSchemesCurvesNs174) := by
  classical
  by_cases hcs : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty
  · have hN : AlgebraicGeometry.IsNoetherian T.scheme :=
      SchemesCurvesNs70.schemes_curves_prop_lem_508 T hV
    have hN₁ : AlgebraicGeometry.IsNoetherian (T.idealDef_138 L₁).scheme :=
      SchemesCurvesNs70.schemes_curves_prop_lem_508 _ hV₁
    have hN₂ : AlgebraicGeometry.IsNoetherian (T.idealDef_138 L₂).scheme :=
      SchemesCurvesNs70.schemes_curves_prop_lem_508 _ hV₂
    have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (𝟙 T.scheme) := inferInstance
    have h_lt_hyp_454 : j₁ < (T.idealDef_138 L₁).boundary.length := hj₁
    have h_lt_hyp_144 : j₂ < (T.idealDef_138 L₂).boundary.length := hj₂
    have hpre : SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₁) j₁ h_lt_hyp_454 =
        SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₂) j₂ h_lt_hyp_144 :=
      SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_432 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    have hs₁ : _ ∨ _ := h_step_hyp_22504 j₁ (T.idealDef_138 L₁) hV₁ h_lt_hyp_454 hdim hO h_step_hyp_40508 hcs
    have hs₂ : _ ∨ _ := h_step_hyp_22504 j₂ (T.idealDef_138 L₂) hV₂ h_lt_hyp_144 hdim hO h_step_hyp_40508 hcs
    simp only [schemes_curves_eq_lem_576]
    rcases hs₁ with ⟨h_step_hyp_40950, h_step_hyp_42662, h_step_hyp_13892, he₁⟩ | ⟨h_step_hyp_40950, hb₁, h_step_hyp_42662, h_step_hyp_13892, he₁⟩
    · rcases hs₂ with ⟨h_step_hyp_23534, h_eq_hyp_6436, h_step_hyp_34738, he₂⟩ | ⟨h_step_hyp_23534, hb₂, h_eq_hyp_6436, h_step_hyp_34738, he₂⟩
      · have core_arithmetic_exists_lem_630 : SchemesCurvesNs138 (𝟙 T.scheme)
            (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 (T.idealDef_138 L₂) j₂ h_lt_hyp_144
              (SchemesCurvesNs70.idealDef_126 (T.idealDef_138 L₂))
              (SchemesCurvesNs70.idealDef_74 (T.idealDef_138 L₂))
              (L (SchemesCurvesNs70.schemesCurvesDef_760 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)) h_eq_hyp_6436).schemesCurvesDef_28
            (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 (T.idealDef_138 L₁) j₁ h_lt_hyp_454
              (SchemesCurvesNs70.idealDef_126 (T.idealDef_138 L₁))
              (SchemesCurvesNs70.idealDef_74 (T.idealDef_138 L₁))
              (L (SchemesCurvesNs70.schemesCurvesDef_760 (T.idealDef_138 L₁) j₁ h_lt_hyp_454)) h_step_hyp_42662).schemesCurvesDef_28 :=
          h_step_hyp_52744.prop_fld_482 T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((SchemesCurvesNs70.schemes_curves_prop_of_ideal_scheme_lem_212 hbc (T.idealDef_138 L₁) j₁ h_lt_hyp_454
              (SchemesCurvesNs70.idealDef_126 (T.idealDef_138 L₁))
              (SchemesCurvesNs70.idealDef_74 (T.idealDef_138 L₁)) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (schemes_curves_eq_of_ideal_scheme_lem_126 L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ h_step_hyp_42662 h_eq_hyp_6436
            (SchemesCurvesNs138.schemes_curves_prop_lem_1118
              (A := SchemesCurvesNs70.schemesCurvesDef_760 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)
              (B := SchemesCurvesNs70.schemesCurvesDef_760 (T.idealDef_138 L₁) j₁ h_lt_hyp_454) _ _ _
              (SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_170 hres h_step_hyp_52744 n L O hL hbc h_coeff_eq_hyp_48
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_hyp_35208 hV₁ hdim hO h_step_hyp_40508 hcs hV₂ hdim hO h_step_hyp_40508 hcs h_step_hyp_40950))
        rw [he₁, he₂]
        simp only [SchemesCurvesNs430.schemes_curves_eq_lem_274]
        exact core_arithmetic_exists_lem_630
      · exact absurd (hpre.symm.trans h_step_hyp_40950) h_step_hyp_23534
    · rcases hs₂ with ⟨h_step_hyp_23534, h_eq_hyp_6436, h_step_hyp_34738, he₂⟩ | ⟨h_step_hyp_23534, hb₂, h_eq_hyp_6436, h_step_hyp_34738, he₂⟩
      · exact absurd (hpre.trans h_step_hyp_23534) h_step_hyp_40950
      · have hcomap : (SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₁) j₁ h_lt_hyp_454).comap
            (𝟙 (T.idealDef_138 L₁).scheme) =
            SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₁) j₁ h_lt_hyp_454 := by
          rw [Scheme.IdealSheafData.comap_id]
        have h_step_hyp_33202 : SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₂) j₂ h_lt_hyp_144 =
            (SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₁) j₁ h_lt_hyp_454).comap
              (𝟙 (T.idealDef_138 L₁).scheme) := hpre.symm.trans hcomap.symm
        have h_le_hyp_10634 : SchemesCurvesNs742 (𝟙 (T.idealDef_138 L₁).scheme)
            ((SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₁) j₁ h_lt_hyp_454).comap
              (𝟙 (T.idealDef_138 L₁).scheme)) := by
          rw [hcomap]
          exact hb₁
        have core_arithmetic_exists_lem_630 : SchemesCurvesNs138 (𝟙 T.scheme)
            (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 (T.idealDef_138 L₂) j₂ h_lt_hyp_144
              (SchemesCurvesNs70.idealDef_6 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)
              (SchemesCurvesNs70.idealDef_294 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)) h_eq_hyp_6436).schemesCurvesDef_28
            (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 (T.idealDef_138 L₁) j₁ h_lt_hyp_454
              (SchemesCurvesNs70.idealDef_6 (T.idealDef_138 L₁) j₁ h_lt_hyp_454)
              (SchemesCurvesNs70.idealDef_294 (T.idealDef_138 L₁) j₁ h_lt_hyp_454)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 (T.idealDef_138 L₁) j₁ h_lt_hyp_454)) h_step_hyp_42662).schemesCurvesDef_28 :=
          h_step_hyp_52744.prop_fld_482 T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((SchemesCurvesNs70.schemes_curves_prop_of_ideal_scheme_lem_212 hbc (T.idealDef_138 L₁) j₁ h_lt_hyp_454
              (SchemesCurvesNs70.idealDef_6 (T.idealDef_138 L₁) j₁ h_lt_hyp_454)
              (SchemesCurvesNs70.idealDef_294 (T.idealDef_138 L₁) j₁ h_lt_hyp_454) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (schemes_curves_eq_of_ideal_scheme_lem_126 L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ h_step_hyp_42662 h_eq_hyp_6436
            (SchemesCurvesNs138.schemes_curves_prop_lem_1118
              (A := SchemesCurvesNs70.schemesCurvesDef_400 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)
              (B := SchemesCurvesNs70.schemesCurvesDef_400 (T.idealDef_138 L₁) j₁ h_lt_hyp_454) _ _ _
              (SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_300 hres h_step_hyp_52744 n L O hL hbc h_coeff_eq_hyp_48
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_hyp_35208 hV₁ hdim hO h_step_hyp_40508 hcs hV₂ hdim hO h_step_hyp_40508 hcs h_step_hyp_40950))
        have hfin : SchemesCurvesNs138 (𝟙 T.scheme)
            (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₂) j₂ h_lt_hyp_144) hb₂
              (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 (T.idealDef_138 L₂) j₂
                h_lt_hyp_144 (SchemesCurvesNs70.idealDef_6 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)
                (SchemesCurvesNs70.idealDef_294 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)
                (L (SchemesCurvesNs70.schemesCurvesDef_400 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)) h_eq_hyp_6436)).schemesCurvesDef_28
            (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 (T.idealDef_138 L₁) j₁ h_lt_hyp_454) hb₁
              (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 (T.idealDef_138 L₁) j₁
                h_lt_hyp_454 (SchemesCurvesNs70.idealDef_6 (T.idealDef_138 L₁) j₁ h_lt_hyp_454)
                (SchemesCurvesNs70.idealDef_294 (T.idealDef_138 L₁) j₁ h_lt_hyp_454)
                (L (SchemesCurvesNs70.schemesCurvesDef_400 (T.idealDef_138 L₁) j₁ h_lt_hyp_454)) h_step_hyp_42662)).schemesCurvesDef_28 := by
          rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1024 h_step_hyp_33202 hb₂ h_le_hyp_10634
            (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 (T.idealDef_138 L₂) j₂ h_lt_hyp_144
              (SchemesCurvesNs70.idealDef_6 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)
              (SchemesCurvesNs70.idealDef_294 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 (T.idealDef_138 L₂) j₂ h_lt_hyp_144)) h_eq_hyp_6436)]
          exact SchemesCurvesNs138.idealSchemeDef_78 core_arithmetic_exists_lem_630 _ hb₁ h_le_hyp_10634
        rw [he₁, he₂]
        simp only [SchemesCurvesNs430.schemes_curves_eq_lem_274]
        exact hfin
  · have h_le_hyp_9928 : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    exact SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_876 _ _ _
      (schemes_curves_eq_zero_lem_98 hres n L j₂ (T.idealDef_138 L₂) hV₂ hdim hO h_step_hyp_40508
        hj₂ h_le_hyp_9928)
      (schemes_curves_eq_zero_lem_98 hres n L j₁ (T.idealDef_138 L₁) hV₁ hdim hO h_step_hyp_40508
        hj₁ h_le_hyp_9928)

theorem schemes_curves_prop_lem_278
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u}) (h_coeff_eq_hyp_48 : SchemesCurvesNs70.IdealSurjStruct.{u})
    (n : ℕ) (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O)
    (h_step_hyp_22504 : ∀ (j : ℕ) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj) :
    SchemesCurvesNs70.SchemesCurvesStruct168 hres n L :=
  ⟨fun T hV hdim hO h_step_hyp_40508 L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_hyp_35208 hV₁ hV₂ =>
    schemes_curves_prop_lem_586 hres h_step_hyp_52744 hbc h_coeff_eq_hyp_48 n L O hL h_step_hyp_22504 T hV hdim hO h_step_hyp_40508
      L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_hyp_35208 hV₁ hV₂⟩

theorem schemes_curves_prop_lem_398
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u}) (h_coeff_eq_hyp_48 : SchemesCurvesNs70.IdealSurjStruct.{u})
    (n : ℕ) (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O)
    (h_step_hyp_22504 : ∀ (j : ℕ) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj) :
    SchemesCurvesNs544 (fun d => d ≤ n) fun j => (schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j :=
  SchemesCurvesNs70.schemes_curves_le_lem_144 hres n L
    (schemes_curves_prop_lem_278 hres h_step_hyp_52744 hbc h_coeff_eq_hyp_48 n L O hL h_step_hyp_22504)

end SchemesCurvesNs936

end
