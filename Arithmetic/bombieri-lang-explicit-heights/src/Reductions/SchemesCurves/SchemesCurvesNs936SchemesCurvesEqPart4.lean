import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_lem_576 (hres : SchemesCurvesNs810.{u})
    (L : SchemesCurvesNs54.{u}) (j : ℕ) (T : SchemesCurvesNs932.{u}) :
    (schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T =
      SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T (fun S _ => L S) j := by
  rw [SchemesCurvesNs706.core_arithmetic_eq_lem_25016]
  rfl

private theorem supp_nonempty_of_ideal_closed_lem {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsClosedImmersion f) (J : X.IdealSheafData)
    (h : ((J.support : Set ↥X)).Nonempty) :
    (((idealSchemeIdealDef_14 f J).support : Set ↥Y)).Nonempty := by
  have := hf
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ Set.range ⇑J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z, -⟩ := hmem
  refine ⟨(J.subschemeι ≫ f) z, ?_⟩
  rw [schemes_curves_eq_of_ideal_scheme_lem_714, Scheme.Hom.support_ker]
  exact subset_closure (Set.mem_range_self z)

theorem SchemesCurvesNs70.schemes_curves_exists_lem_228 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (L : SchemesCurvesNs54.{u}) (j : ℕ) (T : SchemesCurvesNs932.{u})
    [IsNoetherian T.scheme]
    (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ (∅ : Set ↥T.scheme)) :
    (SchemesCurvesNs70.idealDef_124 T j hj = ⊤ ∧
        ∃ hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
            (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430.IsSuppSchemeLtPred,
          ∃ h_step_hyp_17616 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)
                (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr).SchemesCurvesNs808
              T.schemesCurvesDef_52 T.ideal T.mult T.boundary,
            ∀ artin_galois_eq_lem_782 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)
                (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr).SchemesCurvesNs808
              T.schemesCurvesDef_52 T.ideal T.mult T.boundary,
              SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T (fun S _ => L S) j =
                ((SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                    (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)
                    (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr).idealSchemeDef_92
                  T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138) ∨
      (SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ ∧
        ∃ hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj),
          ∃ hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
              (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430.IsSuppSchemeLtPred,
            ∃ h_step_hyp_17616 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                  (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
                  (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr)).SchemesCurvesNs808
                T.schemesCurvesDef_52 T.ideal T.mult T.boundary,
              ∀ artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                  (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
                  (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr)).SchemesCurvesNs808
                T.schemesCurvesDef_52 T.ideal T.mult T.boundary,
                SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T (fun S _ => L S) j =
                  ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                      (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
                        (SchemesCurvesNs70.idealDef_6 T j hj)
                        (SchemesCurvesNs70.idealDef_294 T j hj)
                        (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr)).idealSchemeDef_92
                    T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138) := by
  have h_eq_hyp_4042 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
  by_cases IsConvexMeasureExistsPred82 : SchemesCurvesNs70.idealDef_124 T j hj = ⊤
  · have hvalid := h_step_hyp_52744.prop_fld_1954 T hV hO hD j hj IsConvexMeasureExistsPred82
    have hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430.IsSuppSchemeLtPred :=
      h_step_hyp_52744.prop_fld_1254 (SchemesCurvesNs70.schemesCurvesDef_760 T j hj) hvalid hvalid.one_le_mult
        (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))
    refine Or.inl ⟨IsConvexMeasureExistsPred82, hpr,
      h_step_hyp_52744.prop_fld_764 T hV hO hD j hj IsConvexMeasureExistsPred82 hvalid
        (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr, ?_⟩
    intro artin_galois_eq_lem_782
    exact SchemesCurvesNs70.schemes_curves_prop_lem_1466 hres
      schemes_curves_eq_lem_3704 T (fun S _ => L S) j hj hcs IsConvexMeasureExistsPred82
      ⟨h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV h_eq_hyp_4042 j hj (SchemesCurvesNs70.idealDef_126 T)
        (SchemesCurvesNs70.idealDef_74 T), inferInstance⟩ hpr artin_galois_eq_lem_782
  · have hb := h_step_hyp_52744.schemes_curves_prop_lem_1190 T hV j hj
    have hvalid := h_step_hyp_52744.prop_fld_1320 T hV hO hD j hj IsConvexMeasureExistsPred82
    have hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430.IsSuppSchemeLtPred :=
      h_step_hyp_52744.prop_fld_1254 (SchemesCurvesNs70.schemesCurvesDef_400 T j hj) hvalid hvalid.one_le_mult
        (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))
    refine Or.inr ⟨IsConvexMeasureExistsPred82, hb, hpr,
      h_step_hyp_52744.prop_fld_2188 T hV hO hD j hj IsConvexMeasureExistsPred82 hb hvalid
        (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr, ?_⟩
    intro artin_galois_eq_lem_782
    exact SchemesCurvesNs70.schemes_curves_prop_lem_1186 hres
      schemes_curves_eq_lem_3704 T (fun S _ => L S) j hj hcs IsConvexMeasureExistsPred82 hb
      ⟨h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV h_eq_hyp_4042 j hj (SchemesCurvesNs70.idealDef_6 T j hj)
        (SchemesCurvesNs70.idealDef_294 T j hj), inferInstance⟩ hpr artin_galois_eq_lem_782

theorem SchemesCurvesNs70.schemes_curves_lt_lem_18 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length) :
    ∀ i < (SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T
        (fun S _ => L S) j).length,
      (((SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T
          (fun S _ => L S) j).center i).support :
        Set ↥((SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T
          (fun S _ => L S) j).IsAbsEqPred4 i)).Nonempty := by
  have := SchemesCurvesNs70.schemes_curves_prop_lem_508 T hV
  by_cases hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [SchemesCurvesNs70.schemes_curves_eq_lem_2146 hres schemes_curves_eq_lem_3704 T
      (fun S _ => L S) j hj hcs]
    intro i hi
    rw [schemes_curves_eq_zero_of_ideal_scheme_lem_4] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · have h_eq_hyp_4042 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases SchemesCurvesNs70.schemes_curves_exists_lem_228 hres h_step_hyp_52744 L j T hV hj hO hD hcs with
      ⟨IsConvexMeasureExistsPred82, hpr, artin_galois_eq_lem_782, heq⟩ | ⟨IsConvexMeasureExistsPred82, hb, hpr, artin_galois_eq_lem_782, heq⟩
    · have hvalid := h_step_hyp_52744.prop_fld_1954 T hV hO hD j hj IsConvexMeasureExistsPred82
      have h_val_hyp_70 : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).dim < n :=
        lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV h_eq_hyp_4042 j hj
          (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)) hdim
      have hlen : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)
          (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr).length
          = (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).length := by
        have h := schemes_curves_eq_of_closed_supp_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
          hres schemes_curves_eq_lem_3704 hpr
        calc (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
              (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)
              (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr).length
            = (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
                (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430.length := h
          _ = (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).length :=
              SchemesCurvesDataNs.schemes_curves_eq_lem_2732 _
      rw [heq artin_galois_eq_lem_782]
      intro i hi
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562, SchemesCurvesNs430.schemes_curves_eq_lem_3320, hlen] at hi
      have h_exists_hyp_110 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
            (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)
            (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr).center i
          = idealSchemeIdealDef_14 (closedSuppDef_2 (T.boundary.get ⟨j, hj⟩).subschemeι
              (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
                (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
              hres schemes_curves_eq_lem_3704 hpr i)
            ((L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).center i) := by
        have h := schemes_curves_eq_of_closed_supp_lem_12 (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
          hres schemes_curves_eq_lem_3704 hpr i
        simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2814] at h
        exact h
      simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2120, SchemesCurvesNs430.schemes_curves_eq_lem_3296, h_exists_hyp_110]
      exact supp_nonempty_of_ideal_closed_lem _
        (closed_prop_of_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
          hres schemes_curves_eq_lem_3704 hpr i) _
        (hL.center_nonempty (SchemesCurvesNs70.schemesCurvesDef_760 T j hj) hvalid h_val_hyp_70 i hi)
    · have hvalid := h_step_hyp_52744.prop_fld_1320 T hV hO hD j hj IsConvexMeasureExistsPred82
      have h_val_hyp_70 : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).dim < n :=
        lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV h_eq_hyp_4042 j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)) hdim
      have hlen : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
          (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr).length
          = (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).length := by
        have h := schemes_curves_eq_of_closed_supp_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
          hres schemes_curves_eq_lem_3704 hpr
        calc (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
              (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr).length
            = (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
                (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430.length := h
          _ = (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).length :=
              SchemesCurvesDataNs.schemes_curves_eq_lem_2732 _
      rw [heq artin_galois_eq_lem_782]
      intro i hi
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562, SchemesCurvesNs430.schemes_curves_eq_lem_3320,
        SchemesCurvesNs430.schemes_curves_eq_lem_1514, hlen] at hi
      simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2120, SchemesCurvesNs430.schemes_curves_eq_lem_3296]
      cases i with
      | zero =>
        rw [SchemesCurvesNs430.schemes_curves_eq_lem_108]
        refine Set.nonempty_iff_ne_empty.mpr ?_
        intro hE
        exact IsConvexMeasureExistsPred82 ((Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 _).mpr hE)
      | succ k =>
        rw [SchemesCurvesNs430.scheme_eq_lem_2]
        have hk : k < (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).length := Nat.lt_of_succ_lt_succ hi
        have h_exists_hyp_110 : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
              (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr).center k
            = idealSchemeIdealDef_14 (closedSuppDef_2 (T.boundary.get ⟨j, hj⟩).subschemeι
                (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
                  (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
                hres schemes_curves_eq_lem_3704 hpr k)
              ((L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).center k) := by
          have h := schemes_curves_eq_of_closed_supp_lem_12 (T.boundary.get ⟨j, hj⟩).subschemeι
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
            hres schemes_curves_eq_lem_3704 hpr k
          simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2814] at h
          exact h
        rw [h_exists_hyp_110]
        exact supp_nonempty_of_ideal_closed_lem _
          (closed_prop_of_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
            hres schemes_curves_eq_lem_3704 hpr k) _
          (hL.center_nonempty (SchemesCurvesNs70.schemesCurvesDef_400 T j hj) hvalid h_val_hyp_70 k hk)

theorem SchemesCurvesNs70.schemes_curves_eq_lem_3370 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (n : ℕ) (L : SchemesCurvesNs54.{u}) (j : ℕ) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length) :
    ∀ i ≤ (SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T (fun S _ => L S) j).length,
      ∀ x : ↥((SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T
          (fun S _ => L S) j).IsAbsEqPred4 i),
        idealIdealDef_62 ((SchemesCurvesNs70.matrix_linear_eq_lem_192 hres schemes_curves_eq_lem_3704 T
          (fun S _ => L S) j).ideal i) x ≤ (T.mult : ℕ∞) := by
  have := SchemesCurvesNs70.schemes_curves_prop_lem_508 T hV
  by_cases hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [SchemesCurvesNs70.schemes_curves_eq_lem_2146 hres schemes_curves_eq_lem_3704 T
      (fun S _ => L S) j hj hcs]
    intro i hi x
    rw [schemes_curves_eq_zero_of_ideal_scheme_lem_4] at hi
    have matrix_linear_eq_zero_lem_1390 : i = 0 := Nat.le_zero.mp hi
    subst matrix_linear_eq_zero_lem_1390
    have coreArithmeticDef_2274 : (idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).ideal 0
        = T.ideal := by
      rw [SchemesCurvesNs590.matrix_linear_eq_zero_of_mvpoly_poly_lem_48]
      exact Scheme.IdealSheafData.comap_id _
    rw [coreArithmeticDef_2274]
    exact (T.schemes_curves_le_lem_36.mp hO) x
  · rcases SchemesCurvesNs70.schemes_curves_exists_lem_228 hres h_step_hyp_52744 L j T hV hj hO hD hcs with
      ⟨IsConvexMeasureExistsPred82, hpr, artin_galois_eq_lem_782, heq⟩ | ⟨IsConvexMeasureExistsPred82, hb, hpr, artin_galois_eq_lem_782, heq⟩
    · have hvalid := h_step_hyp_52744.prop_fld_1954 T hV hO hD j hj IsConvexMeasureExistsPred82
      have hlen : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)
          (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr).length
          = (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).length := by
        have h := schemes_curves_eq_of_closed_supp_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
          hres schemes_curves_eq_lem_3704 hpr
        calc (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
              (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T)
              (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr).length
            = (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
                (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430.length := h
          _ = (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).length :=
              SchemesCurvesDataNs.schemes_curves_eq_lem_2732 _
      rw [heq artin_galois_eq_lem_782]
      intro i hi x
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562, SchemesCurvesNs430.schemes_curves_eq_lem_3320, hlen] at hi
      simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2166, SchemesCurvesNs430.schemes_curves_eq_lem_3498]
      exact h_step_hyp_52744.prop_fld_822 T hV hO hD j hj IsConvexMeasureExistsPred82 hvalid
        (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) hpr i hi x
    · have hvalid := h_step_hyp_52744.prop_fld_1320 T hV hO hD j hj IsConvexMeasureExistsPred82
      have hlen : (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
          (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
          (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr).length
          = (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).length := by
        have h := schemes_curves_eq_of_closed_supp_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430
          hres schemes_curves_eq_lem_3704 hpr
        calc (SchemesCurvesNs70.idealDef_220 hres schemes_curves_eq_lem_3704 T j hj
              (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj)
              (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr).length
            = (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
                (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj))).toSchemesCurvesNs430.length := h
          _ = (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)).length :=
              SchemesCurvesDataNs.schemes_curves_eq_lem_2732 _
      rw [heq artin_galois_eq_lem_782]
      intro i hi x
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562, SchemesCurvesNs430.schemes_curves_eq_lem_3320,
        SchemesCurvesNs430.schemes_curves_eq_lem_1514, hlen] at hi
      simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2166, SchemesCurvesNs430.schemes_curves_eq_lem_3498]
      exact h_step_hyp_52744.prop_fld_1598 T hV hO hD j hj IsConvexMeasureExistsPred82 hb hvalid
        (L (SchemesCurvesNs70.schemesCurvesDef_400 T j hj)) hpr i hi x

theorem schemes_curves_eq_zero_lem_98 (hres : SchemesCurvesNs810.{u})
    (n : ℕ) (L : SchemesCurvesNs54.{u}) (j : ℕ) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_33726 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length = 0 := by
  rw [schemes_curves_eq_lem_576,
    SchemesCurvesNs70.schemes_curves_eq_lem_2146 hres schemes_curves_eq_lem_3704 T
      (fun S _ => L S) j hj hcs]
  exact schemes_curves_eq_zero_of_ideal_scheme_lem_4 T.schemesCurvesDef_52 T.ideal T.mult T.boundary

theorem supp_lt_lem_14 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length) :
    ∀ i < ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length,
      ((((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).center i).support :
        Set ↥(((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).IsAbsEqPred4 i)).Nonempty := by
  rw [schemes_curves_eq_lem_576]
  exact SchemesCurvesNs70.schemes_curves_lt_lem_18 hres h_step_hyp_52744 n L O hL j T hV hdim hO hD hj

theorem schemes_curves_le_lem_76 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (n : ℕ) (L : SchemesCurvesNs54.{u}) (j : ℕ) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (hD : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length) :
    ∀ i ≤ ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).length,
      ∀ x : ↥(((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).IsAbsEqPred4 i),
        idealIdealDef_62 (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).ideal i) x ≤ (T.mult : ℕ∞) := by
  rw [schemes_curves_eq_lem_576]
  exact SchemesCurvesNs70.schemes_curves_eq_lem_3370 hres h_step_hyp_52744 n L j T hV hdim hO hD hj

end SchemesCurvesNs936

end
