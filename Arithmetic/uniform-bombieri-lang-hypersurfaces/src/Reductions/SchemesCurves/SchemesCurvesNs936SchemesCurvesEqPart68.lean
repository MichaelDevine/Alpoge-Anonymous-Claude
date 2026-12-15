import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart43
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct20
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart48
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

theorem schemes_curves_eq_of_ideal_lem_46 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (t : ℕ) :
    schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t := by
  show (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj (t + 1) ≫ T.schemesCurvesDef_52 =
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52)
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, Category.assoc]

theorem scheme_prop_of_ideal_lem_8 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)) :=
  schemes_curves_eq_of_closed_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t ht

namespace SchemesCurvesNs102

private theorem SchemesCurvesNs222.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (M : List β) (L : List α) (i : ℕ) (hi : i < L.length)
    (h : i < (L.map f ++ M).length) :
    (L.map f ++ M)[i]'h = f (L[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem computable_eq_lem_30 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred} {t : ℕ}
    (h_step_hyp_12018 : SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (ht : t < s.length) :
    SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr (t + 1) := by
  have hlen : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    schemes_curves_eq_of_ideal_lem_212 hres hno T j hj I₀ E₀ s hpr
  have val_fld_2040 : SchemesCurvesNs742 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t) :=
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).prop_fld_1030 t (by rw [hlen]; exact ht)
  have h_step_hyp_47474 : AlgebraicGeometry.IsNoetherian
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    schemes_curves_prop_of_ideal_lem_52 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have h_step_hyp_14666 : TopologicalSpace.NoetherianSpace
      ↥((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have h_step_hyp_11728 : AlgebraicGeometry.IsLocallyNoetherian
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have h_step_hyp_63326 : AlgebraicGeometry.IsNoetherian
      ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.obj (t + 1)) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s (t + 1) (by omega)
  have h_step_hyp_10476 : AlgebraicGeometry.IsLocallyNoetherian
      ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.obj (t + 1)) := inferInstance
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    h_step_hyp_12018.schemes_curves_prop_lem_534
  have h_step_hyp_48004 : SchemesCurvesBaseNs2 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) :=
    h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_80 hlift ht
  have h_step_hyp_22954 : SchemesCurvesBaseNs2 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ::
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) :=
    h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_160 hlift ht
  have h_scheme_hyp_20 : Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ≤
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t :=
    scheme_le_of_ideal_lem_2 hres hno T j hj I₀ E₀ s hpr t
  have h_scheme_hyp_34 : Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)) :=
    scheme_prop_of_ideal_lem_8 hres hno T j hj I₀ E₀ s hpr t ht
  have hps : schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t :=
    schemes_curves_eq_of_ideal_lem_46 hres hno T j hj I₀ E₀ s hpr t
  have h_step_hyp_38016 : AlgebraicGeometry.Smooth
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    schemes_curves_prop_lem_546 h_step_hyp_48004 val_fld_2040
  have h_step_hyp_25268 : AlgebraicGeometry.Smooth
      (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hps]; exact h_step_hyp_38016
  have h_step_hyp_40310 : SchemesCurvesNs108 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (t + 1)) := by
    rw [hps, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144]
    exact schemes_curves_prop_of_ideal_scheme_lem_112
      (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) val_fld_2040 h_step_hyp_12018.val_fld_2922 h_step_hyp_48004
  have h_lt_hyp_1074 : j < ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).length := h_step_hyp_12018.prop_fld_948
  have hidx : j < ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (t + 1)).length := by
    have h1 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).length = E₀.length + t :=
      SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240 _ _ _
    have h2 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (t + 1)).length
        = E₀.length + (t + 1) := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240 _ _ _
    omega
  have h_eq_hyp_5990 : j < (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).map
      (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t))).length := by
    rw [List.length_map]; exact h_lt_hyp_1074
  have hj2 : j < ((((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).map
        (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t))) ++
      [idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)]).length := by
    rw [List.length_append]
    omega
  have h_eq_hyp_5016 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (t + 1))[j]'hidx =
      Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [h_scheme_hyp_34, ← h_step_hyp_12018.val_fld_6688]
    refine (List.getElem_of_eq
      (SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144 (idealDef_220 hres hno T j hj I₀ E₀ s hpr) E₀ t) hidx).trans ?_
    exact SchemesCurvesNs222
      (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t))
      [idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)]
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t) j h_lt_hyp_1074 hj2
  have prop_fld_860 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).comap
      (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
    rw [schemes_curves_eq_of_ideal_lem_422 hres hno T j hj I₀ E₀ s hpr t]
    exact schemes_curves_eq_of_ideal_closed_lem_22
      (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
  have hA : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (t + 1)).eraseIdx j =
      List.map (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t))
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) ++
        [idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)] := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, List.eraseIdx_append_of_lt_length h_eq_hyp_5990, List.eraseIdx_map]
  have hB := schemes_curves_prop_of_ideal_closed_lem_18
    (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
    (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)
    (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1))
    (s.schemesCurvesDef_78 t)
    (schemes_curves_eq_lem_716 hres hno T j hj I₀ E₀ s hpr t) h_scheme_hyp_34
    (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) h_step_hyp_22954 h_scheme_hyp_20 val_fld_2040
  have h_step_hyp_34298 : List.map
      (fun D => D.comap (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1)))
      (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (t + 1)).eraseIdx j) =
      s.boundary (t + 1) := by
    rw [hA, hB, h_step_hyp_12018.val_fld_3246, prop_fld_860]
    exact (s.prop_fld_34 t ht).symm
  have h_le_hyp_2772 : ∀ l, l ≤ T.mult →
      idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ≤
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
    fun l hl => h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_386 h_step_hyp_48842 hm hV hlift ht l hl
  have hK' : ∀ l, l ≤ T.mult →
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
          idealDef_296 hres hno T j hj I₀ E₀ s hpr l (t + 1) =
        (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) := fun l hl =>
    SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_278 (idealDef_220 hres hno T j hj I₀ E₀ s hpr)
      (idealAbsDef_28 T.base T.schemesCurvesDef_52 l I₀) (T.mult - l) t
      (h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_86 h_step_hyp_48842 hm hV hlift ht l hl)
  refine ⟨?_, hidx, ?_, h_step_hyp_34298, h_step_hyp_40310, h_eq_hyp_5016, h_step_hyp_25268⟩
  · intro l hl i hi
    by_cases core_arithmetic_le_of_exp_norm_lem : i < t
    · exact h_step_hyp_12018.prop_fld_694 l hl i core_arithmetic_le_of_exp_norm_lem
    · have h_eq_hyp_2712 : i = t := by omega
      rw [h_eq_hyp_2712]
      exact h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_86       h_step_hyp_48842 hm hV hlift ht l hl
  · intro h_step_hyp_24084 h_step_hyp_33328 n hn
    have h_step_hyp_1700 : AlgebraicGeometry.Smooth
        (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1)) := h_step_hyp_24084
    have h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType
        (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1)) := h_step_hyp_33328
    have hest : ∀ m, m < T.mult →
        idealAbsDef_28 T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) m
            (idealDef_296 hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l ≤ m, idealAbsDef_16 T.base
            (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)) (m - l)
            (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hm'
      rw [schemes_curves_prop_of_ideal_lem_292]
      exact h_step_hyp_12018.val_le_of_poly_coeff_lem m hm'
    have key := schemes_curves_prop_of_ideal_scheme_lem_408
      T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t))
      (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j)
      h_step_hyp_22954 h_scheme_hyp_20 val_fld_2040 T.mult
      (fun l => idealDef_296 hres hno T j hj I₀ E₀ s hpr l t) h_le_hyp_2772 hest
      (fun l => idealDef_296 hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have h0 : idealAbsDef_28 T.base
          (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult (t + 1)) =
        idealAbsDef_28 T.base
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
            schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) n
          (idealDef_296 hres hno T j hj I₀ E₀ s hpr 0 (t + 1)) := by
      rw [schemes_curves_prop_of_ideal_lem_292]
      exact schemes_curves_eq_of_ideal_scheme_lem_1106
        (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1))
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
          schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) hps n _
    have h1 : (⨆ l ≤ n, idealAbsDef_16 T.base
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
            schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
          (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
            (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t))) (n - l)
          (idealDef_296 hres hno T j hj I₀ E₀ s hpr l (t + 1))) =
        ⨆ l ≤ n, idealAbsDef_16 T.base
          (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1))
          (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1))) (n - l)
          (idealDef_296 hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      rw [h_scheme_hyp_34]
      exact iSup_congr fun l => iSup_congr fun _ =>
        schemes_curves_eq_of_ideal_scheme_lem_506
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
            schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
          (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1)) hps.symm _ _ _
    exact le_trans (le_of_eq h0) (le_trans key (le_of_eq h1))

end SchemesCurvesNs102

end SchemesCurvesNs70

end SchemesCurvesNs936

end
