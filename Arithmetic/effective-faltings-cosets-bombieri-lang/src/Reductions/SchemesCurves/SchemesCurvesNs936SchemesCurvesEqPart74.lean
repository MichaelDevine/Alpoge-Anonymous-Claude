import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart35
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1666
import Reductions.SchemesCurves.SchemesCurvesNs936Irred26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart12
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeLeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs72
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart8
import Reductions.SchemesCurves.SchemesCurvesNs936ConvexMeasureLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart83
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_lem_3524 (T : SchemesCurvesNs932.{u}) :
    SchemesCurvesNs70.idealDef_126 T = T.ideal := by
  show T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal
  exact Scheme.IdealSheafData.comap_id _

private theorem schemes_curves_le_lem_218 (T : SchemesCurvesNs932.{u}) (h_mem_hyp_3058 : T.IsSchemesCurvesIffPred20) :
    ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞) := h_mem_hyp_3058

private theorem schemes_curves_prop_lem_1558 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) :
    ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult := by
  intro _
  exact h_step_hyp_40508

private theorem schemes_curves_prop_lem_1124 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (hlift : IdealSchemeStruct20.{u})
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (h_step_hyp_21460 : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs)
    (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred) :
    SchemesCurvesNs70.SchemesCurvesNs102 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
      (SchemesCurvesNs70.idealDef_74 T) s hpr s.length := by
  have h_step_hyp_22556 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 (SchemesCurvesNs70.idealDef_126 T) T.mult := by
    rw [schemes_curves_eq_lem_3524]
    exact h_step_hyp_40508
  have h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 (SchemesCurvesNs70.idealDef_74 T) := by
    rw [SchemesCurvesNs70.ideal_lt_lem_2]
    exact hV.val_fld_1686
  have h_le_hyp_9772 : j < (SchemesCurvesNs70.idealDef_74 T).length := by
    rw [SchemesCurvesNs70.ideal_lt_lem_2]
    exact hj
  have h_eq_hyp_5016 : (SchemesCurvesNs70.idealDef_74 T)[j]'h_le_hyp_9772 = T.boundary[j]'hj := by
    simp [SchemesCurvesNs70.ideal_lt_lem_2 T]
  have hlen : ((SchemesCurvesNs70.idealDef_74 T).eraseIdx j).length = T.boundary.length - 1 := by
    rw [SchemesCurvesNs70.ideal_lt_lem_2]
    simp [List.length_eraseIdx, hj]
  have h_step_hyp_56414 : List.take (T.boundary.length - 1) ((SchemesCurvesNs70.idealDef_74 T).eraseIdx j)
      = (SchemesCurvesNs70.idealDef_74 T).eraseIdx j := by
    rw [← hlen, List.take_length]
  exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_104 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
    (SchemesCurvesNs70.idealDef_74 T) s hpr h_step_hyp_22556 hV.one_le_mult h_step_hyp_21460 hlift h_step_hyp_40588 h_le_hyp_9772 h_eq_hyp_5016
    h_step_hyp_56414 s.length le_rfl

theorem schemes_curves_prop_lem_162 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) : SchemesCurvesNs72 hres hno := by
  have hlift : IdealSchemeStruct20.{u} := ideal_eq_of_scheme_lem_78
  exact
    { prop_fld_764 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 h_step_hyp_21460 inst s hpr
        have := inst
        exact SchemesCurvesNs70.schemes_curves_prop_lem_662 hres hno hlift T hV
          (schemes_curves_le_lem_218 T h_mem_hyp_3058) (schemes_curves_prop_lem_1558 T hV h_step_hyp_40508) j hj IsConvexMeasureExistsPred82 h_step_hyp_21460 s hpr
      prop_fld_2188 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460 inst s hpr
        have := inst
        exact SchemesCurvesNs70.schemes_curves_prop_lem_1080 hres hno hlift T hV
          (schemes_curves_le_lem_218 T h_mem_hyp_3058) (schemes_curves_prop_lem_1558 T hV h_step_hyp_40508) j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460
          s hpr
          (schemes_curves_prop_lem_152 T hV j hj)
          (schemes_curves_prop_lem_1012 T hV j hj)
          (supp_subset_lem_22 T hV j hj)
          (ideal_eq_lem_96 T hV j hj)
          (SchemesCurvesNs70.supp_prop_lem_2 T j hj
            (SchemesCurvesNs70.schemes_curves_prop_lem_1302 T hV j hj))
      prop_fld_1320 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82
        exact SchemesCurvesNs70.schemes_curves_prop_lem_1464 T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82
      prop_fld_822 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 h_step_hyp_21460 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact schemes_curves_le_of_ideal_scheme_lem_12 T.base T.schemesCurvesDef_52 T.ideal T.mult T.boundary
          (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) s hpr)
          (SchemesCurvesNs70.schemes_curves_prop_lem_662 hres hno hlift T hV
            (schemes_curves_le_lem_218 T h_mem_hyp_3058) (schemes_curves_prop_lem_1558 T hV h_step_hyp_40508) j hj IsConvexMeasureExistsPred82 h_step_hyp_21460
            s hpr)
          (schemes_curves_le_lem_218 T h_mem_hyp_3058) i
          (by rw [SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_212]; exact hi) x
      prop_fld_1598 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact schemes_curves_le_of_ideal_scheme_lem_12 T.base T.schemesCurvesDef_52 T.ideal T.mult T.boundary
          (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
            (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr))
          (SchemesCurvesNs70.schemes_curves_prop_lem_1080 hres hno hlift T hV
            (schemes_curves_le_lem_218 T h_mem_hyp_3058) (schemes_curves_prop_lem_1558 T hV h_step_hyp_40508) j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460
            s hpr
            (schemes_curves_prop_lem_152 T hV j hj)
            (schemes_curves_prop_lem_1012 T hV j hj)
            (supp_subset_lem_22 T hV j hj)
            (ideal_eq_lem_96 T hV j hj)
            (SchemesCurvesNs70.supp_prop_lem_2 T j hj
              (SchemesCurvesNs70.schemes_curves_prop_lem_1302 T hV j hj)))
          (schemes_curves_le_lem_218 T h_mem_hyp_3058) i
          (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1514, SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_212]; exact hi) x
      schemes_curves_prop_of_ideal_lem_310 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 h_step_hyp_21460 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.val_fld_6262
        have h_step_hyp_12018 := schemes_curves_prop_lem_1124 hres hno hlift T hV h_step_hyp_40508 j hj h_step_hyp_21460 s hpr
        exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_310 hres hno T j hj s hpr
          (fun i hi => h_step_hyp_12018.schemes_curves_prop_of_ideal_lem_354 i hi) hempty
      schemes_curves_prop_lem_1484 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.val_fld_6262
        obtain ⟨U₀, hU, hsupp, h_step_hyp_33086, hinv⟩ :=
          SchemesCurvesNs70.schemes_curves_prop_lem_1332 hres hno hlift T hV
            (schemes_curves_le_lem_218 T h_mem_hyp_3058) (schemes_curves_prop_lem_1558 T hV h_step_hyp_40508) j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460
            s hpr
            (schemes_curves_prop_lem_152 T hV j hj)
            (schemes_curves_prop_lem_1012 T hV j hj)
            (supp_subset_lem_22 T hV j hj)
            (ideal_eq_lem_96 T hV j hj)
            (SchemesCurvesNs70.supp_prop_lem_2 T j hj
              (SchemesCurvesNs70.schemes_curves_prop_lem_1302 T hV j hj))
        exact SchemesCurvesNs70.schemes_curves_prop_lem_1484 hres hno T j hj hb s hpr
          (fun i hi => (hinv s.length le_rfl).schemes_curves_prop_of_ideal_lem_354 i hi)
          (SchemesCurvesNs70.schemes_curves_prop_lem_1396 hres hno T j hj hb s hpr) hempty
      prop_fld_1376 := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact schemes_curves_prop_of_closed_scheme_lem_22 hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      prop_fld_482 := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact schemes_curves_prop_of_closed_scheme_lem_66 hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      prop_fld_1474 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 h_step_hyp_21460 inst s hpr i hi
        have := inst
        exact SchemesCurvesNs70.schemes_curves_prop_lem_1640 hres hno hlift T hV
          (schemes_curves_le_lem_218 T h_mem_hyp_3058) (schemes_curves_prop_lem_1558 T hV h_step_hyp_40508) j hj IsConvexMeasureExistsPred82 h_step_hyp_21460
          s hpr i hi
      prop_fld_884 := by
        intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460 inst s hpr i hi
        have := inst
        exact SchemesCurvesNs70.schemes_curves_prop_lem_1160 hres hno hlift T hV
          (schemes_curves_le_lem_218 T h_mem_hyp_3058) (schemes_curves_prop_lem_1558 T hV h_step_hyp_40508) j hj IsConvexMeasureExistsPred82 hb h_step_hyp_21460
          s hpr
          (schemes_curves_prop_lem_152 T hV j hj)
          (schemes_curves_prop_lem_1012 T hV j hj)
          (supp_subset_lem_22 T hV j hj)
          (ideal_eq_lem_96 T hV j hj)
          (SchemesCurvesNs70.supp_prop_lem_2 T j hj
            (SchemesCurvesNs70.schemes_curves_prop_lem_1302 T hV j hj))
          i hi
      prop_fld_2008 := by
        intro T hV L _ _ f hV' j hj hj'
        exact schemes_curves_eq_lem_1200 T hV L f hV' j hj hj'
      prop_fld_798 := by
        intro T hV Y q h _ hq hV' j hj hj'
        exact schemes_curves_eq_of_scheme_lem_12 T hV Y q h hq hV' j hj hj'
      schemes_curves_prop_of_ideal_lem_230 := by
        intro T hV j hj J hm polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_31246
        exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_230 T hV j hj J hm polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_31246 }

end SchemesCurvesNs936

end
