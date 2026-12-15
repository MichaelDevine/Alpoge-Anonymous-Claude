import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs838
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1666
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart64
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLtPred2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart22
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart7
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart74
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeSchemeStruct6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeLeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart41
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart20
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs72
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart78
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqClosed
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart14
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem ideal_eq_lem_22 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := ideal_eq_lem_96 T hV j hj
  refine ⟨J, ?_⟩
  rw [mul_comm]
  exact matrix_eq_zero_lem_168

private theorem schemes_curves_eq_lem_2724 : IsIdealSuppSchemeEqPred.{u} := by
  delta IsIdealSuppSchemeEqPred
  exact fun T hT X' π Z hπ x' hx' A =>
    schemes_curves_eq_of_ideal_supp_lem_22 T hT Z X' π hπ x' hx' A

private theorem schemes_curves_prop_lem_1506 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704) :
    SchemesCurvesNs70.SchemeIdealSurjStruct.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ideal_surj_scheme_ne_lem
  · intro T hV Y q h inst hq m
    exact SchemesCurvesNs70.schemes_curves_eq_of_scheme_lem_450 T hV Y q h hq m
  · exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_scheme_lem_528
  · exact SchemesCurvesNs70.schemes_curves_prop_of_scheme_lem_814
  · exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_396 ideal_eq_lem_22 schemes_curves_prop_lem_1190
  · exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_374 ideal_eq_lem_22
      schemes_curves_prop_lem_1190
  · exact SchemesCurvesNs70.ideal_scheme_lt_lem h_step_hyp_52744

private theorem schemes_curves_prop_lem_408 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704) :
    IdealStruct66.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact schemes_curves_eq_of_ideal_lem_376 T hV K f E' m
  · exact schemes_curves_prop_lem_422
  · exact surj_prop_lem_4
  · exact ideal_prop_lem_100 h_step_hyp_52744 SchemesCurvesNs932.schemes_curves_eq_lem_3484

private theorem schemes_curves_eq_lem_3450 : SchemesCurvesNs70.IdealSchemeStruct46.{u} := by
  refine ⟨ideal_scheme_eq_lem_44, ideal_ne_lem_38, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' h_le_hyp_9772 hD I₀ E₀ I₀' h_step_hyp_24462 hI hE
    obtain ⟨E'', e, hs, artin_galois_eq_lem_9628, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ :=
      SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_390 T j hj K f E' h_le_hyp_9772 hD I₀ E₀ I₀' h_step_hyp_24462 hI hE
    exact ⟨E'', e, hs, artin_galois_eq_lem_9628, h1.symm, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩
  · intro T K inst1 inst2 f E'
    exact ideal_eq_lem_114 T K f E'
  · intro T j hj K inst1 inst2 f E' h_step_hyp_35208 h_step_hyp_61534 h_le_hyp_9772
    exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_324 T j hj K f E' h_step_hyp_35208 h_step_hyp_61534 h_le_hyp_9772
  · intro T hV hO j hj K inst1 inst2 f E' h_step_hyp_35208 h_le_hyp_9772 h_step_hyp_61534 hV' hpre
    exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_56 ideal_eq_lem_22 schemes_curves_prop_lem_1190 T hV
      hO j hj K f E' h_step_hyp_35208.symm h_le_hyp_9772 h_step_hyp_61534 hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' h_step_hyp_35208 h_le_hyp_9772 h_step_hyp_61534 hV' hpre
    exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_122 ideal_eq_lem_22 schemes_curves_prop_lem_1190 T hV hO
      j hj K f E' h_step_hyp_35208.symm h_le_hyp_9772 h_step_hyp_61534 hV' hpre

private theorem schemes_curves_eq_lem_544 : SchemesCurvesNs70.SchemeSchemeStruct6.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_130 ideal_eq_lem_22
      schemes_curves_prop_lem_1190 T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_32 ideal_eq_lem_22
      schemes_curves_prop_lem_1190 T hV j hj Y h htop

private theorem schemes_curves_prop_lem_550 (hres : SchemesCurvesNs810.{u}) :
    SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact SchemesCurvesNs70.supp_prop_lem_2 T j hj
      (SchemesCurvesNs70.schemes_curves_prop_lem_1302 T hV j hj)
  · intro T inst j hj s hpr artin_galois_eq_lem_782
    exact SchemesCurvesNs70.scheme_eq_lem_322 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782
  · intro T inst j hj hb s hpr artin_galois_eq_lem_782
    exact SchemesCurvesNs70.schemes_curves_prop_lem_636 hres schemes_curves_eq_lem_3704 T j hj hb s hpr
      artin_galois_eq_lem_782
  · intro T hV j hj S
    exact SchemesCurvesNs70.schemes_curves_prop_lem_1582 T hV j hj S
  · intro T inst j hj s hpr artin_galois_eq_lem_782 t ht
    exact SchemesCurvesNs70.schemes_curves_subset_lem_14 hres schemes_curves_eq_lem_3704 T j hj s hpr
      artin_galois_eq_lem_782 t ht
  · intro T inst j hj hb s hpr artin_galois_eq_lem_782 t ht
    exact SchemesCurvesNs70.schemes_curves_prop_lem_932 hres schemes_curves_eq_lem_3704 T j hj hb s
      hpr artin_galois_eq_lem_782 t ht
  · intro T hV
    exact SchemesCurvesNs70.schemes_curves_le_lem_206 T hV
  · intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj hpre polynomial_rings_le_of_mvpoly_poly_lem_152 inst s hpr artin_galois_eq_lem_782 t ht
    exact SchemesCurvesNs70.schemes_curves_prop_lem_1504 hres schemes_curves_eq_lem_3704 T hV
      h_mem_hyp_3058 h_step_hyp_40508 j hj hpre polynomial_rings_le_of_mvpoly_poly_lem_152 s hpr artin_galois_eq_lem_782 t ht
  · intro T hV h_mem_hyp_3058 h_step_hyp_40508 j hj coeff_ne_zero_of_val_lem hb polynomial_rings_le_of_mvpoly_poly_lem_152 inst s hpr artin_galois_eq_lem_782 t ht
    exact SchemesCurvesNs70.schemes_curves_prop_lem_232 hres schemes_curves_eq_lem_3704
      schemes_curves_eq_lem_2724 T hV h_mem_hyp_3058 j hj hb polynomial_rings_le_of_mvpoly_poly_lem_152 s hpr artin_galois_eq_lem_782
      (fun t _ => SchemesCurvesNs70.schemes_curves_prop_of_ideal_lem_126 hres
        schemes_curves_eq_lem_3704 T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
        (SchemesCurvesNs70.idealDef_294 T j hj) s hpr t) t ht
  · intro T inst j hj s hpr artin_galois_eq_lem_782 t
    exact SchemesCurvesNs70.schemes_curves_eq_lem_3132 hres schemes_curves_eq_lem_3704 T j hj s hpr artin_galois_eq_lem_782 t
  · intro T inst j hj hb s hpr artin_galois_eq_lem_782 t
    exact SchemesCurvesNs70.schemes_curves_prop_lem_266 hres schemes_curves_eq_lem_3704 T j hj hb s hpr artin_galois_eq_lem_782 t
  · intro X Y f inst I
    exact supp_subset_of_scheme_lem I.subschemeι f
  · intro T hV j hj
    exact SchemesCurvesNs70.supp_subset_lem_18 T j hj

private theorem schemes_curves_prop_lem_1050 (hres : SchemesCurvesNs810.{u}) :
    SchemesCurvesNs972 hres schemes_curves_eq_lem_3704 :=
  (schemes_curves_prop_lem_162 hres schemes_curves_eq_lem_3704).schemes_curves_prop_lem_14

theorem schemes_curves_prop_lem_466 (hres : SchemesCurvesNs810.{u}) :
    SchemesCurvesNs70.SchemesCurvesNs838 hres := by
  have h_norm_lt_hyp_26 := schemes_curves_prop_lem_1050 hres
  have h_step_hyp_52744 := h_norm_lt_hyp_26.toConvexMeasureNs1966
  refine
    { val_fld_4784 := ?_
      baseChange := schemes_curves_prop_lem_1506 hres h_step_hyp_52744
      val_fld_1592 := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      val_fld_396 := schemes_curves_eq_lem_544
      core_arithmetic_eq_lem_12248 := schemes_curves_prop_lem_408 hres h_step_hyp_52744
      schemes_curves_eq_lem_2612 := SchemesCurvesNs70.schemes_curves_eq_lem_2612
      val_fld_5748 := schemes_curves_eq_lem_3450
      core := h_norm_lt_hyp_26
      val_fld_436 := schemes_curves_prop_lem_550 hres }
  intro L j T hV hj Y q h inst hq E' hV' coeff_ne_zero_of_val_lem hempty B' hB'
  exact SchemesCurvesNs332.schemes_curves_prop_of_ideal_scheme_lem_476 hres L j T hV hj Y q h hq E' hV'
    coeff_ne_zero_of_val_lem hempty B' hB'

theorem schemes_curves_prop_lem_218 (hres : SchemesCurvesNs810.{u}) :
    SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704 :=
  (schemes_curves_prop_lem_466 hres).toConvexMeasureNs1966

theorem schemes_curves_le_lem_344 (hres : SchemesCurvesNs810.{u}) :
    ∀ (n : ℕ) (L O : SchemesCurvesNs54.{u}),
      SchemesCurvesNs734 (fun d => d < n) L O →
      ∀ (j : ℕ),
        SchemesCurvesNs880 (fun d => d ≤ n) j ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j) L :=
  schemes_curves_le_lem_444 hres (schemes_curves_prop_lem_466 hres)

theorem schemes_curves_le_lem_398 (hres : SchemesCurvesNs810.{u}) :
    ∀ (n : ℕ) (L O : SchemesCurvesNs54.{u}),
      SchemesCurvesNs734 (fun d => d < n) L O →
      SchemesCurvesNs544 (fun d => d ≤ n) fun j => (schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j :=
  schemes_curves_le_lem_282 hres (schemes_curves_prop_lem_466 hres)

end SchemesCurvesNs936
