import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLtPred2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeLt
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeSchemeStruct6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosed
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart15
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves586
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

structure SchemesCurvesNs838 (hres : SchemesCurvesNs810.{u}) : Prop where
  val_fld_4784 :
    ∀ (L : SchemesCurvesNs54.{u}) (j : ℕ) (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      j < T.boundary.length →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        h ≫ T.schemesCurvesDef_52 = q →
        ∀ (E' : List Y.IdealSheafData),
          ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
          (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty →
          IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult = ∅ →
          ∀ (B' : SchemesCurvesNs174 Y), B'.length = 0 →
            SchemesCurvesNs566 h B' (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174)
  baseChange : SchemeIdealSurjStruct.{u}
  val_fld_1592 : SchemeStruct10.{u}
  val_fld_396 : SchemeSchemeStruct6.{u}
  core_arithmetic_eq_lem_12248 : IdealStruct66.{u}
  schemes_curves_eq_lem_2612 : IdealSurjStruct.{u}
  val_fld_5748 : IdealSchemeStruct46.{u}
  core : SchemesCurvesNs972 hres schemes_curves_eq_lem_3704
  val_fld_436 : SchemesCurvesStruct116 hres schemes_curves_eq_lem_3704

theorem SchemesCurvesNs838.toConvexMeasureNs1966 {hres : SchemesCurvesNs810.{u}}
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs838 hres) :
    SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704 :=
  core_arithmetic_prop_lem_2620.core.toConvexMeasureNs1966

theorem SchemesCurvesNs838.schemes_curves_prop_lem_32 {hres : SchemesCurvesNs810.{u}}
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs838 hres) (L : SchemesCurvesNs54.{u}) (j : ℕ) :
    SchemesCurvesStruct266 hres L j :=
  schemes_curves_prop_of_ideal_scheme_lem_440 hres L j
    (fun T hV hj Y q h _ hq E' hV' hcs hcs' B' hB' =>
      core_arithmetic_prop_lem_2620.val_fld_4784 L j T hV hj Y q h hq E' hV' hcs hcs' B' hB')

theorem SchemesCurvesNs838.schemes_curves_le_lem_208 {hres : SchemesCurvesNs810.{u}}
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs838 hres) (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (_hL : SchemesCurvesNs734 (fun d => d < n) L O) :
    ∀ (j : ℕ) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty → IsSchemesCurvesPropPred6 hres L j T hV hj := by
  intro j T hV hj h_le_hyp_2000 hO hD hcs
  have : AlgebraicGeometry.IsNoetherian T.scheme := schemes_curves_prop_lem_508 T hV
  have h := schemes_curves_exists_lem_228 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 L j T hV hj hO hD hcs.ne_empty
  rcases h with ⟨IsConvexMeasureExistsPred82, hpr, artin_galois_eq_lem_782, core_arithmetic_exists_lem_630⟩ | ⟨IsConvexMeasureExistsPred82, hb, hpr, artin_galois_eq_lem_782, core_arithmetic_exists_lem_630⟩
  · exact Or.inl ⟨IsConvexMeasureExistsPred82, hpr, artin_galois_eq_lem_782, core_arithmetic_exists_lem_630 artin_galois_eq_lem_782⟩
  · exact Or.inr ⟨IsConvexMeasureExistsPred82, hb, hpr, artin_galois_eq_lem_782, core_arithmetic_exists_lem_630 artin_galois_eq_lem_782⟩

end SchemesCurvesNs70

private theorem schemes_curves_prop_lem_186
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u}) (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ) :
    SchemesCurvesNs70.IdealSurjSchemeStruct n L j := by
  constructor
  · intro T hV hdim hO h_step_hyp_40508 hj hcs Y q h _ _ hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 hZ'
    exact SchemesCurvesNs70.schemes_curves_prop_of_scheme_lem_866 hres h_step_hyp_52744 n L O hL j hbc T hV hdim hO h_step_hyp_40508
      hj hcs Y q h hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 hZ'
  · intro T hV hdim hO h_step_hyp_40508 hj hcs Y q h _ _ hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 hZ'
    exact SchemesCurvesNs70.schemes_curves_prop_of_scheme_lem_498 hres h_step_hyp_52744 n L O hL j hbc T hV hdim hO h_step_hyp_40508
      hj hcs Y q h hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs' IsConvexMeasureExistsPred82 hZ'

theorem schemes_curves_le_lem_444
    (hres : SchemesCurvesNs810.{u})
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs70.SchemesCurvesNs838 hres) :
    ∀ (n : ℕ) (L O : SchemesCurvesNs54.{u}),
      SchemesCurvesNs734 (fun d => d < n) L O →
      ∀ (j : ℕ),
        SchemesCurvesNs880 (fun d => d ≤ n) j ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j) L := by
  intro n L O hL j
  have h_step_hyp_16192 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj :=
    fun T hV hj hdim hO h_step_hyp_40508 hcs => core_arithmetic_prop_lem_2620.schemes_curves_le_lem_208 n L O hL j T hV hj hdim hO h_step_hyp_40508 hcs
  have h_step_hyp_30452 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅ → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj :=
    fun T hV hj hdim hO h_step_hyp_40508 hcs =>
      h_step_hyp_16192 T hV hj hdim hO h_step_hyp_40508 (Set.nonempty_iff_ne_empty.mpr hcs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV hdim hO h_step_hyp_40508 hj K _ _ f E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772
    have h_lt_hyp_196 : j < E'.length := h_le_hyp_9772
    exact SchemesCurvesNs70.schemes_curves_prop_lem_228 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 core_arithmetic_prop_lem_2620.baseChange
      core_arithmetic_prop_lem_2620.core_arithmetic_eq_lem_12248 core_arithmetic_prop_lem_2620.val_fld_5748 n L O hL j h_step_hyp_30452 T hV hdim hO h_step_hyp_40508 hj K f E' h_step_hyp_35208 h_step_hyp_61534
      hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_lt_hyp_196
  · intro T hV hdim hO h_step_hyp_40508 hj K _ _ f E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772
    have h_lt_hyp_196 : j < E'.length := h_le_hyp_9772
    exact SchemesCurvesNs70.schemes_curves_prop_lem_214 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966
      core_arithmetic_prop_lem_2620.baseChange core_arithmetic_prop_lem_2620.core_arithmetic_eq_lem_12248 core_arithmetic_prop_lem_2620.val_fld_5748 n L O hL j h_step_hyp_30452 T hV hdim hO h_step_hyp_40508 hj K f E'
      h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_lt_hyp_196
  · intro T hV hdim hO h_step_hyp_40508 hj i hi x
    exact schemes_curves_le_lem_76 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 n L j T hV hdim hO h_step_hyp_40508 hj i hi x
  · intro T hV hdim hO h_step_hyp_40508 hj i hi
    exact supp_lt_lem_14 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 n L O hL j T hV hdim hO h_step_hyp_40508
      hj i hi
  · intro T hV hdim hO h_step_hyp_40508 hj hm J h_mem_hyp_1362 h_step_hyp_18168 core_arithmetic_eq_of_has_deriv_lem
    exact schemes_curves_prop_of_ideal_lem_326 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 n L O hL j T hV hdim hO
      (fun _ => h_step_hyp_40508) hj hm J h_mem_hyp_1362 h_step_hyp_18168 core_arithmetic_eq_of_has_deriv_lem
  · intro T hV hdim hO h_step_hyp_40508 hj
    obtain ⟨D, b, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ :=
      ideal_exists_lem_6 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 core_arithmetic_prop_lem_2620.val_fld_436 n L O hL j T hV hdim hO
        h_step_hyp_40508 hj
    refine ⟨D, b, h1, h2, h3, h4, ?_, core_arithmetic_eq_lem_23628, ?_⟩
    · intro t ht hb
      exact h5 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
    · intro t ht hb
      exact h7 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
  · intro T hV hdim hO h_step_hyp_40508 hj Y q h _ hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772
    have h_lt_hyp_196 : j < E'.length := h_le_hyp_9772
    exact SchemesCurvesNs70.schemes_curves_prop_lem_314 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 core_arithmetic_prop_lem_2620.baseChange
      core_arithmetic_prop_lem_2620.val_fld_1592 n L j (core_arithmetic_prop_lem_2620.schemes_curves_prop_lem_32 L j)
      (schemes_curves_prop_lem_822 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 core_arithmetic_prop_lem_2620.baseChange
        core_arithmetic_prop_lem_2620.val_fld_396 n L O hL j)
      h_step_hyp_16192 T hV hdim hO h_step_hyp_40508 hj Y q h hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_lt_hyp_196
  · intro T hV hdim hO h_step_hyp_40508 hj Y q h _ _ hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772
    have h_lt_hyp_196 : j < E'.length := h_le_hyp_9772
    exact SchemesCurvesNs70.schemes_curves_prop_lem_382 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 core_arithmetic_prop_lem_2620.baseChange
      core_arithmetic_prop_lem_2620.val_fld_1592 n L j
      (schemes_curves_prop_lem_186 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 core_arithmetic_prop_lem_2620.baseChange n L O hL j)
      h_step_hyp_16192 T hV hdim hO h_step_hyp_40508 hj Y q h hq E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_lt_hyp_196
  · intro T hV hdim hO h_step_hyp_40508 hj hcs
    exact schemes_curves_eq_zero_lem_98 hres n L j T hV hdim hO h_step_hyp_40508 hj hcs

theorem schemes_curves_le_lem_282
    (hres : SchemesCurvesNs810.{u})
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs70.SchemesCurvesNs838 hres) :
    ∀ (n : ℕ) (L O : SchemesCurvesNs54.{u}),
      SchemesCurvesNs734 (fun d => d < n) L O →
      SchemesCurvesNs544 (fun d => d ≤ n) fun j => (schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j :=
  fun n L O hL =>
    schemes_curves_prop_lem_398 hres core_arithmetic_prop_lem_2620.toConvexMeasureNs1966 core_arithmetic_prop_lem_2620.baseChange core_arithmetic_prop_lem_2620.schemes_curves_eq_lem_2612
      n L O hL (core_arithmetic_prop_lem_2620.schemes_curves_le_lem_208 n L O hL)

end SchemesCurvesNs936

end
