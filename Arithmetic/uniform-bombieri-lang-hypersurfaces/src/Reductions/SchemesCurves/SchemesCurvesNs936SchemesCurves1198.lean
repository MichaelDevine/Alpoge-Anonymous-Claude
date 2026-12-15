import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart86
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs308

theorem schemes_curves_prop_lem_1198
    (hinv : IdealSchemeStruct56.{u}) (P Q : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u})
    (L L' : SchemesCurvesNs54.{u})
    (h_step_hyp_41082 : ∀ a b : ℕ, a < b → P b → Q a)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : SchemesCurvesNs734 Q L L')
    (log_height_le_lem_26 : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) L)
    (h_eq_hyp_2502 : SchemesCurvesNs356 hinv P A)
    (h_step_hyp_16692 : SchemesCurvesStruct248 hinv P A L) :
    SchemesCurvesNs436 P (schemesCurvesDef_776 hinv A) L := by
  refine
    { cert := ?_, base_change := ?_, val_fld_6256 := ?_, pushforward := ?_,
      order_le := ?_, center_nonempty := ?_, schemes_curves_prop_of_ideal_scheme_lem_80 := ?_, val_fld_6136 := ?_,
      val_fld_3690 := ?_, val_fld_4784 := ?_ }
  · intro T core_arithmetic_eq_lem_15176 hdim hO i hi
    exact schemes_curves_prop_lem_48 hinv P A L h_eq_hyp_2502 h_step_hyp_16692 T core_arithmetic_eq_lem_15176 hdim
      ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO) i hi
  · intro T core_arithmetic_eq_lem_15176 hdim hO K _ _ f E' h_step_hyp_35208 hV' hP' h_eq_hyp_4800
    have h_le_hyp_14824 : ∀ x : ↥((T.injDef K f).idealDef_138 E').scheme,
        idealIdealDef_62 ((T.injDef K f).idealDef_138 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (SchemesCurvesNs932.schemes_curves_le_lem_36 ((T.injDef K f).idealDef_138 E')).mp h_eq_hyp_4800 x
      rwa [SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_408, SchemesCurvesNs932.schemes_curves_eq_lem_1896] at h
    exact h_step_hyp_16692.base_change T core_arithmetic_eq_lem_15176 hdim ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO) K f E' h_step_hyp_35208 hV'
      hP' h_le_hyp_14824
  · intro T core_arithmetic_eq_lem_15176 hdim hO K _ _ f E' h_step_hyp_35208 hV' hP' h_eq_hyp_4800
    have h_le_hyp_14824 : ∀ x : ↥((T.injDef K f).idealDef_138 E').scheme,
        idealIdealDef_62 ((T.injDef K f).idealDef_138 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (SchemesCurvesNs932.schemes_curves_le_lem_36 ((T.injDef K f).idealDef_138 E')).mp h_eq_hyp_4800 x
      rwa [SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_408, SchemesCurvesNs932.schemes_curves_eq_lem_1896] at h
    exact h_step_hyp_16692.val_fld_6256 T core_arithmetic_eq_lem_15176 hdim ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO) K f E' h_step_hyp_35208
      hV' hP' h_le_hyp_14824
  · intro T core_arithmetic_eq_lem_15176 hdim hO h_step_hyp_21574 h_step_hyp_6248 Y q e _ hq polynomial_rings_eq_of_mvpoly_poly_lem_560 J h_lt_hyp_794 h_disjoint_hyp_26 hJi
    exact schemes_curves_prop_lem_526 hinv P Q A L L' h_eq_hyp_2502 h_step_hyp_16692 log_height_le_lem_26 polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_41082 T core_arithmetic_eq_lem_15176 hdim hO
      h_step_hyp_21574 h_step_hyp_6248 Y q e hq polynomial_rings_eq_of_mvpoly_poly_lem_560 J h_lt_hyp_794 h_disjoint_hyp_26 hJi
  · intro T core_arithmetic_eq_lem_15176 hdim hO i hi x
    exact schemes_curves_le_lem_18 hinv P A L h_step_hyp_16692 T core_arithmetic_eq_lem_15176 hdim ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO) i hi x
  · intro T core_arithmetic_eq_lem_15176 hdim hO i hi
    exact supp_nonempty_lem_2 hinv P A L h_eq_hyp_2502 h_step_hyp_16692 T core_arithmetic_eq_lem_15176 hdim
      ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO) i hi
  · intro T core_arithmetic_eq_lem_15176 hdim hO
    exact schemes_curves_prop_lem_318 hinv P A L h_eq_hyp_2502 h_step_hyp_16692 T core_arithmetic_eq_lem_15176 hdim
      ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO)
  · intro T core_arithmetic_eq_lem_15176 hdim hO Y q g _ hq E' h_step_hyp_35208 hV' hP' h_eq_hyp_4800
    have h_step_hyp_6248 : ((T.schemeDef_36 Y q g).idealDef_138 E').mult = T.mult :=
      (SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_408 (T.schemeDef_36 Y q g) E').trans
        (T.schemes_curves_eq_of_scheme_lem_958 Y q g)
    have h_le_hyp_14824 : ∀ x : ↥((T.schemeDef_36 Y q g).idealDef_138 E').scheme,
        idealIdealDef_62 ((T.schemeDef_36 Y q g).idealDef_138 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (SchemesCurvesNs932.schemes_curves_le_lem_36 ((T.schemeDef_36 Y q g).idealDef_138 E')).mp h_eq_hyp_4800 x
      rwa [h_step_hyp_6248] at h
    exact h_step_hyp_16692.val_fld_6136 T core_arithmetic_eq_lem_15176 hdim ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO) Y q g hq E' h_step_hyp_35208
      hV' hP' h_le_hyp_14824
  · intro T core_arithmetic_eq_lem_15176 hdim hO Y q g _ _ hq E' h_step_hyp_35208 hV' hP' h_eq_hyp_4800
    have h_step_hyp_6248 : ((T.schemeDef_36 Y q g).idealDef_138 E').mult = T.mult :=
      (SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_408 (T.schemeDef_36 Y q g) E').trans
        (T.schemes_curves_eq_of_scheme_lem_958 Y q g)
    have h_le_hyp_14824 : ∀ x : ↥((T.schemeDef_36 Y q g).idealDef_138 E').scheme,
        idealIdealDef_62 ((T.schemeDef_36 Y q g).idealDef_138 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (SchemesCurvesNs932.schemes_curves_le_lem_36 ((T.schemeDef_36 Y q g).idealDef_138 E')).mp h_eq_hyp_4800 x
      rwa [h_step_hyp_6248] at h
    exact h_step_hyp_16692.val_fld_3690 T core_arithmetic_eq_lem_15176 hdim ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO) Y q g hq
      E' h_step_hyp_35208 hV' hP' h_le_hyp_14824
  · intro T core_arithmetic_eq_lem_15176 hdim hO hemp
    exact schemes_curves_eq_zero_lem_160 hinv P A T core_arithmetic_eq_lem_15176 hdim
      ((SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp hO) hemp

theorem schemes_curves_le_lem_392
    (hinv : IdealSchemeStruct56.{u}) (n : ℕ) (A : ℕ → SchemesCurvesNs54.{u})
    (L L' : SchemesCurvesNs54.{u})
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : SchemesCurvesNs734 (fun d => d < n) L L')
    (log_height_le_lem_26 : ∀ j : ℕ, SchemesCurvesNs880 (fun d => d ≤ n) j (A j) L)
    (h_eq_hyp_2502 : SchemesCurvesNs356 hinv (fun d => d ≤ n) A)
    (h_step_hyp_16692 : SchemesCurvesStruct248 hinv (fun d => d ≤ n) A L) :
    SchemesCurvesNs436 (fun d => d ≤ n) (schemesCurvesDef_776 hinv A) L :=
  schemes_curves_prop_lem_1198 hinv (fun d => d ≤ n) (fun d => d < n) A L L'
    (fun _ _ hab hb => lt_of_lt_of_le hab hb) polynomial_rings_le_of_mvpoly_poly_lem_152 log_height_le_lem_26 h_eq_hyp_2502 h_step_hyp_16692

end SchemesCurvesNs308

end SchemesCurvesNs936
