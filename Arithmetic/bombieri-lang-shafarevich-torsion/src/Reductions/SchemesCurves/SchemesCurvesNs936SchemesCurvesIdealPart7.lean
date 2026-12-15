import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLtPred2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart20
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_ideal_lem_196
    (h_step_hyp_27386 : ∀ (S : SchemesCurvesNs932.{u}) (F : List S.scheme.IdealSheafData), S.CoreArithmeticModelNs →
      SchemesCurvesNs932.SchemesCurvesNs256 S.boundary F → (S.idealDef_138 F).CoreArithmeticModelNs)
    (T : SchemesCurvesNs932.{u}) (E' : List T.scheme.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 T.boundary E')
    (hV : (T.idealDef_138 E').CoreArithmeticModelNs) : T.CoreArithmeticModelNs := by
  have h_step_hyp_50662 : SchemesCurvesNs932.SchemesCurvesNs256 (T.idealDef_138 E').boundary T.boundary := h_step_hyp_35208.symm
  have h := h_step_hyp_27386 (T.idealDef_138 E') T.boundary hV h_step_hyp_50662
  have he : (T.idealDef_138 E').idealDef_138 T.boundary = T := SchemesCurvesNs932.schemes_curves_eq_lem_3952 T
  rwa [he] at h

private theorem schemes_curves_eq_of_ideal_lem_30 (S : SchemesCurvesNs932.{u})
    (E' : List S.scheme.IdealSheafData) (j : ℕ) (h_le_hyp_9772 : j < E'.length)
    (hj : j < S.boundary.length)
    (h_eq_hyp_5016 : E'.get ⟨j, h_le_hyp_9772⟩ = S.boundary.get ⟨j, hj⟩) :
    SchemesCurvesNs70.idealDef_124 (S.idealDef_138 E') j h_le_hyp_9772 = SchemesCurvesNs70.idealDef_124 S j hj := by
  rw [SchemesCurvesNs70.schemes_curves_eq_lem_3634 (S.idealDef_138 E') j h_le_hyp_9772,
    SchemesCurvesNs70.schemes_curves_eq_lem_3634 S j hj]
  exact congrArg (fun D => SchemesCurvesNs70.idealIdealSchemeDef_36 S.ideal S.mult D) h_eq_hyp_5016

private theorem schemes_curves_eq_lem_3524 (S : SchemesCurvesNs932.{u}) :
    SchemesCurvesNs70.idealDef_126 S = S.ideal := by
  unfold SchemesCurvesNs70.idealDef_126
  simp [Scheme.IdealSheafData.comap_id]

theorem ideal_prop_lem_100
    {hres : SchemesCurvesNs810.{u}} {hno : IsIdealSchemeEqPred10.{u}}
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres hno)
    (h_step_hyp_27386 : ∀ (S : SchemesCurvesNs932.{u}) (F : List S.scheme.IdealSheafData), S.CoreArithmeticModelNs →
      SchemesCurvesNs932.SchemesCurvesNs256 S.boundary F → (S.idealDef_138 F).CoreArithmeticModelNs) :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
        (E' : List (T.injDef K f).scheme.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary →
          ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs →
            SchemesCurvesNs70.idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
              (SchemesCurvesNs70.idealDef_124 T j hj).comap (schemesCurvesDef_180 T K f) := by
  intro T hV K iK h_step_hyp_42566 f E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV'
  have h_step_hyp_15584 : (T.injDef K f).CoreArithmeticModelNs :=
    schemes_curves_prop_of_ideal_lem_196 h_step_hyp_27386 (T.injDef K f) E' h_step_hyp_35208 hV'
  have hj' : j < (T.injDef K f).boundary.length := by
    have h := congrArg List.length h_step_hyp_61534
    rw [List.length_take, List.length_take] at h
    omega
  have h_eq_hyp_5016 : E'.get ⟨j, h_le_hyp_9772⟩ = (T.injDef K f).boundary.get ⟨j, hj'⟩ :=
    schemes_curves_eq_lem_1070 E' (T.injDef K f).boundary j h_step_hyp_61534 h_le_hyp_9772 hj'
  rw [schemes_curves_eq_of_ideal_lem_30 (T.injDef K f) E' j h_le_hyp_9772 hj' h_eq_hyp_5016]
  exact h_step_hyp_52744.prop_fld_2008 T hV K f h_step_hyp_15584 j hj hj'

theorem ideal_eq_lem_114 :
    ∀ (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.injDef K f).scheme.IdealSheafData),
      SchemesCurvesNs70.idealDef_126 ((T.injDef K f).idealDef_138 E') =
        (SchemesCurvesNs70.idealDef_126 T).comap (schemesCurvesDef_180 T K f) := by
  intro T K iK h_step_hyp_42566 f E'
  rw [schemes_curves_eq_lem_3524, schemes_curves_eq_lem_3524, SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_172]
  exact SchemesCurvesNs932.schemes_curves_eq_lem_98 T K f

end SchemesCurvesNs936
