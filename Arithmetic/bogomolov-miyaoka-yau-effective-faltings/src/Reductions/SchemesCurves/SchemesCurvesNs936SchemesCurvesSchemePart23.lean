import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart59
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs308

theorem schemes_curves_prop_of_scheme_lem_132
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u})
    (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : SchemesCurvesNs174 Y) (hn : n.length = 0)
    (hempty : IsIdealAbsIdealIffPred2 (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    SchemesCurvesNs566 φ n (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174 := by
  have : CharZero T.base := h.valid.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := h.valid.smooth
  refine schemes_curves_prop_of_scheme_lem_260 φ n
    (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174 hn ?_
  intro i hi ψ hψ
  refine schemes_curves_eq_of_ideal_supp_lem_40 ψ ((schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174.center i) ?_
  intro y hy
  have hmem : ((schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174.schemesCurvesDef_52 i).base (ψ.base y)
      ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult :=
    SchemesCurvesNs432.supp_mem_lem_56 T h.valid (schemesCurvesDef_776 hinv A T) i hi
      (ψ.base y) hy
  have hfy : φ.base y ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult := by
    have h1 : φ.base y
        = ((schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174.schemesCurvesDef_52 i).base (ψ.base y) := by
      rw [← hψ]
      rfl
    rw [h1]
    exact hmem
  have hcs := schemes_curves_eq_of_ideal_scheme_lem_246 T.base T.schemesCurvesDef_52 φ T.ideal T.mult
  rw [hempty] at hcs
  have hy2 : y ∈ (∅ : Set ↥Y) := by
    rw [hcs]
    exact hfy
  exact hy2.elim

theorem schemes_curves_prop_of_scheme_lem_606
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u})
    (h_step_hyp_23036 : SchemesCurvesNs356 hinv P A) (h_step_hyp_59260 : SchemesCurvesStruct248 hinv P A B)
    (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : SchemesCurvesNs174 Y) (hn : n.length = 0)
    (hempty : IsIdealAbsIdealIffPred2 (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    SchemesCurvesNs566 φ n (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174 :=
  schemes_curves_prop_of_scheme_lem_132 hinv P A T h Y φ n hn hempty

end SchemesCurvesNs308

end SchemesCurvesNs936
