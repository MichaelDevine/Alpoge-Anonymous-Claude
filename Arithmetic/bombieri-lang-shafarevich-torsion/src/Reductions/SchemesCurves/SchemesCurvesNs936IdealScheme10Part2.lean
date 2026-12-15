import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem ideal_prop_of_scheme_lem_10 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    SchemesCurvesNs908 p ([] : List X.IdealSheafData) x := by
  obtain ⟨U, m, hxU, _, hc⟩ := schemes_curves_exists_of_scheme_lem_12 p x
  obtain ⟨c⟩ := hc
  refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

theorem ideal_prop_of_scheme_lem_2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    SchemesCurvesNs108 p ([] : List X.IdealSheafData) := by
  rw [schemes_curves_prop_of_ideal_scheme_lem_582]
  refine ⟨?_, fun x => ideal_prop_of_scheme_lem_10 p x⟩
  intro D hD
  simp at hD

end SchemesCurvesNs936
