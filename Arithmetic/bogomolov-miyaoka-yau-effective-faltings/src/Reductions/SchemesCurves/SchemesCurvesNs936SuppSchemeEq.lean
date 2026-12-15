import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

theorem supp_scheme_eq_of_ideal_lem {X : Scheme.{u}} (Z : X.IdealSheafData) :
    Z.comap (Scheme.Opens.ι Z.support.compl) = ⊤ := by
  refine schemes_curves_eq_of_ideal_supp_lem_40 _ Z fun x => ?_
  show x.1 ∉ Z.support
  exact x.2

theorem schemes_curves_eq_lem_2566 : IsIdealClosedSuppMemPred.{u} := by
  intro X X' π Z h
  have h1 := h.core_arithmetic_prop_of_inj_lem Z.support.compl
  rw [supp_scheme_eq_of_ideal_lem Z] at h1
  exact h1.schemes_curves_prop_of_ideal_scheme_lem_276

end SchemesCurvesNs936
