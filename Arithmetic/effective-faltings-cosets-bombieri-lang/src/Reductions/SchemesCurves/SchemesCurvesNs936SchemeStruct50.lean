import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem SchemeStruct50 (R : SchemesCurvesNs402.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      (B B' : SchemesCurvesNs174 Y),
      IsSchemePropPred2 R k Y p B → IsSchemePropPred2 R k Y p B' → B.SchemesCurvesNs26 B' := by
  intro k hk core_arithmetic_exists_lem_758 Y p hft hqc h_step_hyp_26672 B B' hB hB'
  obtain ⟨W, q, g, h_step_hyp_49488, h_step_hyp_24732, h_le_hyp_9538, h_ne_zero_hyp_1238, h_step_hyp_35400, h_step_hyp_56330, hcomp⟩ :=
    surj_scheme_exists_lem_2 Y p
  have : AlgebraicGeometry.IsAffine W := h_step_hyp_49488
  have : AlgebraicGeometry.IsReduced W := h_step_hyp_24732
  have : AlgebraicGeometry.LocallyOfFiniteType q := h_le_hyp_9538
  have : AlgebraicGeometry.QuasiCompact q := h_ne_zero_hyp_1238
  have : AlgebraicGeometry.Etale g := h_step_hyp_35400
  have : AlgebraicGeometry.Surjective g := h_step_hyp_56330
  have : AlgebraicGeometry.Flat g := inferInstance
  have hs : ∀ y : ↥Y, ∃ w : ↥W, g.base w = y := fun y => h_step_hyp_56330.surj y
  exact (hB W q g hcomp hs).core_arithmetic_prop_lem_28 (hB' W q g hcomp hs) (SchemesCurvesNs174.closed_scheme_lt_lem _)

end SchemesCurvesNs936

end
