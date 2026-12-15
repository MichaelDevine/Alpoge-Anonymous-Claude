import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs562 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : SchemesCurvesNs736 k Y p) where
  val_fld_4398 : ℕ
  dim : ℕ
  toAffine : G.schemeDef_56 ⟶ schemeDef_222 k (ULift.{u} (Fin dim))
  prop_fld_708 : 1 ≤ val_fld_4398
  finrank_le_lem_336 : 1 ≤ dim
  closed_fld_6 : AlgebraicGeometry.IsClosedImmersion toAffine
  val_fld_4614 : toAffine ≫ schemesCurvesDef_584 k (ULift.{u} (Fin dim)) = G.idealSchemeDef_48
  val_fld_1810 :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u} (Fin dim))) toAffine val_fld_4398

namespace SchemesCurvesNs562

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)} {G : SchemesCurvesNs736 k Y p}

instance h_step_hyp_49170 (P : SchemesCurvesNs562 G) :
    AlgebraicGeometry.IsClosedImmersion P.toAffine :=
  P.closed_fld_6

end SchemesCurvesNs562

def SchemesCurvesNs868.SchemeStruct84 (R : SchemesCurvesNs868.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D D' : SchemesCurvesNs736 k Y p),
    SchemesCurvesNs562 D → SchemesCurvesNs562 D' →
    (R k Y p D).SchemesCurvesNs26 (R k Y p D')

end SchemesCurvesNs936

end
