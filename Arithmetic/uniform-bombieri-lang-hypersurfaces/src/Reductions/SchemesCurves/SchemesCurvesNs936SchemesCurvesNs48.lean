import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeStruct34

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def SchemesCurvesNs48 (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    (s : SchemesCurvesNs174 X) : Prop :=
  AlgebraicGeometry.Smooth (s.schemesCurvesDef_12 ≫ f) ∧
  AlgebraicGeometry.IsProper s.schemesCurvesDef_12 ∧
  CategoryTheory.IsIso
    (AlgebraicGeometry.morphismRestrict s.schemesCurvesDef_12 f.smoothLocus) ∧
  Dense (s.schemesCurvesDef_12.base ⁻¹' (f.smoothLocus : Set X)) ∧
  s.IsSuppSchemeLtPred4 ((schemeDef_152 f : TopologicalSpace.Closeds X) : Set X) ∧
  SchemesCurvesNs636 (idealSchemeDef_26 s.schemesCurvesDef_12 (schemeDef_152 f))

theorem scheme_iff_lem_30 (R : SchemeStruct64.{u}) :
    SchemeStruct48 R ↔
      ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
        (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
        [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        SchemesCurvesNs48 k X f (R k X f) :=
  Iff.rfl

end SchemesCurvesNs936

end
