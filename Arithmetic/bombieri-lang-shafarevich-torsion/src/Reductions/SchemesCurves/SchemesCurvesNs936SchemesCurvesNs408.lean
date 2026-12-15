import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def SchemesCurvesNs408 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
    (q : U.toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c))),
    AlgebraicGeometry.Smooth q ∧
      q ≫ schemesCurvesDef_584 k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
      idealSchemeIdealDef_4 t.ker U = (idealDef_246 k c Finset.univ).comap q

theorem scheme_exists_lem_12 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) :
    SchemesCurvesNs408 s t c ↔
      ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
        (q : U.toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c))),
        AlgebraicGeometry.Smooth q ∧
          q ≫ schemesCurvesDef_584 k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
          idealSchemeIdealDef_4 t.ker U = (idealDef_246 k c Finset.univ).comap q :=
  Iff.rfl

end SchemesCurvesNs936

end
