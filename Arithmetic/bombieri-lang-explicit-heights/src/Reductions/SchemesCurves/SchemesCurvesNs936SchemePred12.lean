import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def IsSchemePropPred12 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : SchemesCurvesNs632 p U m)
    (S : Finset (Fin m)), S.card = c ∧ idealSchemeIdealDef_4 τ.ker U = ch.mvpolyPolyIdealDef_54 S

theorem card_exists_of_scheme_lem {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) :
    IsSchemePropPred12 p τ c ↔
      ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : SchemesCurvesNs632 p U m)
        (S : Finset (Fin m)), S.card = c ∧ idealSchemeIdealDef_4 τ.ker U = ch.mvpolyPolyIdealDef_54 S :=
  Iff.rfl

end SchemesCurvesNs936
