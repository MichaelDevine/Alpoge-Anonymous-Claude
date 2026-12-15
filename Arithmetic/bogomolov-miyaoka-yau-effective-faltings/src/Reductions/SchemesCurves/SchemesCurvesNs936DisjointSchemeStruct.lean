import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart7

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

def DisjointSchemeStruct : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)),
    AlgebraicGeometry.Smooth p →
    ∀ C₁ ∈ irreducibleComponents ↥X, ∀ C₂ ∈ irreducibleComponents ↥X,
      C₁ ≠ C₂ → Disjoint C₁ C₂

theorem schemes_curves_eq_lem_2506 : DisjointSchemeStruct.{u} := by
  intro k _ X p hp C₁ h₁ C₂ h₂ coeff_ne_zero_of_val_lem
  have : AlgebraicGeometry.Smooth p := hp
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact coeff_ne_zero_of_val_lem
    (schemes_curves_eq_of_scheme_lem_1096 X
      (fun y => schemes_curves_prop_of_scheme_lem_120 p y) h₁ h₂ hx₁ hx₂)

end SchemesCurvesNs936
