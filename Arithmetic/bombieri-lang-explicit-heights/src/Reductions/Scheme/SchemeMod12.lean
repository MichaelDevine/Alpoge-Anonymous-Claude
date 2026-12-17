import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyLe
import Reductions.Scheme.SchemeContinuousIUnionMem

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

def schemeDef_77 : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)),
    AlgebraicGeometry.Smooth p →
    ∀ C₁ ∈ irreducibleComponents ↥X, ∀ C₂ ∈ irreducibleComponents ↥X,
      C₁ ≠ C₂ → Disjoint C₁ C₂

theorem aux_lem_20295 : schemeDef_77.{u} := by
  intro k _ X p hp C₁ h₁ C₂ h₂ aux_sym_8036
  have : AlgebraicGeometry.Smooth p := hp
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact aux_sym_8036
    (eq_of_scheme_lem_489 X
      (fun y => of_scheme_lem_67 p y) h₁ h₂ hx₁ hx₂)

end AuxNs6572
