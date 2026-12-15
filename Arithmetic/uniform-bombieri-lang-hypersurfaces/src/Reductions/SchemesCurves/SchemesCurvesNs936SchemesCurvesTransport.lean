import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemesCurvesNs936

variable {X : Scheme.{u}}

def SchemesCurvesTransportNs2 (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι = ∏ i : Fin E.length, (E.get i).comap U.ι ^ a i

structure SchemesCurvesNs874 (E : List X.IdealSheafData) (I M N : X.IdealSheafData) :
    Prop where
  eq_mul : I = M * N
  val_fld_3816 : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)
  monomial : SchemesCurvesTransportNs2 E M
  val_fld_4900 : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
    (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
    ¬ C ⊆ (N.support : Set X)

end SchemesCurvesNs936
