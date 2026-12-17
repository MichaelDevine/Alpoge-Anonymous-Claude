import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace AuxNs6572

variable {X : Scheme.{u}}

def AuxNs6090 (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι = ∏ i : Fin E.length, (E.get i).comap U.ι ^ a i

structure AuxNs6137 (E : List X.IdealSheafData) (I M N : X.IdealSheafData) :
    Prop where
  eq_mul : I = M * N
  i_union_fld_2 : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)
  monomial : AuxNs6090 E M
  fld_2157 : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
    (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
    ¬ C ⊆ (N.support : Set X)

end AuxNs6572
