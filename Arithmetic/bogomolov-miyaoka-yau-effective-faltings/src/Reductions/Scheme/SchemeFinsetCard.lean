import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeFinsetCardDef {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : AuxNs4495 p U m)
    (S : Finset (Fin m)), S.card = c ∧ schemeSheafComapDef_13 τ.ker U = ch.finsetDef_119 S

theorem finset_card_iff_of_scheme_lem {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) :
    schemeFinsetCardDef p τ c ↔
      ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : AuxNs4495 p U m)
        (S : Finset (Fin m)), S.card = c ∧ schemeSheafComapDef_13 τ.ker U = ch.finsetDef_119 S :=
  Iff.rfl

end AuxNs6572
