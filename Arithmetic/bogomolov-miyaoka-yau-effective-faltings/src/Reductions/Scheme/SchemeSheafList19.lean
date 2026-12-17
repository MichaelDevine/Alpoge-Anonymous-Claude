import Mathlib
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def AuxNs5746 : Prop :=
  ∀ (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData), AuxNs5124 π Z →
    (∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) →
    ∃ ψ : (schemeSheafDef_9 π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (schemeSheafDef_9 π Z j.ker).subschemeι ≫ π ∧
        AuxNs5124 ψ (Z.comap j)

def schemeSheafDef_7 : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), AuxNs5124 π Z → AlgebraicGeometry.IsProper π

def schemeSheafDef_52 : Prop :=
  ∀ (X X' : Scheme.{u}) (π : X' ⟶ X) (Z : X.IdealSheafData),
    AuxNs5124 π Z →
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl)

theorem AuxNs5746.apply (h : AuxNs5746.{u})
    (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : AuxNs5124 π Z)
    (hS : ∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) :
    ∃ ψ : (schemeSheafDef_9 π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (schemeSheafDef_9 π Z j.ker).subschemeι ≫ π ∧
        AuxNs5124 ψ (Z.comap j) :=
  h X X₁ S j π Z hπ hS

def schemeSheafListDef_9 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E : List W.IdealSheafData) (Z : W.IdealSheafData),
    AuxNs918 p E → AuxNs3933 p Z E →
    ∀ U : (Z.subscheme).Opens, IsClosed (U : Set ↥(Z.subscheme)) →
    (∀ D ∈ E, ∀ T ∈ irreducibleComponents (↥(U.toScheme)),
        ¬ ((U.ι ≫ Z.subschemeι).base '' T) ⊆ (D.support : Set ↥W)) →
    AuxNs4531 ((E.prod.comap (U.ι ≫ Z.subschemeι)).radical)

end AuxNs6572
