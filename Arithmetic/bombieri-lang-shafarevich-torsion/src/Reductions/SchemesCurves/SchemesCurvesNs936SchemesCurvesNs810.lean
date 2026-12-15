import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def SchemesCurvesNs810 : Prop :=
  ∀ (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData), SchemesCurvesNs742 π Z →
    (∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) →
    ∃ ψ : (idealIdealSchemeDef_4 π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (idealIdealSchemeDef_4 π Z j.ker).subschemeι ≫ π ∧
        SchemesCurvesNs742 ψ (Z.comap j)

def IsIdealSchemeEqPred : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), SchemesCurvesNs742 π Z → AlgebraicGeometry.IsProper π

def IsIdealClosedSuppMemPred : Prop :=
  ∀ (X X' : Scheme.{u}) (π : X' ⟶ X) (Z : X.IdealSheafData),
    SchemesCurvesNs742 π Z →
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl)

theorem SchemesCurvesNs810.apply (h : SchemesCurvesNs810.{u})
    (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z)
    (hS : ∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) :
    ∃ ψ : (idealIdealSchemeDef_4 π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (idealIdealSchemeDef_4 π Z j.ker).subschemeι ≫ π ∧
        SchemesCurvesNs742 ψ (Z.comap j) :=
  h X X₁ S j π Z hπ hS

def IdealClosedSuppStruct : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E : List W.IdealSheafData) (Z : W.IdealSheafData),
    SchemesCurvesNs108 p E → SchemesCurvesBaseNs2 p Z E →
    ∀ U : (Z.subscheme).Opens, IsClosed (U : Set ↥(Z.subscheme)) →
    (∀ D ∈ E, ∀ T ∈ irreducibleComponents (↥(U.toScheme)),
        ¬ ((U.ι ≫ Z.subschemeι).base '' T) ⊆ (D.support : Set ↥W)) →
    SchemesCurvesNs636 ((E.prod.comap (U.ι ≫ Z.subschemeι)).radical)

end SchemesCurvesNs936
