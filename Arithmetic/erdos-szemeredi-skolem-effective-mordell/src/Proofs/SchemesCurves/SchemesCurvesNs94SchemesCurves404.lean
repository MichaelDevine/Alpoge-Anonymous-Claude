module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs94

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SchemesCurvesNs618 A R)

def schemesCurvesDef_404 : 𝒩.left := 𝒩.generic (genericPoint A.toOver.left)

def schemesCurvesDef_208 {z : 𝒩.left} (h : schemesCurvesDef_404 𝒩 ⤳ z) :
    𝒩.left.presheaf.stalk z ⟶ A.toOver.left.functionField :=
  𝒩.left.presheaf.stalkSpecializes h ≫ 𝒩.generic.stalkMap (genericPoint A.toOver.left)

def schemeDef_226 (z : 𝒩.left) : CommRingCat.of R ⟶ 𝒩.left.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appTop ≫ 𝒩.left.presheaf.germ ⊤ z trivial

abbrev schemesCurvesDef_2 (z : 𝒩.left) : Algebra R (𝒩.left.presheaf.stalk z) :=
  (schemeDef_226 𝒩 z).hom.toAlgebra

def InjStruct14 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AbelianVariety L) (𝒩 : SchemesCurvesNs618 A R) (z : 𝒩.left) (h : schemesCurvesDef_404 𝒩 ⤳ z),
      Function.Injective (schemesCurvesDef_208 𝒩 h).hom

def SchemesCurvesNs190 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AbelianVariety L) (𝒩 : SchemesCurvesNs618 A R) (z : 𝒩.left) (h : schemesCurvesDef_404 𝒩 ⤳ z)
    (x : A.SchemesCurvesStruct8), ∃ a b : 𝒩.left.presheaf.stalk z,
      (schemesCurvesDef_208 𝒩 h).hom b ≠ 0 ∧ x * (schemesCurvesDef_208 𝒩 h).hom b = (schemesCurvesDef_208 𝒩 h).hom a

def SchemesCurvesStruct146 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety L) (𝒩 : SchemesCurvesNs618 A R)
    (z : 𝒩.left), letI := schemesCurvesDef_2 𝒩 z
      Algebra.EssFiniteType R (𝒩.left.presheaf.stalk z) ∧ Algebra.FormallySmooth R (𝒩.left.presheaf.stalk z)

def SchemesCurvesStruct24 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety L) (𝒩 : SchemesCurvesNs618 A R)
    (z : 𝒩.left) (h : schemesCurvesDef_404 𝒩 ⤳ z) (r : R),
      (schemesCurvesDef_208 𝒩 h).hom ((schemeDef_226 𝒩 z).hom r) = algebraMap L A.SchemesCurvesStruct8 (algebraMap R L r)

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs94
