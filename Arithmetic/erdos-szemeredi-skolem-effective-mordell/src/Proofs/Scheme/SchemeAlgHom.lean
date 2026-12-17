module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AuxNs6036 L} (𝒩 : AuxNs4412 A R)

def auxDef_6253 : 𝒩.left := 𝒩.aux_sym_7162 (genericPoint A.toOver.left)

def auxDef_3155 {z : 𝒩.left} (h : auxDef_6253 𝒩 ⤳ z) :
    𝒩.left.presheaf.stalk z ⟶ A.toOver.left.functionField :=
  𝒩.left.presheaf.stalkSpecializes h ≫ 𝒩.aux_sym_7162.stalkMap (genericPoint A.toOver.left)

def schemeDef_225 (z : 𝒩.left) : CommRingCat.of R ⟶ 𝒩.left.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appTop ≫ 𝒩.left.presheaf.germ ⊤ z trivial

abbrev auxDef_16 (z : 𝒩.left) : Algebra R (𝒩.left.presheaf.stalk z) :=
  (schemeDef_225 𝒩 z).hom.toAlgebra

def auxDef_2436 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AuxNs6036 L) (𝒩 : AuxNs4412 A R) (z : 𝒩.left) (h : auxDef_6253 𝒩 ⤳ z),
      Function.Injective (auxDef_3155 𝒩 h).hom

def AuxNs1423 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AuxNs6036 L) (𝒩 : AuxNs4412 A R) (z : 𝒩.left) (h : auxDef_6253 𝒩 ⤳ z)
    (x : A.auxDef_212), ∃ a b : 𝒩.left.presheaf.stalk z,
      (auxDef_3155 𝒩 h).hom b ≠ 0 ∧ x * (auxDef_3155 𝒩 h).hom b = (auxDef_3155 𝒩 h).hom a

def auxDef_7366 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AuxNs6036 L) (𝒩 : AuxNs4412 A R)
    (z : 𝒩.left), letI := auxDef_16 𝒩 z
      Algebra.EssFiniteType R (𝒩.left.presheaf.stalk z) ∧ Algebra.FormallySmooth R (𝒩.left.presheaf.stalk z)

def algHomDef_24 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AuxNs6036 L) (𝒩 : AuxNs4412 A R)
    (z : 𝒩.left) (h : auxDef_6253 𝒩 ⤳ z) (r : R),
      (auxDef_3155 𝒩 h).hom ((schemeDef_225 𝒩 z).hom r) = algebraMap L A.auxDef_212 (algebraMap R L r)

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778
