import Mathlib

noncomputable section
namespace aux_sym_5167
open CategoryTheory AlgebraicGeometry Module

def AuxNs2369.submoduleDef_49 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def AuxNs2369.aux_sym_391 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def AuxNs2369.aux_sym_5398 {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

def AuxNs2369.aux_decl_58 {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) : Set X.functionField :=
  {f | ∃ (h : genericPoint X ∈ U) (a : Γ(X, U)), X.presheaf.germ U _ h a = f}

structure AuxNs2369 (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace AuxNs2369
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : AuxNs2369 F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (aux_sym_391 C.hom).toAlgebra

def aux_sym_4531 : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, submoduleDef_49 F (aux_sym_5398 x)

def aux_sym_2928 : ℕ := finrank F C.aux_sym_4531

def AuxStruct13 : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

def AuxStruct13.aux_decl_415 {C : AuxNs2369 F} (x : C.AuxStruct13) : C.X := x.1 (IsLocalRing.closedPoint F)

def schemeDef_3 (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

def auxDef_247 (C' : AuxNs2369 F) : Prop := ∃ e : C.X ≅ C'.X, e.hom ≫ C'.hom = C.hom

def aux_sym_10183 (U : C.X.Opens) : Submodule F C.field := Submodule.span F (aux_decl_58 U)

def AuxNs151 (U V : C.X.Opens) : Prop := IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤

abbrev AuxNs41 (U V : C.X.Opens) : Type :=
  C.aux_sym_10183 (U ⊓ V) ⧸ (C.aux_sym_10183 U ⊔ C.aux_sym_10183 V).submoduleOf (C.aux_sym_10183 (U ⊓ V))

def finrankDef_34 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : AuxNs2369 F), FiniteDimensional F C.aux_sym_4531 ∧
  (∃ U V, C.AuxNs151 U V) ∧ ∀ U V, C.AuxNs151 U V → FiniteDimensional F (C.AuxNs41 U V) ∧ finrank F (C.AuxNs41 U V) = C.aux_sym_2928

def AuxNs164 : Prop := ∀ (F : Type) [Field F] (C C' : AuxNs2369 F),
  C.auxDef_247 C' ↔ Nonempty (C.field ≃ₐ[F] C'.field)

open NumberField IsDedekindDomain

def UniformPointsInternal (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F), 2 ≤ C.aux_sym_2928 →
  ENat.card C.AuxStruct13 ≤ G (C.aux_sym_2928 + finrank ℚ F)

def finsetDef_191 {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.schemeDef_3 (l.valuation F).valuationSubring

def numberFieldFinsetDef_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
  2 ≤ g → ∃ (n : ℕ) (C : Fin n → AuxNs2369 F), ∀ C' : AuxNs2369 F, C'.aux_sym_2928 = g → C'.finsetDef_191 S →
    ∃ i, C'.auxDef_247 (C i)

def AuxNs5070 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (C : AuxNs2369 F) (S : Finset (HeightOneSpectrum (𝓞 F))), C.aux_sym_2928 = g ∧ Nonempty C.AuxStruct13 ∧ C.finsetDef_191 S

end AuxNs2369
end aux_sym_5167
