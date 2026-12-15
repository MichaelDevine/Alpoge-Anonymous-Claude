import Mathlib

noncomputable section
namespace Arithmetic2
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants_2 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

def SmoothCurve.submoduleDef_2 {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) : Set X.functionField :=
  {f | ∃ (h : genericPoint X ∈ U) (a : Γ(X, U)), X.presheaf.germ U _ h a = f}

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants_2 C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

def CoreArithmeticNs62 : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

def CoreArithmeticNs62.polynomial_rings_prop_lem_22 {C : SmoothCurve F} (x : C.CoreArithmeticNs62) : C.X := x.1 (IsLocalRing.closedPoint F)

def IsSchemesCurvesExistsPred4 (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

def IsSubmoduleExistsPred4 (C' : SmoothCurve F) : Prop := ∃ e : C.X ≅ C'.X, e.hom ≫ C'.hom = C.hom

def wittSubspaceDef_970 (U : C.X.Opens) : Submodule F C.field := Submodule.span F (submoduleDef_2 U)

def AbelianHeightsNs8 (U V : C.X.Opens) : Prop := IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤

abbrev MatrixLinearNs8 (U V : C.X.Opens) : Type :=
  C.wittSubspaceDef_970 (U ⊓ V) ⧸ (C.wittSubspaceDef_970 U ⊔ C.wittSubspaceDef_970 V).submoduleOf (C.wittSubspaceDef_970 (U ⊓ V))

def FinrankStruct50 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F), FiniteDimensional F C.forms ∧
  (∃ U V, C.AbelianHeightsNs8 U V) ∧ ∀ U V, C.AbelianHeightsNs8 U V → FiniteDimensional F (C.MatrixLinearNs8 U V) ∧ finrank F (C.MatrixLinearNs8 U V) = C.genus

def Birational : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve F),
  C.IsSubmoduleExistsPred4 C' ↔ Nonempty (C.field ≃ₐ[F] C'.field)

open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  ENat.card C.CoreArithmeticNs62 ≤ G (C.genus + finrank ℚ F)

def IsPolyPrimeSpectrumIdealMemPred {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.IsSchemesCurvesExistsPred4 (l.valuation F).valuationSubring

def PrimeSpectrumStruct40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
  2 ≤ g → ∃ (n : ℕ) (C : Fin n → SmoothCurve F), ∀ C' : SmoothCurve F, C'.genus = g → C'.IsPolyPrimeSpectrumIdealMemPred S →
    ∃ i, C'.IsSubmoduleExistsPred4 (C i)

def ArtinGaloisNs2320 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))), C.genus = g ∧ Nonempty C.CoreArithmeticNs62 ∧ C.IsPolyPrimeSpectrumIdealMemPred S

end SmoothCurve
end Arithmetic2
