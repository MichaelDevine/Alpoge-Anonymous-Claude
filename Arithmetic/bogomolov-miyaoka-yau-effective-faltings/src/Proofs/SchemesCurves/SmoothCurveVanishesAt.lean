import Proofs.WittSubspace.MilnorWoodDivisorDisc
import Proofs.ArtinGalois.SmoothCurveArtinGaloisExists

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def VanishesAt {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

variable {F : Type} [Field F]

def IsClosedSchemeExistsPred2 (C : SmoothCurve F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T

variable (F) in
structure Pair : Type 1 where
  C : SmoothCurve F
  x : C.CoreArithmeticNs62
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.polynomial_rings_prop_lem_22 ∉ Δ

namespace Pair
variable (P : Pair F)

def degree_2 : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

def IsMvpolyPolyPropPred52 (O : ValuationSubring F) : Prop := P.C.IsClosedSchemeExistsPred2 (insert P.x.polynomial_rings_prop_lem_22 P.Δ) O

def IsIdealIffPred (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff j)) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, VanishesAt y f)

def IsSchemesCurvesIffPred52 (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ localRing P.x.polynomial_rings_prop_lem_22 ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)

end Pair

def CombinatoricsGraphAnalyticNs {C : SmoothCurve F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.CoreArithmeticNs62) (χ : regularOff j →ₐ[F] F) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → VanishesAt y.polynomial_rings_prop_lem_22 (f - algebraMap F _ (χ a))

def FinrankStruct58 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (P : Pair F) j, IsArtinGaloisIffPred116 P.x j →
  IsPointedCurve P.C.genus (regularOff j) ∧
    ∃ I, P.IsIdealIffPred j I ∧ I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff j ⧸ I) = P.degree_2

def IdealStruct56 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) j
  (I : Ideal (regularOff j)), IsArtinGaloisIffPred116 x j → I ≠ ⊥ → I.IsRadical → ∃ Δ h h', (Pair.mk C x Δ h h').IsIdealIffPred j I

def CoreArithmeticNs64 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) j, IsArtinGaloisIffPred116 x j →
  ∃ e : {y : C.CoreArithmeticNs62 // y ≠ x} ≃ (regularOff j →ₐ[F] F), ∀ y χ, CombinatoricsGraphAnalyticNs j y.1 χ ↔ χ = e y

def SeparableNatDegStruct2 : Prop := ∀ (F : Type) [Field F] [PerfectField F], (∀ P : Pair F, (P.C.genus = 0 ↔ ∃ u f,
  P.IsSchemesCurvesIffPred52 u f) ∧ ∀ u f, P.IsSchemesCurvesIffPred52 u f → f.Separable ∧ f.natDegree = P.degree_2) ∧
    ∀ f : F[X], f.Monic → f.Separable → ∃ (P : Pair F) (u : P.C.field), P.IsSchemesCurvesIffPred52 u f

def FinPlaceStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (∀ j I, 0 < P.C.genus → IsArtinGaloisIffPred116 P.x j → P.IsIdealIffPred j I →
    (P.IsMvpolyPolyPropPred52 O ↔ DivisorReduction P.C.genus I w.1)) ∧ ∀ u f, P.IsSchemesCurvesIffPred52 u f → (P.IsMvpolyPolyPropPred52 O ↔ ArtinGaloisNs3078 f w)

def IsMvpolyPolyFinrankNeZeroPred8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62)
  (w : FinitePlace F) (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (C.IsSchemesCurvesExistsPred4 O ↔ C.IsClosedSchemeExistsPred2 {x.polynomial_rings_prop_lem_22} O) ∧
      ∀ j, 0 < C.genus → IsArtinGaloisIffPred116 x j → (C.IsSchemesCurvesExistsPred4 O ↔ GoodReduction C.genus (regularOff j) w.1)

def CoreArithmeticNs2162 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F)
  (I : Ideal A) (w : FinitePlace F), Function.Injective χ → (∀ a, a ∈ I ↔ ∀ i, χ i a = 0) →
    (DivisorReduction g I w.1 ↔ MarkedReduction g χ w.1)

end Arithmetic2.SmoothCurve
