import Proofs.NumberField.NumberFieldPlaceLaurent7
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace70

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def AuxNs4283 {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

variable {F : Type} [Field F]

def schemeDef_166 (C : AuxNs2369 F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T

variable (F) in
structure Pair : Type 1 where
  C : AuxNs2369 F
  x : C.AuxStruct13
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.aux_decl_415 ∉ Δ

namespace Pair
variable (P : Pair F)

def aux_sym_327 : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

def auxDef_2097 (O : ValuationSubring F) : Prop := P.C.schemeDef_166 (insert P.x.aux_decl_415 P.Δ) O

def laurentIdealAlgHomDef (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff_2 j)) : Prop :=
  ∀ f (a : regularOff_2 j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, AuxNs4283 y f)

def polyAevalDef_25 (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ aux_sym_5398 P.x.aux_decl_415 ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, AuxNs4283 y (aeval u p)

end Pair

def AuxNs1041 {C : AuxNs2369 F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.AuxStruct13) (χ : regularOff_2 j →ₐ[F] F) : Prop :=
  ∀ f (a : regularOff_2 j), j f = a.1 → AuxNs4283 y.aux_decl_415 (f - algebraMap F _ (χ a))

def finrankDef_36 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (P : Pair F) j, laurentAlgHomDef_15 P.x j →
  IsPointedCurve2 P.C.aux_sym_2928 (regularOff_2 j) ∧
    ∃ I, P.laurentIdealAlgHomDef j I ∧ I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff_2 j ⧸ I) = P.aux_sym_327

def idealDef_63 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : AuxNs2369 F) (x : C.AuxStruct13) j
  (I : Ideal (regularOff_2 j)), laurentAlgHomDef_15 x j → I ≠ ⊥ → I.IsRadical → ∃ Δ h h', (Pair.mk C x Δ h h').laurentIdealAlgHomDef j I

def AuxNs117 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : AuxNs2369 F) (x : C.AuxStruct13) j, laurentAlgHomDef_15 x j →
  ∃ e : {y : C.AuxStruct13 // y ≠ x} ≃ (regularOff_2 j →ₐ[F] F), ∀ y χ, AuxNs1041 j y.1 χ ↔ χ = e y

def polyDef_10 : Prop := ∀ (F : Type) [Field F] [PerfectField F], (∀ P : Pair F, (P.C.aux_sym_2928 = 0 ↔ ∃ u f,
  P.polyAevalDef_25 u f) ∧ ∀ u f, P.polyAevalDef_25 u f → f.Separable ∧ f.natDegree = P.aux_sym_327) ∧
    ∀ f : F[X], f.Monic → f.Separable → ∃ (P : Pair F) (u : P.C.field), P.polyAevalDef_25 u f

def numberFieldPlaceDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (∀ j I, 0 < P.C.aux_sym_2928 → laurentAlgHomDef_15 P.x j → P.laurentIdealAlgHomDef j I →
    (P.auxDef_2097 O ↔ DivisorReduction2 P.C.aux_sym_2928 I w.1)) ∧ ∀ u f, P.polyAevalDef_25 u f → (P.auxDef_2097 O ↔ AuxNs6688 f w)

def numberFieldDef_182 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (x : C.AuxStruct13)
  (w : FinitePlace F) (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (C.schemeDef_3 O ↔ C.schemeDef_166 {x.aux_decl_415} O) ∧
      ∀ j, 0 < C.aux_sym_2928 → laurentAlgHomDef_15 x j → (C.schemeDef_3 O ↔ AuxNs919 C.aux_sym_2928 (regularOff_2 j) w.1)

def AuxNs3697 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F)
  (I : Ideal A) (w : FinitePlace F), Function.Injective χ → (∀ a, a ∈ I ↔ ∀ i, χ i a = 0) →
    (DivisorReduction2 g I w.1 ↔ MarkedReduction2 g χ w.1)

end aux_sym_5167.AuxNs2369
