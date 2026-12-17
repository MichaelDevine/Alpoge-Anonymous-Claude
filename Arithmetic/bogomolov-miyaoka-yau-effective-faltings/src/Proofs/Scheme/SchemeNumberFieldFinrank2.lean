import Proofs.Scheme.SchemeNumberFieldFinrank
import Proofs.Scheme.SchemeNumberFieldKaehler6

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain AuxNs2369 IsLocalRing
open scoped NNReal

def finrankLogNnrealDef_2 : Prop := auxDef_12975 fun {F E} _ _ _ _ _ C C' _ f i => AuxNs6188 C' f i → ∀ (m n : ℕ)
  (ξ : Fin n → auxDef_6 C' f i m) (s : Fin n → C'.field) (t : C'.field) (a : ℝ≥0), 0 < m → AuxNs564 C' f i m ξ s t → 0 < a →
    aux_sym_327 C m = schemeNumberFieldRingHomDef_2 C' a ξ s t / finrank F E + finrank ℚ F * (n * m / 2 * Real.log a)

def schemeDef_101 : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of O)) U θ (y : 𝒳) (m k : ℕ), θ ≠ 0 → IsNodalChart2 f U θ → y ∈ U →
    auxDef_6610 f (maximalIdeal O) y m → (AuxNs3422 f U θ y k ↔ k ≤ m)

def schemeNumberFieldCardDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (l : HeightOneSpectrum (𝓞 F))
  (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (aux_sym_141 l))) (i : C.X ⟶ 𝒳) (ν : ℕ),
    (∃ _ : IsIntegral 𝒳, schemeLocalRingDef C _ ν f i) ↔ AuxNs6188 C f i ∧ ENat.card (AuxNs269 f (maximalIdeal _)) ≤ ν

def schemeNumberFieldSumDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (l : HeightOneSpectrum (𝓞 F)),
  aux_decl_114 C l = aux_sym_344 C l ∧ (2 ≤ C.aux_sym_2928 → auxDef_7554 C l = aux_sym_358 C l) ∧
    (∀ m, schemeDef_211 C (l.valuation F).valuationSubring m ↔ schemeLocalRingDef_3 C l m) ∧
    ∀ n, schemeFinsetSumDef C (l.valuation F).valuationSubring n ↔ ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (aux_sym_141 l)))
      (i : C.X ⟶ 𝒳), aux_decl_355 C f i ∧ n ≤ ∑ᶠ q : AuxNs269 f (maximalIdeal _), q.1.2

def finrankDef_23 : Prop := auxDef_12975 fun {F E} _ _ _ _ _ C C' _ f i => aux_decl_355 C' f i →
  ∀ h, AuxNs4227 C h → schemeIdealLogDef f / finrank F E ≤ h

def numberFieldFinrankIdealDef_38 (g d : ℕ) (ε A : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d → C.aux_sym_2928 = g → Δ = Real.log |(discr F : ℝ)| →
  (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
    aux_sym_327 C 2 - aux_sym_327 C 1 ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, aux_sym_4185 C l * N l + A ∧
    AuxNs4227 C ((4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), N l) + A) ∧
    aux_sym_327 C 2 - aux_sym_327 C 1 ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), (auxDef_7554 C l + ε) * N l + A ∧
    AuxNs4227 C ((4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), ((2 * g + 1) / (g - 1) * auxDef_7554 C l + ε) * N l + A)

def auxDef_559 : Prop := numberFieldDef_9 → ∀ (g d : ℕ) (ε A : ℝ), 2 ≤ g → numberFieldFinrankIdealDef_38 g d ε A → finrankIdealLogDef_2 g d ε A

def auxDef_8854 : Prop := numberFieldDef_9 → AuxNs124 → numberFieldFinrankIdealDef_9 → auxDef_8929 → idealLogSumDef_5 → numberFieldDef_231 → auxDef_11172 →
  AuxNs377 ∧ numberFieldDef_133 ∧ AuxNs5070

end aux_sym_5167.AuxNs6225.aux_sym_956
