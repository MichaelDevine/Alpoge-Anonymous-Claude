import Proofs.NumberField.NumberFieldFinrankIdeal10

noncomputable section

namespace aux_sym_5167.AuxNs6225

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain AuxNs2369

variable {F : Type} [Field F] (C : AuxNs2369 F)

def AuxNs3422 {O : ValuationSubring F} {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (U : 𝒳.Opens)
    (θ : Ω[𝒳.functionField⁄Base t]) (y : 𝒳) (m : ℕ) : Prop := m = 1 ∨ ∀ a : O,
  aux_sym_391 t a ∈ Submodule.span (aux_sym_5398 y) {c | ∃ f ∈ aux_decl_58 U, D (Base t) _ f = c • θ} →
    a ∈ IsLocalRing.maximalIdeal O ^ m

def schemeLocalRingFinsetDef (O : ValuationSubring F) (s : ℝ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ), schemeLocalRingDef C O ν t i ∧ (∀ y, 0 < m y) ∧
    (∀ y, ∃ U θ, y ∈ U ∧ IsNodalChart2 t U θ ∧ ∀ z ∈ U, AuxNs3422 t U θ z (m z)) ∧
    ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth) →
        ∑ p ∈ T, (1 / m (p (IsLocalRing.closedPoint k)) : ℝ) ≤ s

def aux_sym_2102 (g : ℕ) (s : ℝ) : ℝ := if 6 * s ≤ 2 * g - 2 then 3 * s else 2 * g - 2 - (2 * g - 2) ^ 2 / (12 * s)

def numberFieldFinrankIdealDef_29 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ, ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : AuxNs2369 F) (C' : AuxNs2369 E)
  (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d →
  C.aux_sym_2928 = g → schemeAlgHomDef p → C.finsetDef_191 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, schemeLocalRingFinsetDef C (l.valuation F).valuationSubring s ∧ aux_sym_2102 g s ≤ r l) →
    auxDef_6386 C' m (finrank F E * (m ^ 2 / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A))

def numberFieldFinrankIdealDef_7 : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : AuxNs2369 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, schemeLocalRingFinsetDef C (l.valuation F).valuationSubring s ∧ aux_sym_2102 g s ≤ r l) →
    aux_sym_327 C m - aux_sym_327 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end aux_sym_5167.AuxNs6225
