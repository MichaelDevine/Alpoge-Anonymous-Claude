import Proofs.Scheme.SchemeNumberFieldKaehler3

noncomputable section

namespace aux_sym_5167.AuxNs6225

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain AuxNs2369 IsLocalRing

def schemeDef_211 {F : Type} [Field F] (C : AuxNs2369 F) (O : ValuationSubring F) (m : ℕ) : Prop := ∃ (ν : ℕ)
  (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (U : 𝒳 → 𝒳.Opens)
  (ω : Ω[𝒳.functionField⁄Base t]) (c : 𝒳 → 𝒳.functionField), schemeLocalRingDef C O ν t i ∧ schemeDef_130 c ∧
    ∀ y, y ∈ U y ∧ IsNodalChart2 t (U y) (c y • ω) ∧ ∀ z ∈ U y, AuxNs5534 z (c y / c z) ∧
      (¬(t.stalkMap z).hom.FormallySmooth → AuxNs3422 t (U y) (c y • ω) z m)

def auxDef_7783 : Prop := numberFieldFinrankIdealDef_20 fun g _ _ _ C _ e => AuxNs4227 C ((2 * g + 1) / (g - 1) * (aux_sym_327 C 2 - aux_sym_327 C 1) + e)

def idealLogSumDef_5 : Prop := numberFieldFinrankIdealDef_20 fun g F _ _ C _ e => AuxNs4227 C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), auxDef_7554 C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def numberFieldDef_231 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → AuxNs2369 F), ∀ C : AuxNs2369 F, C.aux_sym_2928 = g →
    (∀ l, aux_decl_114 C l ≠ 0 → schemeDef_211 C (l.valuation F).valuationSubring m) → ∃ i, C.auxDef_247 (T i)

def auxDef_11172 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : AuxNs2369 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.aux_sym_2928 ∧
  aux_decl_114 C l ≠ 0 ∧ schemeDef_211 C (l.valuation ℚ).valuationSubring m ∧ schemeFinsetSumDef C (l.valuation ℚ).valuationSubring m

end aux_sym_5167.AuxNs6225
