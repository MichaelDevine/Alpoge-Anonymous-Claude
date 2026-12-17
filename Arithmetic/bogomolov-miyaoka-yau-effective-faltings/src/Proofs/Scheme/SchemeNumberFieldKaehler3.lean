import Proofs.Scheme.SchemeNumberFieldKaehler

noncomputable section

namespace aux_sym_5167.AuxNs6225

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain AuxNs2369 IsLocalRing

def schemeDef_130 {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (c : 𝒳 → 𝒳.functionField) : Prop := ∀ y, ∃ n > 0,
  ∃ (s : 𝒳.functionField) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧ ∀ z, s / c z ^ n ∈ aux_sym_5398 z ∧
    (z ∈ W ↔ AuxNs5534 z (s / c z ^ n))

variable {F : Type} [Field F] (C : AuxNs2369 F)

def schemeFinsetSumDef (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), schemeLocalRingDef C O ν t i ∧
    (∀ y, y ∈ U y ∧ IsNodalChart2 t (U y) (c y • ω) ∧ AuxNs3422 t (U y) (c y • ω) y (m y) ∧
      ∀ z ∈ U y, AuxNs5534 z (c y / c z)) ∧ schemeDef_130 c ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧
        n ≤ ∑ p ∈ T, m (p (closedPoint k))

def AuxNs4227 [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : AuxNs2369 E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  schemeAlgHomDef p → (∀ l ∈ S, schemeFinsetSumDef C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def numberFieldDef_220 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (O : ValuationSubring F) (n : ℕ),
  O ≠ ⊤ → schemeFinsetSumDef C O n → schemeLinIndepSumDef C O n

def auxDef_8929 : Prop := numberFieldFinrankIdealDef_20 fun g _ _ _ C N e => AuxNs4227 C ((4 * g + 2) * N + e)

def auxDef_13111 : Prop := ∃ (C : AuxNs2369 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.aux_sym_2928 ∧
  schemeFinsetSumDef C (l.valuation ℚ).valuationSubring 2

end aux_sym_5167.AuxNs6225
