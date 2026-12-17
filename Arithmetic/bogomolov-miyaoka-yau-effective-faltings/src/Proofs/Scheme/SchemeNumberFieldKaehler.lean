import Proofs.NumberField.NumberFieldFinrankIdeal15

noncomputable section

namespace aux_sym_5167.AuxNs6225

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain AuxNs2369 IsLocalRing

variable {F : Type} [Field F] (C : AuxNs2369 F)

def schemeLinIndepSumDef (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), schemeLocalRingDef C O ν t i ∧
    (∀ y, y ∈ U y ∧ IsNodalChart2 t (U y) (c y • ω) ∧ AuxNs3422 t (U y) (c y • ω) y (m y)) ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (r N : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳))
      (s : Fin N → 𝒳.functionField) (a : Fin r → Fin N → k),
      (∀ i, p i ≫ t = o ∧ ¬(t.stalkMap (p i (closedPoint k))).hom.FormallySmooth) ∧
      (∀ j y, s j / c y ^ 2 ∈ aux_decl_58 (U y)) ∧ (∀ i j, algHomDef_4 (p i) (s j / c (p i (closedPoint k)) ^ 2) (a i j)) ∧
      LinearIndependent k a ∧ n ≤ ∑ i, m (p i (closedPoint k))

def numberFieldFinrankIdealDef_12 [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : AuxNs2369 E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  schemeAlgHomDef p → (∀ l ∈ S, schemeLinIndepSumDef C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def numberFieldFinrankIdealDef_20 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], AuxNs2369 F → ℝ → ℝ → Prop) : Prop :=
  ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def auxDef_11444 : Prop := numberFieldFinrankIdealDef_20 fun g _ _ _ C _ e =>
  numberFieldFinrankIdealDef_12 C ((2 * g + 1) / (g - 1) * (aux_sym_327 C 2 - aux_sym_327 C 1) + e)

def auxDef_10132 : Prop := numberFieldFinrankIdealDef_20 fun g _ _ _ C _ e => 4 * (g - 1) * aux_sym_327 C 1 ≤ g * (aux_sym_327 C 2 - aux_sym_327 C 1) + e

def auxDef_4835 : Prop := numberFieldFinrankIdealDef_20 fun g _ _ _ C N e => numberFieldFinrankIdealDef_12 C ((4 * g + 2) * N + e)

def idealLogSumDef : Prop := numberFieldFinrankIdealDef_20 fun g F _ _ C _ e => numberFieldFinrankIdealDef_12 C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), auxDef_7554 C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def auxDef_11866 : Prop := numberFieldFinrankIdealDef_20 fun g _ _ _ C N e => aux_sym_327 C 1 ≤ g / 2 * N + e

def idealLogSumDef_4 : Prop := numberFieldFinrankIdealDef_20 fun g F _ _ C _ e => aux_sym_327 C 1 ≤ g / 2 * Real.log |(discr F : ℝ)| +
  g / (4 * (g - 1)) * ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), auxDef_7554 C l * Real.log (Ideal.absNorm l.asIdeal) + e

def numberFieldDef_106 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (η : ℝ), 2 ≤ g → 0 < η →
  ∃ (n : ℕ) (T : Fin n → AuxNs2369 F), ∀ C : AuxNs2369 F, C.aux_sym_2928 = g → (∀ l, aux_decl_114 C l ≠ 0 → ∃ k : ℕ,
    schemeLinIndepSumDef C (l.valuation F).valuationSubring k ∧ (2 * g + 1) * auxDef_7554 C l + η ≤ (g - 1) * k) →
      ∃ i, C.auxDef_247 (T i)

def numberFieldDef_117 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → AuxNs2369 F), ∀ C : AuxNs2369 F, C.aux_sym_2928 = g → (∀ l, aux_decl_114 C l ≠ 0 → ∃ ν : ℕ,
    schemeLocalRingFinsetDef C (l.valuation F).valuationSubring (ν / m) ∧
      schemeLinIndepSumDef C (l.valuation F).valuationSubring (ν * m)) → ∃ i, C.auxDef_247 (T i)

def auxDef_12643 : Prop := ∃ (C : AuxNs2369 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.aux_sym_2928 ∧
  schemeLinIndepSumDef C (l.valuation ℚ).valuationSubring 2

def auxDef_12303 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : AuxNs2369 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.aux_sym_2928 ∧
  aux_decl_114 C l ≠ 0 ∧ schemeLocalRingFinsetDef C (l.valuation ℚ).valuationSubring (1 / m) ∧
    schemeLinIndepSumDef C (l.valuation ℚ).valuationSubring m

end aux_sym_5167.AuxNs6225
