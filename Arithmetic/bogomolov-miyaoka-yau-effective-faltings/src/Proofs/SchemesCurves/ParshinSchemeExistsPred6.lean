import Proofs.AbelianHeights.ParshinAbs

noncomputable section

namespace Arithmetic2.Parshin

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve IsLocalRing

variable {F : Type} [Field F] (C : SmoothCurve F)

def IsSchemeExistsPred6 (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), IsSchemePropPred10 C O ν t i ∧
    (∀ y, y ∈ U y ∧ IsNodalChart t (U y) (c y • ω) ∧ CombinatoricsGraphChainNs t (U y) (c y • ω) y (m y)) ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (r N : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳))
      (s : Fin N → 𝒳.functionField) (a : Fin r → Fin N → k),
      (∀ i, p i ≫ t = o ∧ ¬(t.stalkMap (p i (closedPoint k))).hom.FormallySmooth) ∧
      (∀ j y, s j / c y ^ 2 ∈ submoduleDef_2 (U y)) ∧ (∀ i j, Value2 (p i) (s j / c (p i (closedPoint k)) ^ 2) (a i j)) ∧
      LinearIndependent k a ∧ n ≤ ∑ i, m (p i (closedPoint k))

def PrimeSpectrumIdealNormIdealStruct6 [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  IsSchemesCurvesEqPred p → (∀ l ∈ S, IsSchemeExistsPred6 C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def IsPrimeSpectrumIdealNormIdealExistsPred28 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurve F → ℝ → ℝ → Prop) : Prop :=
  ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.genus = g → C.IsPolyPrimeSpectrumIdealMemPred S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def IsMvpolyPolyFinrankExistsPred102 : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g _ _ _ C _ e =>
  PrimeSpectrumIdealNormIdealStruct6 C ((2 * g + 1) / (g - 1) * (degree_2 C 2 - degree_2 C 1) + e)

def IsLinIndepMatrixMatrixEqZeroPred : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g _ _ _ C _ e => 4 * (g - 1) * degree_2 C 1 ≤ g * (degree_2 C 2 - degree_2 C 1) + e

def Szpiro : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g _ _ _ C N e => PrimeSpectrumIdealNormIdealStruct6 C ((4 * g + 2) * N + e)

def IsIdealNormIdealDiscrNeZeroPred : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g F _ _ C _ e => PrimeSpectrumIdealNormIdealStruct6 C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), valAbsDef C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def IsSchemesCurvesLePred38 : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g _ _ _ C N e => degree_2 C 1 ≤ g / 2 * N + e

def IsIdealNormIdealDiscrNeZeroPred2 : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g F _ _ C _ e => degree_2 C 1 ≤ g / 2 * Real.log |(discr F : ℝ)| +
  g / (4 * (g - 1)) * ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), valAbsDef C l * Real.log (Ideal.absNorm l.asIdeal) + e

def ValStruct34 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (η : ℝ), 2 ≤ g → 0 < η →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve F), ∀ C : SmoothCurve F, C.genus = g → (∀ l, convexMeasureDef_14 C l ≠ 0 → ∃ k : ℕ,
    IsSchemeExistsPred6 C (l.valuation F).valuationSubring k ∧ (2 * g + 1) * valAbsDef C l + η ≤ (g - 1) * k) →
      ∃ i, C.IsSubmoduleExistsPred4 (T i)

def ValStruct38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve F), ∀ C : SmoothCurve F, C.genus = g → (∀ l, convexMeasureDef_14 C l ≠ 0 → ∃ ν : ℕ,
    IsSumSchemeExistsPred C (l.valuation F).valuationSubring (ν / m) ∧
      IsSchemeExistsPred6 C (l.valuation F).valuationSubring (ν * m)) → ∃ i, C.IsSubmoduleExistsPred4 (T i)

def IsPrimeSpectrumValExistsPred14 : Prop := ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  IsSchemeExistsPred6 C (l.valuation ℚ).valuationSubring 2

def IsPrimeSpectrumValExistsPred12 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  convexMeasureDef_14 C l ≠ 0 ∧ IsSumSchemeExistsPred C (l.valuation ℚ).valuationSubring (1 / m) ∧
    IsSchemeExistsPred6 C (l.valuation ℚ).valuationSubring m

end Arithmetic2.Parshin
