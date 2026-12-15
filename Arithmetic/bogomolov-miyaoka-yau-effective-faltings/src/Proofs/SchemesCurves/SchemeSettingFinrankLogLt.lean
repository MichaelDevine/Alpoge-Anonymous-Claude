import Proofs.SchemesCurves.SchemeSettingSchemePred24
import Proofs.SchemesCurves.ParshinSchemeExistsPred12

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing
open scoped NNReal

def IsFinrankLogLtPred : Prop := IsSchemePropPred24 fun {F E} _ _ _ _ _ C C' _ f i => IsModel C' f i → ∀ (m n : ℕ)
  (ξ : Fin n → CardStruct C' f i m) (s : Fin n → C'.field) (t : C'.field) (a : ℝ≥0), 0 < m → IsFrame C' f i m ξ s t → 0 < a →
    degree_2 C m = schemeDef_254 C' a ξ s t / finrank F E + finrank ℚ F * (n * m / 2 * Real.log a)

def IdealSchemeStruct18 : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of O)) U θ (y : 𝒳) (m k : ℕ), θ ≠ 0 → IsNodalChart f U θ → y ∈ U →
    IsThick f (maximalIdeal O) y m → (CombinatoricsGraphChainNs f U θ y k ↔ k ≤ m)

def PrimeSpectrumIdealCardStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F))
  (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local2 l))) (i : C.X ⟶ 𝒳) (ν : ℕ),
    (∃ _ : IsIntegral 𝒳, IsSchemePropPred10 C _ ν f i) ↔ IsModel C f i ∧ ENat.card (Node2 f (maximalIdeal _)) ≤ ν

def PrimeSpectrumIdealValStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F)),
  convexMeasureDef_14 C l = nu_2 C l ∧ (2 ≤ C.genus → valAbsDef C l = tau_2 C l) ∧
    (∀ m, IsSchemeExistsPred12 C (l.valuation F).valuationSubring m ↔ IsIdealSchemeExistsPred C l m) ∧
    ∀ n, IsSchemeExistsPred10 C (l.valuation F).valuationSubring n ↔ ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local2 l)))
      (i : C.X ⟶ 𝒳), IsStable C f i ∧ n ≤ ∑ᶠ q : Node2 f (maximalIdeal _), q.1.2

def IsFinrankLePred16 : Prop := IsSchemePropPred24 fun {F E} _ _ _ _ _ C C' _ f i => IsStable C' f i →
  ∀ h, AbelianHeightsNs348 C h → nodeSum f / finrank F E ≤ h

def PrimeSpectrumIdealNormIdealStruct34 (g d : ℕ) (ε A : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d → C.genus = g → Δ = Real.log |(discr F : ℝ)| →
  (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
    degree_2 C 2 - degree_2 C 1 ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, sumDef_256 C l * N l + A ∧
    AbelianHeightsNs348 C ((4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), N l) + A) ∧
    degree_2 C 2 - degree_2 C 1 ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), (valAbsDef C l + ε) * N l + A ∧
    AbelianHeightsNs348 C ((4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), ((2 * g + 1) / (g - 1) * valAbsDef C l + ε) * N l + A)

def IsSchemesCurvesLePred : Prop := ValAbsStruct2 → ∀ (g d : ℕ) (ε A : ℝ), 2 ≤ g → PrimeSpectrumIdealNormIdealStruct34 g d ε A → BoundsWith g d ε A

def IsSchemesCurvesEqPred270 : Prop := ValAbsStruct2 → PolynomialRingsNs34 → IsIdealNormIdealDiscrExistsPred → IsSchemesCurvesEqPred276 → IsIdealNormIdealDiscrNeZeroPred4 → ValStruct72 → IsPrimeSpectrumValExistsPred8 →
  CoreArithmeticNs190 ∧ SchemesCurvesStruct182 ∧ ArtinGaloisNs2320

end Arithmetic2.Parshin.SchemeSetting
