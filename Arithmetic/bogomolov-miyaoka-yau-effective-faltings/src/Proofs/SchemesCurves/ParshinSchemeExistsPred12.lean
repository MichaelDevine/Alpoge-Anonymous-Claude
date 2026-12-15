import Proofs.SchemesCurves.ParshinAmple

noncomputable section

namespace Arithmetic2.Parshin

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve IsLocalRing

def IsSchemeExistsPred12 {F : Type} [Field F] (C : SmoothCurve F) (O : ValuationSubring F) (m : ℕ) : Prop := ∃ (ν : ℕ)
  (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (U : 𝒳 → 𝒳.Opens)
  (ω : Ω[𝒳.functionField⁄Base t]) (c : 𝒳 → 𝒳.functionField), IsSchemePropPred10 C O ν t i ∧ IsAmple c ∧
    ∀ y, y ∈ U y ∧ IsNodalChart t (U y) (c y • ω) ∧ ∀ z ∈ U y, IsUnitAt z (c y / c z) ∧
      (¬(t.stalkMap z).hom.FormallySmooth → CombinatoricsGraphChainNs t (U y) (c y • ω) z m)

def IsSchemesCurvesEqPred232 : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g _ _ _ C _ e => AbelianHeightsNs348 C ((2 * g + 1) / (g - 1) * (degree_2 C 2 - degree_2 C 1) + e)

def IsIdealNormIdealDiscrNeZeroPred4 : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g F _ _ C _ e => AbelianHeightsNs348 C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), valAbsDef C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def ValStruct72 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve F), ∀ C : SmoothCurve F, C.genus = g →
    (∀ l, convexMeasureDef_14 C l ≠ 0 → IsSchemeExistsPred12 C (l.valuation F).valuationSubring m) → ∃ i, C.IsSubmoduleExistsPred4 (T i)

def IsPrimeSpectrumValExistsPred8 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  convexMeasureDef_14 C l ≠ 0 ∧ IsSchemeExistsPred12 C (l.valuation ℚ).valuationSubring m ∧ IsSchemeExistsPred10 C (l.valuation ℚ).valuationSubring m

end Arithmetic2.Parshin
