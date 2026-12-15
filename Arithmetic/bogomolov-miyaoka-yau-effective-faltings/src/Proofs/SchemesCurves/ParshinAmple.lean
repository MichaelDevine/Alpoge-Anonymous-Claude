import Proofs.SchemesCurves.ParshinSchemeExistsPred6

noncomputable section

namespace Arithmetic2.Parshin

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve IsLocalRing

def IsAmple {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (c : 𝒳 → 𝒳.functionField) : Prop := ∀ y, ∃ n > 0,
  ∃ (s : 𝒳.functionField) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧ ∀ z, s / c z ^ n ∈ localRing z ∧
    (z ∈ W ↔ IsUnitAt z (s / c z ^ n))

variable {F : Type} [Field F] (C : SmoothCurve F)

def IsSchemeExistsPred10 (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), IsSchemePropPred10 C O ν t i ∧
    (∀ y, y ∈ U y ∧ IsNodalChart t (U y) (c y • ω) ∧ CombinatoricsGraphChainNs t (U y) (c y • ω) y (m y) ∧
      ∀ z ∈ U y, IsUnitAt z (c y / c z)) ∧ IsAmple c ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧
        n ≤ ∑ p ∈ T, m (p (closedPoint k))

def AbelianHeightsNs348 [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  IsSchemesCurvesEqPred p → (∀ l ∈ S, IsSchemeExistsPred10 C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def SchemesCurvesStruct284 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F) (n : ℕ),
  O ≠ ⊤ → IsSchemeExistsPred10 C O n → IsSchemeExistsPred6 C O n

def IsSchemesCurvesEqPred276 : Prop := IsPrimeSpectrumIdealNormIdealExistsPred28 fun g _ _ _ C N e => AbelianHeightsNs348 C ((4 * g + 2) * N + e)

def IsPrimeSpectrumValExistsPred16 : Prop := ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  IsSchemeExistsPred10 C (l.valuation ℚ).valuationSubring 2

end Arithmetic2.Parshin
