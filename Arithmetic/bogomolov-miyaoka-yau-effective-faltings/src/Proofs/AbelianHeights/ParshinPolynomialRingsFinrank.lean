import Proofs.SchemesCurves.ParshinSchemePred10

noncomputable section

namespace Arithmetic2.Parshin

open CategoryTheory Module NumberField IsDedekindDomain SmoothCurve

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)

def polynomial_rings_prop_of_finrank_lem (m : ℕ) : Set ℝ := {h | ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (C' : SmoothCurve E)
  (p : C'.X ⟶ C.X), IsSchemesCurvesEqPred p → IsPrimeLePred60 C' m (finrank F E * h)}

def degree_2 (m : ℕ) : ℝ := sInf (polynomial_rings_prop_of_finrank_lem C m)

def AbelianHeightsStruct180 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (m : ℕ), 2 ≤ C.genus → 0 < m →
  (polynomial_rings_prop_of_finrank_lem C m).Nonempty ∧ BddBelow (polynomial_rings_prop_of_finrank_lem C m)

def IsPrimeSpectrumIdealNormIdealExistsPred4 : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d →
  C.genus = g → C.IsPolyPrimeSpectrumIdealMemPred S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, IsSchemeExistsPred8 C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    degree_2 C m - degree_2 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end Arithmetic2.Parshin
