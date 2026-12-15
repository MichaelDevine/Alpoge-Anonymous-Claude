import Proofs.AbelianHeights.ParshinPolynomialRingsFinrank

noncomputable section

namespace Arithmetic2.Parshin

open Module NumberField IsDedekindDomain SmoothCurve

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F))

def convexMeasureDef_14 : ℕ∞ := ⨅ (ν : ℕ) (_ : IsSchemeExistsPred8 C (l.valuation F).valuationSubring ν), (ν : ℕ∞)

def sumDef_256 : ℕ := (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * convexMeasureDef_14 C l)).toNat

def ValAbsStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), {l | convexMeasureDef_14 C l ≠ 0}.Finite ∧
  ∀ l, convexMeasureDef_14 C l = 0 ↔ C.IsSchemesCurvesExistsPred4 (l.valuation F).valuationSubring

def PolynomialRingsNs34 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), finrank ℚ F ≤ d → C.genus = g → degree_2 C 2 - degree_2 C 1 ≤
    (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| + (1 + ε) * ∑ᶠ l, sumDef_256 C l * Real.log (Ideal.absNorm l.asIdeal) + A

end Arithmetic2.Parshin
