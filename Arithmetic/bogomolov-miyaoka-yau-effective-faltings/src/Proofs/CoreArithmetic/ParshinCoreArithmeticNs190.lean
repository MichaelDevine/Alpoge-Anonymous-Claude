import Proofs.SchemesCurves.ParshinSchemeExistsPred12

noncomputable section

namespace Arithmetic2.Parshin

open Module NumberField IsDedekindDomain SmoothCurve

structure CoreArithmeticNs190 {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (g : ℕ) (ε A : ℝ) : Prop where
  nodal : degree_2 C 2 - degree_2 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    (1 + ε) * ∑ᶠ l, sumDef_256 C l * Real.log (Ideal.absNorm l.asIdeal) + A
  IsConvexMeasureLePred100 : degree_2 C 2 - degree_2 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), (valAbsDef C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A
  core_arithmetic_eq_lem_10868 : AbelianHeightsNs348 C ((4 * g + 2 + ε) * (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) + A)
  abelian_heights_eq_lem_2630 : AbelianHeightsNs348 C ((4 * g + 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), ((2 * g + 1) / (g - 1) * valAbsDef C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A)

def PolynomialRingsNs966 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), 2 ≤ g → finrank ℚ F ≤ d → C.genus = g → CoreArithmeticNs190 C g (1 / (n + 1)) (A (g, d, n))

def IsIdealNormIdealDiscrExistsPred2 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F) (e : ℝ), 2 ≤ g → finrank ℚ F ≤ d → C.genus = g → e = (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) / (n + 1) + A (g, d, n) →
      AbelianHeightsNs348 C ((2 * g + 1) / (g - 1) * (degree_2 C 2 - degree_2 C 1) + e) ∧
        4 * (g - 1) * degree_2 C 1 ≤ g * (degree_2 C 2 - degree_2 C 1) + e

def IsIdealNormIdealDiscrExistsPred4 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), 2 ≤ g → finrank ℚ F ≤ d → C.genus = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, convexMeasureDef_14 C l ≠ 0 → IsSchemeExistsPred12 C (l.valuation F).valuationSubring m) →
    ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end Arithmetic2.Parshin
