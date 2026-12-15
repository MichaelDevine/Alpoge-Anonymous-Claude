import Proofs.SchemesCurves.ParshinCombinatoricsGraphChain
import Proofs.AbelianHeights.ParshinConvexMeasure14

noncomputable section

namespace Arithmetic2.Parshin

open Module NumberField IsDedekindDomain SmoothCurve

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F))

def valAbsDef : ℝ :=
  sInf (insert (2 * C.genus - 2 : ℝ) (combinatorics_graph_le_lem_538 C.genus '' {s | IsSumSchemeExistsPred C (l.valuation F).valuationSubring s}))

def PrimeSpectrumValStruct22 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F)),
  2 ≤ C.genus → 0 ≤ valAbsDef C l ∧ valAbsDef C l ≤ sumDef_256 C l ∧
    ∀ s, IsSumSchemeExistsPred C (l.valuation F).valuationSubring s → valAbsDef C l ≤ combinatorics_graph_le_lem_538 C.genus s

def IsIdealNormIdealDiscrExistsPred : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), finrank ℚ F ≤ d → C.genus = g → degree_2 C 2 - degree_2 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), (valAbsDef C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A

end Arithmetic2.Parshin
