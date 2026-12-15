import Proofs.SchemesCurves.ParshinCombinatoricsGraphChain

namespace Arithmetic2.Parshin

open NumberField IsDedekindDomain

def IsPrimeSpectrumValExistsPred : Prop := ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  IsSumSchemeExistsPred C (l.valuation ℚ).valuationSubring (1 / 2) ∧ ¬IsSchemeExistsPred8 C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.IsSchemesCurvesExistsPred4 (l.valuation ℚ).valuationSubring

end Arithmetic2.Parshin
