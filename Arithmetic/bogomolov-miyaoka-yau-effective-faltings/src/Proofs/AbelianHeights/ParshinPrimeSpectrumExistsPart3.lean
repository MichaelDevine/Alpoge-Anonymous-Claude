import Proofs.SchemesCurves.ParshinSchemePred10

namespace Arithmetic2.Parshin

open NumberField IsDedekindDomain

def IsPrimeSpectrumValExistsPred6 : Prop := ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  IsSchemeExistsPred8 C (l.valuation ℚ).valuationSubring 1 ∧ ¬IsSchemeExistsPred8 C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.IsSchemesCurvesExistsPred4 (l.valuation ℚ).valuationSubring

end Arithmetic2.Parshin
