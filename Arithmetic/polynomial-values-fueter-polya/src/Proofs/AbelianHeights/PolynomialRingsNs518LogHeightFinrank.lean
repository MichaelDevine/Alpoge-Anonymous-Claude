module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IsLogHeightFinrankExistsPred : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), IsAbelianHeightsNeZeroPred70 x →
    logHeightSumDef x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (prodDef_50 x) - IsPrimeSpectrumIdealNormIdealExistsPred46 x) +
      10 * k ^ 2 * IsPrimeSpectrumIdealNormIdealExistsPred46 x + C * finrank ℚ F

end Arithmetic2.PolynomialRingsNs518
