import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928

namespace Deduction
namespace ConvexMeasureNs364

open Complex

noncomputable section

def sumDef_418 (σ : ℝ) : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ

def coreArithmeticDef_1506 (l A M T : ℝ) : ℝ :=
  2 / Real.pi * (l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M) +
    8 / Real.pi * (l / 2 + 3 / 2 * M + 3 / 2 * A) +
    4 / Real.pi * (l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10))

def logDef_72 (l A M x : ℝ) : ℝ :=
  √(x + √x) * coreArithmeticDef_1506 l A M (2 * (√x + 1)) + 4 * (l + 3 * A + 3 * M) +
    M * (√x / 2 + Real.log (x + √x) + 3) + A * (Real.log (x + √x) + 3)

end

end ConvexMeasureNs364
end Deduction
