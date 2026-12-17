import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3

namespace AuxNs288
namespace AuxNs1312

open Complex

noncomputable section

def sumDef_158 (σ : ℝ) : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ

def aux_sym_5676 (l A M T : ℝ) : ℝ :=
  2 / Real.pi * (l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M) +
    8 / Real.pi * (l / 2 + 3 / 2 * M + 3 / 2 * A) +
    4 / Real.pi * (l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10))

def logDef_135 (l A M x : ℝ) : ℝ :=
  √(x + √x) * aux_sym_5676 l A M (2 * (√x + 1)) + 4 * (l + 3 * A + 3 * M) +
    M * (√x / 2 + Real.log (x + √x) + 3) + A * (Real.log (x + √x) + 3)

end

end AuxNs1312
end AuxNs288
