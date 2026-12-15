import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableEq82Part2

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily

def coreArithmeticDef_800 (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def coeff_eq_lem_2 (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def coreArithmeticDef_2748 (b : ℕ) : ℝ := coreArithmeticDef_800 b * b
def coreArithmeticDef_1834 (b : ℕ) : ℝ := coreArithmeticDef_800 b * (8 * b)
def coreArithmeticDef_188 (b : ℕ) : ℝ := 8 * b * coreArithmeticDef_800 b
def absDef_452 (b : ℕ) (C₀ : ℝ) : ℝ := coreArithmeticDef_188 b + |C₀| * (2 + coreArithmeticDef_188 b)
def absDef_302 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (coreArithmeticDef_2748 b + (1 + coreArithmeticDef_2748 b) * |C₀| + 10 * b)
def absDef_356 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (coreArithmeticDef_1834 b + 2 * |C₀| + 10 * b) + 2
def coreArithmeticDef_1108 (b : ℕ) (C₀ : ℝ) : ℝ := absDef_302 b C₀ + absDef_356 b C₀ + 2
def absDef_34 (b : ℕ) (C₀ : ℝ) : ℝ := coreArithmeticDef_1108 b C₀ + 20 * b + coreArithmeticDef_188 b + absDef_452 b C₀ + 4 * |C₀|
def coreArithmeticDef_554 (b : ℕ) (C₀ : ℝ) : ℝ := coreArithmeticDef_1108 b C₀ + 20 * b + absDef_302 b C₀ + absDef_452 b C₀
def coreArithmeticDef_2894 (b : ℕ) : ℝ :=
  6 * max (max (max (absDef_34 b (coeff_eq_lem_2 b)) (coreArithmeticDef_554 b (coeff_eq_lem_2 b))) (coreArithmeticDef_1108 b (coeff_eq_lem_2 b))) (absDef_302 b (coeff_eq_lem_2 b))

def coreArithmeticDef_2348 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (coreArithmeticDef_2894 b * k + 1)))

def logSqrtDef_6 (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def coreArithmeticDef_1184 (b n : ℕ) (ε : ℝ) : ℝ := ε / logSqrtDef_6 b n ε
def expDef_34 (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(logSqrtDef_6 b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * coreArithmeticDef_1184 b n ε) ^ b
def sqrtDef_12 (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * coreArithmeticDef_1184 b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (expDef_34 b n ε * (ε * coreArithmeticDef_1184 b n ε) ^ b))))
def coreArithmeticDef_748 (b n : ℕ) (ε : ℝ) : ℝ := expDef_34 b n ε * (coreArithmeticDef_1184 b n ε / b) ^ b
def coreArithmeticDef_2326 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * coreArithmeticDef_1184 b n ε)))
def absDef_126 (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|sqrtDef_12 b n ε + ε * (ε / logSqrtDef_6 b n ε)| + 2)

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

end Arithmetic2.E.ConstantFamily
