module
public import Mathlib

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities

def abelianHeightsDef_282 (b : ℕ) : ℕ := 3 * (b + 1) ^ 2 + 1

def abelianHeightsDef_270 (b : ℕ) : ℕ := 32 * (b + 2) ^ 2

def coreArithmeticDef_2082 (b : ℕ) : ℕ := 27 * abelianHeightsDef_282 b * b ^ 2 * abelianHeightsDef_270 b

def coreArithmeticDef_1088 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def coreArithmeticDef_1300 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def coreArithmeticDef_1366 (b : ℕ) : ℕ := b * ((2 * coreArithmeticDef_2082 b + abelianHeightsDef_270 b + b + 3) * coreArithmeticDef_1088 b + 2)

def polynomialRingsDef_520 (b : ℕ) : ℕ := 2 ^ coreArithmeticDef_1366 b * b * (coreArithmeticDef_1366 b + abelianHeightsDef_270 b) + abelianHeightsDef_270 b

def coreArithmeticDef_1630 (b : ℕ) : ℕ := 2 ^ coreArithmeticDef_1366 b + 1

def coreArithmeticDef_2546 (polynomialRingsDef_1176 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := polynomialRingsDef_1176 b (coreArithmeticDef_1630 b) * (4 * polynomialRingsDef_520 b + 1)

def coreArithmeticDef_234 (polynomialRingsDef_1176 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := polynomialRingsDef_520 b + coreArithmeticDef_2546 polynomialRingsDef_1176 b

def coreArithmeticDef_1338 (polynomialRingsDef_1176 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  coreArithmeticDef_234 polynomialRingsDef_1176 b + 2 ^ (coreArithmeticDef_1366 b + 1) + coreArithmeticDef_2082 b + 4 * polynomialRingsDef_520 b + b + 2 * coreArithmeticDef_1088 b + 1

def artinGaloisDef_944 (polynomialRingsDef_1176 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := 3 * b * (2 * coreArithmeticDef_234 polynomialRingsDef_1176 b + 1) ^ b

def coreArithmeticDef_1172 (b A l D₀ W : ℕ) : ℕ :=
  (b + 2) ^ ((b + 3) * (l + 2)) * (6 * b * (2 * A + 1) ^ b + 1) * (l + D₀ + W + A + b + 2) ^ 2

def coreArithmeticDef_2578 (polynomialRingsDef_1176 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + coreArithmeticDef_1630 b + 4 * polynomialRingsDef_520 b + coreArithmeticDef_1338 polynomialRingsDef_1176 b + (4 * b + 2 + 3 * artinGaloisDef_944 polynomialRingsDef_1176 b) +
    coreArithmeticDef_1172 b (coreArithmeticDef_234 polynomialRingsDef_1176 b) (coreArithmeticDef_1366 b) (coreArithmeticDef_2082 b) (polynomialRingsDef_520 b)

def coreArithmeticDef_1522 (polynomialRingsDef_1176 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  coreArithmeticDef_2578 polynomialRingsDef_1176 b + coreArithmeticDef_1300 b + 2 * coreArithmeticDef_234 polynomialRingsDef_1176 b + 2 * (coreArithmeticDef_2082 b + polynomialRingsDef_520 b + coreArithmeticDef_234 polynomialRingsDef_1176 b * b ^ 2) + 1

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
