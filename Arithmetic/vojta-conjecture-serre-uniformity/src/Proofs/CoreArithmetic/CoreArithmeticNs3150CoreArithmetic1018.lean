import Proofs.PolynomialRings.AllDegreesFormIntegralPolynomialRings362

namespace Arithmetic2.Variants.CoreArithmeticNs3150

def coreArithmeticDef_1018 (a N : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

def coreArithmeticDef_1640 (a N : ℕ) : ℕ := 16 * (N + 1) ^ 2 * (a * N + 1) ^ 2

def coreArithmeticDef_1478 (a N : ℕ) : ℕ := 16 * (coreArithmeticDef_1018 a N + 1) * (a * N + N + 2) ^ 4

def coreArithmeticDef_572 (a N : ℕ) : ℕ := 1000 * (a * N + 2) ^ 4

def coreArithmeticDef_2712 (a N : ℕ) : ℕ := 2 * coreArithmeticDef_1640 a N * (64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 + coreArithmeticDef_1640 a N + 3)

def coreArithmeticDef_444 (a N : ℕ) : ℕ :=
  2 * (4 * a * N ^ 2 + 2) * (coreArithmeticDef_1018 a N * (a * N + N + a + 6) + 4 * a * N ^ 2 + 3)

def coreArithmeticDef_2440 (a N : ℕ) : ℕ := 4 * (1 + 4 * a * N ^ 2 + 2 * coreArithmeticDef_1018 a N * (N + 1))

def coreArithmeticDef_1858 (a N : ℕ) : ℕ := coreArithmeticDef_2712 a N + coreArithmeticDef_444 a N

def coreArithmeticDef_2294 (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  AllDegreesForm.polynomialRingsDef_430 coreArithmeticDef_1478 coreArithmeticDef_572 coreArithmeticDef_1858 coreArithmeticDef_2440 B a N

def polynomialRingsDef_964 (B : ℕ → ℕ) (a N : ℕ) : ℕ := 9 * coreArithmeticDef_2294 B a N * (coreArithmeticDef_2294 B a N).factorial

def coreArithmeticDef_1950 (B : ℕ → ℕ) (δ : ℕ) : ℕ := AllDegreesForm.sumDef_630 (coreArithmeticDef_2294 B) δ

end Arithmetic2.Variants.CoreArithmeticNs3150
