import Proofs.PolynomialRings.AllDegreesFormIntegralPolynomialRings362
import Proofs.CombinatoricsGraph.DSizeCombinatoricsGraphEq

namespace Arithmetic2.AllDegreesForm
open Arithmetic2.D

def IsCombinatoricsGraphLePred84 (a N : ℕ) : ℕ := (combinatoricsGraphDef_424 a N 0 + 1) * (64 * (a + N + 2) ^ 8)
def abelianHeightsDef_626 (a N : ℕ) : ℕ := 64 * (a + N + 2) ^ 8
def coreArithmeticDef_2712 (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def coreArithmeticDef_444 (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def mvpolyPolyInjDef_10 (a N : ℕ) : ℕ := coreArithmeticDef_2712 a N + coreArithmeticDef_444 a N
def coreArithmeticDef_2440 (a N : ℕ) : ℕ := (a + N + 2) ^ 16
def coreArithmeticDef_2294 (B : ℕ → ℕ) (a N : ℕ) : ℕ := polynomialRingsDef_430 IsCombinatoricsGraphLePred84 abelianHeightsDef_626 mvpolyPolyInjDef_10 coreArithmeticDef_2440 B a N

end Arithmetic2.AllDegreesForm
