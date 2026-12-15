import Proofs.PolynomialRings.CoreArithmeticNs3364PolynomialRings366
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210
import Proofs.WittSubspace.Arithmetic2DiscrLogAbs
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122
import Proofs.WittSubspace.FLogNorm

namespace Arithmetic2.TowerConstants
open E WittSubspaceNs70

def coreArithmeticDef_2322 (a k : ℕ) : ℕ := (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8)

def coreArithmeticDef_868 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (coreArithmeticDef_2322 a k) + 1) * coreArithmeticDef_2322 a k

def coreArithmeticDef_2768 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

def coreArithmeticDef_2280 : ℕ → ℕ → ℕ := coreArithmeticDef_2768 (coreArithmeticDef_868 CoreArithmeticNs3364.polynomialRingsDef_366)

def combinatoricsGraphDef (d t : ℕ) : ℕ := max ((17 + 3 * matrixLinearDef_1332 d t ^ 2) * d) (CoreArithmeticNs156.coreArithmeticDef_260 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) + 1)

def size (d t : ℕ) : ℕ := blockSize (polynomialRingsDef_1122 CoreArithmeticNs156.coreArithmeticDef_32 CoreArithmeticNs156.coreArithmeticDef_260 CoreArithmeticNs156.coreArithmeticDef_2392 d t)

def coreArithmeticDef_922 (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  coreArithmeticDef_1432 F.wittSubspaceDef_370 d t (B (combinatoricsGraphDef d t) (size d t)) ((B (combinatoricsGraphDef d t) (size d t) + 1) * size d t)

def coreArithmeticDef_1928 (d t : ℕ) : ℕ := coreArithmeticDef_922 coreArithmeticDef_2280 d t

end Arithmetic2.TowerConstants
