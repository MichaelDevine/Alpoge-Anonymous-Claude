import Proofs.PolynomialRings.Arithmetic2MvpolyPolySupp

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k)
end Arithmetic2
