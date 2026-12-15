import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def IsPolynomialRingsEqPred406 : Prop := IsArtinGaloisEqPred1498 CoreArithmeticNs186 → IsMatrixLinearEqPred374

end OptimalSubvarieties.PolynomialRingsNs58
