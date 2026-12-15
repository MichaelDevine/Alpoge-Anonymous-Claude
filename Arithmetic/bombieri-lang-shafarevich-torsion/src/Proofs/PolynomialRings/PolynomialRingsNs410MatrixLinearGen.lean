import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace PolynomialRingsNs410

open Matrix MvPolynomial CoreArithmeticNs1168.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def MatrixLinearGenNs (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end PolynomialRingsNs410
