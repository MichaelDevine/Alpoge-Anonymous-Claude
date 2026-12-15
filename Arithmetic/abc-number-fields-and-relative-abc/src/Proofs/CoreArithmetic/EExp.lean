import Proofs.PolynomialRings.Arithmetic2PrimitiveElementConstant
import Proofs.CoreArithmetic.EAbsLe2044Part3

namespace Arithmetic2.E
open WittSubspaceNs70 AbcStatement

namespace CoreArithmeticNs3956

variable {h y c c' a b : ℕ}

theorem Below.exp (ha : Below h y c a) : Below (h + 1) y c (2 ^ a) :=
  Nat.pow_le_pow_right two_pos ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : Below h y 0 k)
include hy hk

omit hy hk

end CoreArithmeticNs3956
open CoreArithmeticNs3956

end Arithmetic2.E
