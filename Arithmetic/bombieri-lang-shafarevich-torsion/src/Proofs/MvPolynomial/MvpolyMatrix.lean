import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Matrix.MatrixComplexDeriv14

namespace aux_sym_1701

open Matrix MvPolynomial AuxNs2092.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def AuxNs5902 (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end aux_sym_1701
