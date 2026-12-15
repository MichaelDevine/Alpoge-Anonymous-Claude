import Proofs.MatrixLinear.MatrixLinearNs718PolynomialRingsEq
import Proofs.MatrixLinear.CoreArithmeticNs16MatrixLinearEq
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs718
theorem fin : IsMvpolyPolyMatrixEventuallyPred := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S h => h.den.elim fun e ⟨Δ, m, z, b⟩ => CoreArithmeticNs16.matrix_linear_exists_lem_616 S h e Δ m z b
end MatrixLinearNs2160.MatrixLinearNs718
