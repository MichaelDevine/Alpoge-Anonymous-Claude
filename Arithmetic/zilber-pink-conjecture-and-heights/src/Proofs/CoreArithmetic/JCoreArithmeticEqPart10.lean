import Proofs.CoreArithmetic.JMatrixLinearNs1014
import Proofs.ArtinGalois.XMatrixLinearPred94
import Proofs.MatrixLinear.MatrixLinearNs1292MatrixLinearIff
import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura
variable {F : Sc} {S : WittSubspaceNs1120}
theorem core_arithmetic_eq_lem_9368 (h : MatrixLinearNs1292.IsMatrixSumExistsPred8 F) : PolynomialRingsNs1402.CoreArithmeticNs3728 F := fun D R s => let ⟨m, _, E, π, ι, a, b, _⟩ := h D R s; ⟨m, E, π, ι, a, b⟩
end PureShimuraBounds.J
