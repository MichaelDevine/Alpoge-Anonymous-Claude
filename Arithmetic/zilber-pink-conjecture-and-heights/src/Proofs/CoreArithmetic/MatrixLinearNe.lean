import Proofs.CoreArithmetic.JMatrixLinearNs1014
import Proofs.ArtinGalois.XMatrixLinearPred94
import Proofs.MatrixLinear.MCoprimeMemPred8

theorem PureShimuraBounds.J.matrix_linear_ne_zero_lem_412 {F : J.Sc} {S : PureShimura.WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (h : M.IsDiscrPrimeValExistsPred F S) : X.IsDiscrPrimeValExistsPred F S := fun D R s e =>
  (h D R s e).imp fun _ c => ⟨c.1, D.n, s.2.1.1.trans (J.core_arithmetic_le_lem_8 g R), c.2⟩
