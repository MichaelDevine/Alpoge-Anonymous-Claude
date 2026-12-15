import Proofs.CoreArithmetic.MCoreArithmeticExists
import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.ArtinGalois.MatrixLinearNs1452ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.ArtinGaloisNs2390

theorem core_arithmetic_eq_lem_23714 {F : ℕ → ℕ} (g : PureShimuraBounds.PolynomialRingsNs712 F) (o : PureShimura.MatrixLinearNs2048.IsCoreArithmeticExistsPred270) : PureShimuraBounds.M.IsCoreArithmeticExistsPred270 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) := fun D R s =>
  PureShimuraBounds.MatrixLinearNs1452.artin_galois_exists_lem_718 o D s.1 s.2.1.1 ((g.polynomial_rings_le_lem_1280 (R := R) (j := 1)).trans (g.IsMatrixLinearLePred76 (R := R) 1))

end PureShimura.MatrixLinearNs2048.ArtinGaloisNs2390
