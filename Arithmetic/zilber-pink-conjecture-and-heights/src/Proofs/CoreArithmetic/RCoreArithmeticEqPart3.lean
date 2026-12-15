import Proofs.CoreArithmetic.RZmodZmod
import Proofs.MatrixLinear.RMatrixLinearEqPart4
import Proofs.MatrixLinear.LCoreArithmeticNs1650
set_option autoImplicit false
namespace PureShimura.R
theorem core_arithmetic_eq_lem_21286 : IsArtinGaloisLtPred84 := fun _ _ _ h _ h' => (L.matrix_linear_le_lem_378 h h').imp fun _ a => a.2
theorem ideal_le_lem_80 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) : IsArtinGaloisExistsPred504 := zmodZmodDef matrix_linear_exists_lem_470 sqrtNormIntegralDef witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 core_arithmetic_eq_lem_21286
end PureShimura.R
