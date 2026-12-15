import Proofs.MatrixLinear.CoreArithmeticNs2858MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs2568ArtinGaloisNs2632

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs2858

theorem core_arithmetic_eq_lem_236 : TensorLiouvilleNs18 (A 100) := matrix_linear_eq_lem_2364 PureShimura.BinaryPolynomial.MatrixLinearNs2568.matrix_linear_eq_lem_11980 K.CoreArithmeticNs186.matrix_linear_lt_lem_10 K.CoreArithmeticNs186.val_ne_lem_12
theorem core_arithmetic_eq_lem_14104 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : TensorLiouvilleNs18 (IsCombinatoricsGraphLePred60 F) := core_arithmetic_eq_lem_236.mono (K.core_arithmetic_le_lem_2526 g (n := 99) (by omega))

end PureShimuraBounds.CoreArithmeticNs2858
