import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2048DetExistsPred20
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearEqPart3

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs2048

theorem core_arithmetic_eq_lem_13184 : IsDetExistsPred34 :=
  matrix_linear_eq_lem_8254
    (by intro L _ _ _ _ H _; exact matrix_linear_prop_lem_1840 H)
    (by intro L _ _ _ _ H _ h h3 hinj α β hα; exact matrix_linear_le_lem_1200 h h3 hinj α β hα)

end PureShimura.MatrixLinearNs2048
