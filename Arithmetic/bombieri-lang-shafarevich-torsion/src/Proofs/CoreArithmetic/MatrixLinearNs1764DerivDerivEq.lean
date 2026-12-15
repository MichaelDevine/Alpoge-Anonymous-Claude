import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.MatrixLinear.MatrixLinearNs1764DetSumExists
set_option autoImplicit false

namespace UniformPoints2.MatrixLinearNs1764
theorem has_deriv_deriv_eq_lem_10 : UniformPoints2.IsPolynomialRingsEqPred730 := fun _ _ _ _ _ _ _ _ _ _ z _ f _ _ ξ top matrix_linear_le_lem_2338 q hq =>
  have := matrix_linear_le_lem_2338.formallySmooth
  tangent_2 ξ top z f.tb q fun _ m => hq m
end UniformPoints2.MatrixLinearNs1764
