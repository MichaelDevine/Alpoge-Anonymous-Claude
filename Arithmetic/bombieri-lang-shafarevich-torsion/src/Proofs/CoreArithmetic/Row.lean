import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.CoreArithmeticNs1118TensorPower
set_option autoImplicit false

theorem CanonicalHeights.P.row (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (matrixCoeffSumDef : CanonicalHeights.MvpolyPolyIdealStruct58) : CanonicalHeights.IsMatrixLinearEqPred532 := fun _ _ _ _ _ _ _ _ _ _ _ _ m =>
  m.tor.exact.elim fun L h ν a b hb => CanonicalHeights.P.CoreArithmeticNs1118.matrix_linear_prop_of_matrix_lem core_arithmetic_eq_lem_17394 matrixCoeffSumDef (m.ext L h) m.cut m.le.1 ν a b hb
