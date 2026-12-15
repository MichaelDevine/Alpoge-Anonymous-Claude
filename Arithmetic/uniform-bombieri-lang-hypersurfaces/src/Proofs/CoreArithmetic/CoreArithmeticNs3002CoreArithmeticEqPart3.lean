import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.MatrixLinear.CoreArithmeticNs3002Le70
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002

theorem core_arithmetic_eq_lem_12294 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) (eta : UniformBounds.IsPolyEqPred8) : UniformBounds.IsMvpolyPolyTotDegExistsPred30 := fun N B m =>
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ f ξ => matrix_linear_exists_of_mvpoly_poly_lem_10 matrixLinearDef_1116 val_iff_lem_160 f eta (N := N) (B := B) (m := m) (a := 2 * N * m) rfl rfl ξ⟩

end UniformBounds.CoreArithmeticNs3002
