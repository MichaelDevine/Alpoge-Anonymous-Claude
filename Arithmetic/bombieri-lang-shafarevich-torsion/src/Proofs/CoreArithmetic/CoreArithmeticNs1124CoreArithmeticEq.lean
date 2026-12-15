import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.MatrixLinear.CoreArithmeticNs3002Le70
import Proofs.MatrixLinear.CoreArithmeticNs1124MvpolyPolyEq

set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs1124
theorem core_arithmetic_eq_lem_11002 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) (eta : UniformBounds.IsPolyEqPred8) : UniformPoints2.IsLinIndepSumLePred := by
  refine ⟨_, computable_eq_lem_1040, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := UniformBounds.CoreArithmeticNs3002.matrix_linear_exists_of_mvpoly_poly_lem_10 matrixLinearDef_1116 val_iff_lem_160 f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => submodule_le_lem_26 _ a b (h g u)⟩
end UniformPoints2.CoreArithmeticNs1124
