import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.MatrixLinear.CoreArithmeticNs3002Le70
import Proofs.MatrixLinear.CoreArithmeticNs1124MvpolyPolyEq

set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs238.W
open UniformPoints2.W UniformPoints2.CoreArithmeticNs1124
theorem core_arithmetic_le_lem_142 (s : ℕ) : mvpoly_poly_eq_lem_10 s s s ≤ E (100 ^ 1) s := by
  unfold mvpoly_poly_eq_lem_10
  exact AbelianHeightsNs314.mono (j := 14) (.add (.mul (.add (.mul .coreArithmeticDef_56 (.add (.add (.mul (.mul .coreArithmeticDef_56 .coreArithmeticDef_56) (.mul (.mul .abelian_heights_le_lem_14 .coreArithmeticDef_56) .coreArithmeticDef_56))
    (.mul (.computable_eq_lem_30 (.mul (.mul .coreArithmeticDef_56 (.mul .coreArithmeticDef_56 (.add .coreArithmeticDef_56 .coreArithmeticDef_56))) .coreArithmeticDef_56)) .coreArithmeticDef_56)) (.mul .coreArithmeticDef_56 .coreArithmeticDef_56))) (.mul .coreArithmeticDef_56 (.mul .coreArithmeticDef_56 (.add .coreArithmeticDef_56 .coreArithmeticDef_56)))) .coreArithmeticDef_56) (.mul (.computable_eq_lem_30 .coreArithmeticDef_56) .coreArithmeticDef_56))
theorem core_arithmetic_eq_lem_11002 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) (eta : UniformBounds.IsPolyEqPred8) : UniformPoints2.W.IsLinIndepSumLePred := by
  refine ⟨fun s => mvpoly_poly_eq_lem_10 s s s, core_arithmetic_le_lem_142, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := UniformBounds.CoreArithmeticNs3002.matrix_linear_exists_of_mvpoly_poly_lem_10 matrixLinearDef_1116 val_iff_lem_160 f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => submodule_le_lem_26 _ a b (h g u)⟩
end UniformPoints2.ArtinGaloisNs238.W
