import Proofs.MatrixLinear.PolynomialRingsNs1764ArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticNs2006ContEq14

set_option autoImplicit false
namespace MixedShimuraBounds.PolynomialRingsNs1764
open PureShimura MixedShimura
theorem matrix_linear_eq_lem_7164 (pd : MatrixLinearNs806.ArtinGaloisNs40) (F : ℕ → ℕ) (g : PureShimuraBounds.PolynomialRingsNs712 F) : IsCoreArithmeticExistsPred32 F := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, matrix_linear_lt_lem_256 (MixedShimuraBounds.CoreArithmeticNs2006.core_arithmetic_eq_lem_7150 h a b) (PureShimuraBounds.K.absDef (PureShimuraBounds.K.coreArithmeticDef_1832 g a.1) (R + R) 1)⟩
theorem core_arithmetic_prop_lem_1374 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (l1 : IsFinrankIffPred4) (tac_step_4 : OptimalSubvarieties.IsMatrixExistsPred246 8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 8)
    (fa : ∀ S, IsPolynomialRingsEqPred S → ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → ∀ i : MatrixLinearNs1568 g M, Nonempty (CoreArithmeticNs1898 S i)) : IsPolynomialRingsEqPred156 :=
  matrix_linear_prop_lem_1960 a x y l1 tac_step_4 al fa (matrix_linear_eq_lem_7164 y.pd)
end MixedShimuraBounds.PolynomialRingsNs1764
