import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.JPolynomialRingsEqPart2

set_option autoImplicit false
namespace MixedShimuraBounds.H
open PureShimura PureShimuraBounds
def IsCoreArithmeticEqPred2798 : Prop := ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → PureShimuraBounds.IsArtinGaloisExistsPred504 F → MatrixLinearNs1292.IsMatrixExistsPred66 F → PolynomialRingsNs736.IsCardExistsPred114 F → PolynomialRingsNs1194.IsPolynomialRingsEqPred1030 F → PolynomialRingsNs1194.IsFinrankLogAbsExistsPred F S → IsPolynomialRingsExistsPred490 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) S
theorem core_arithmetic_prop_lem_802 (abs_sum_le_lem_164 : IsMatrixExistsPred92) (matrix_linear_eq_lem_11552 : IsProdExistsPred10) (cmp : IsMatrixLinearEqPred1446) (con : IsNcardExistsPred28) (matrix_linear_prop_lem_2200 : IsCoreArithmeticEqPred2258) (core_arithmetic_eq_lem_10090 : IsMatrixLinearEqPred1640) (tgt : IsCoreArithmeticEqPred1558) (h : IsCoreArithmeticEqPred2408) (lm : IsPolynomialRingsEqPred1482)
    (schemes_curves_prop_of_mvpoly_poly_lem_68 : WittSubspaceNs918.IsAbsMemPred24 8) (polynomial_rings_eq_lem_5372 : WittSubspaceNs918.IsWittSubspaceIffPred12 8) (val_iff_lem_392 : PolynomialRingsNs1402.IsCompactMatrixNormExistsPred2) (polynomial_rings_eq_lem_4330 : PolynomialRingsNs1402.IsMatrixCardExistsPred4) (card_le_lem_176 : MatrixLinearNs1876.IsCoreArithmeticLePred84) (core_arithmetic_eq_lem_3266 : MatrixLinearNs1876.IsArtinGaloisLtPred24) (artin_galois_eq_lem_5750 : MatrixLinearNs1876.IsFinrankExistsPred96) (matrix_linear_eq_lem_12876 : MatrixLinearNs1876.IsFinrankLePred64) : IsCoreArithmeticEqPred2798 :=
  fun F S g n r s d q v => h cmp con lm schemes_curves_prop_of_mvpoly_poly_lem_68 polynomial_rings_eq_lem_5372 _ S (core_arithmetic_eq_lem_8354 g) (J.core_arithmetic_eq_lem_15700 n fun R _ => core_arithmetic_le_lem_5572 (m := 1) (n := 99) g (by decide) R)
    (matrix_linear_prop_lem_2200 abs_sum_le_lem_164 F S g n r s d) (core_arithmetic_eq_lem_10090 matrix_linear_eq_lem_11552 val_iff_lem_392 polynomial_rings_eq_lem_4330 card_le_lem_176 core_arithmetic_eq_lem_3266 artin_galois_eq_lem_5750 matrix_linear_eq_lem_12876 F S g n q v) (tgt F g r)
end MixedShimuraBounds.H
