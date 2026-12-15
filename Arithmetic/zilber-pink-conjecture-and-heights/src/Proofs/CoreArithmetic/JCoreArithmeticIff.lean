import Proofs.CoreArithmetic.JCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart3
import Proofs.CoreArithmetic.PSumEq34
import Proofs.CombinatoricsGraph.PCombinatoricsGraphNePart2
import Proofs.PolynomialRings.QMvpolyPolyCard

set_option autoImplicit false
namespace CoreArithmeticNs1418.J
open MatrixLinearNs2372 CoreArithmeticNs2720

theorem core_arithmetic_iff_lem_726 : P.IsConvexLtPred := P.M.matrix_linear_lt_lem_394 (core_arithmetic_eq_lem_25584 ⟨⟩)
theorem core_arithmetic_iff_lem_596 (g M : ℕ) (hM : 0 < M) (T : Finset (MatrixLinearNs1568 g M)) : T ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 T :=
  core_arithmetic_iff_lem_96.trans (SchemeSetting.abelian_heights_iff_lem_14 hM T)
theorem core_arithmetic_eq_lem_4152 : IsAbelianHeightsEqPred770 := core_arithmetic_eq_lem_2398 core_arithmetic_eq_lem_740.2.2.2.2.2.1 MatrixLinearNs1854.matrix_linear_eq_lem_5726

structure CoreArithmeticNs706 : Prop where
  top : IsMatrixLinearEqPred862
  good : IsAbelianHeightsLtPred4
  polynomial_rings_eq_lem_2514 : P.IsDetNeZeroPred8
  deriv_sum_eq_of_coeff_lem : P.IsComplexAnalyticEqPred234
  deriv_eq_lem_502 : P.IsComplexAnalyticEqPred176
  core_arithmetic_eq_lem_1910 : P.IsComplexAnalyticEqPred70
  card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22
  matrix_linear_eq_lem_4310 : MatrixDetCoprimeStruct2
  cut : Q.MvpolyPolyCardStruct40
  eqn : Q.artin_galois_eq_lem_1176

theorem core_arithmetic_eq_lem_15276 (o : CoreArithmeticNs706) : PolynomialRingsNs966 :=
  have c := P.matrix_linear_mem_lem_244 core_arithmetic_iff_lem_726
  o.top o.good core_arithmetic_eq_lem_7210 core_arithmetic_eq_lem_24072
    (o.core_arithmetic_eq_lem_1910 core_arithmetic_iff_lem_726 o.polynomial_rings_eq_lem_2514 (o.deriv_sum_eq_of_coeff_lem core_arithmetic_iff_lem_726 c o.polynomial_rings_eq_lem_2514 (P.sum_lt_lem_180 core_arithmetic_iff_lem_726 c P.core_arithmetic_ne_zero_lem_612 o.polynomial_rings_eq_lem_2514)) (o.deriv_eq_lem_502 core_arithmetic_iff_lem_726 c o.polynomial_rings_eq_lem_2514)) core_arithmetic_eq_lem_6310 o.card_le_of_mvpoly_poly_lem_20
    (MatrixLinearNs1854.matrix_linear_eq_lem_9222 core_arithmetic_eq_lem_22106 o.matrix_linear_eq_lem_4310) (o.eqn (core_arithmetic_eq_lem_21038 ⟨⟩) o.cut) core_arithmetic_eq_lem_4152 (MatrixLinearNs1854.matrix_linear_eq_lem_12960 core_arithmetic_eq_lem_22106)

end CoreArithmeticNs1418.J
