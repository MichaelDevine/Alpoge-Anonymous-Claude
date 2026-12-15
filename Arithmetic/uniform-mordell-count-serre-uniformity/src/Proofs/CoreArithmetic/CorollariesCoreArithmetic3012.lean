module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart61
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart103
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart95
public import Proofs.PolynomialRings.CorollariesMvpolyPolyStruct98
public import Proofs.AbelianHeights.CorollariesMapsMatrixLinear1164
public import Proofs.MatrixLinear.CorollariesZetaLseries2
public import Proofs.AbelianHeights.CorollariesCoeffEq288
public import Proofs.CombinatoricsGraph.CorollariesCoeffEq720Part2
public import Proofs.AbelianHeights.CorollariesZmodNeZeroPart6
public import Proofs.AbelianHeights.CorollariesNormNeZero
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart98
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart59
public import Proofs.AbelianHeights.CorollariesLinIndep48Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart41
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries

private theorem core_arithmetic_prop_lem_3012 (hE : AbelianHeightsStruct92)
    (hT : IsAbelianHeightsEqPred266) (hC : IsPrimeExistsPred24)
    (hS : IsPrimeExistsPred144) (hM : IsPrimeEventuallyPred6) (hF : IsAbelianHeightsEventuallyPred4)
    (hB : IsPolyEventuallyPred) :
    PrimeStruct160 :=
  hT hE (abelian_heights_eq_zero_lem_104 hC hS hM hF hB core_arithmetic_eq_lem_446 core_arithmetic_eq_lem_8366)

private theorem core_arithmetic_prop_lem_790 (hS : IsPrimeExistsPred144)
    (hG : IsSurjIffPred2) (hL : IsPrimeProdZmodNeZeroPred) : PrimeStruct160 :=
  core_arithmetic_prop_lem_3012 polynomial_rings_lt_lem_30
    coeff_abs_exists_lem_2 abelian_heights_eq_lem_1040 hS
    (prime_eq_lem_172 hG core_arithmetic_eq_lem_15050 hL abelian_heights_eq_lem_258)
    matrix_linear_eq_lem_1510 combinatorics_graph_eq_lem_680

theorem core_arithmetic_eq_lem_22336 : PrimeStruct160 :=
  core_arithmetic_prop_lem_790 abelian_heights_lt_lem_148
    (core_arithmetic_eq_lem_22554 deriv_eq_lem_500)
    (abelian_heights_ne_zero_lem_370 (core_arithmetic_eq_lem_5232 deriv_eq_lem_500)
      core_arithmetic_eq_lem_15050)

end Corollaries
