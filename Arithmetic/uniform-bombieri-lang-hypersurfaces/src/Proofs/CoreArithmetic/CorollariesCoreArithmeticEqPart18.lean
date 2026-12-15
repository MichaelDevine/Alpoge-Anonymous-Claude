module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart41
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq
public import Proofs.AbelianHeights.CorollariesNormLePred38
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart44

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_24286 : IsNormNeZeroPred2 :=
  abelian_heights_eq_lem_968 abelian_heights_exists_lem_160

theorem core_arithmetic_eq_lem_3544 : PrimeProdZmodStruct :=
  have hu := zeta_lseries_eq_lem_36
  have hf := deriv_eq_lem_500
  have hg := core_arithmetic_eq_lem_22554 hf
  have hn := core_arithmetic_eq_lem_5232 hf
  have hb := abs_eq_lem_422 hu
    (abelian_heights_eq_lem_1572 hg hn matrix_linear_eq_lem_10250) core_arithmetic_eq_lem_15412
    core_arithmetic_eq_lem_24286
  have hc := abelian_heights_eq_lem_1646 hb
    (abelian_heights_eq_lem_838 hu hg hn matrix_linear_eq_lem_10074)
  prime_eq_lem_8 abelian_heights_eq_lem_3224
    (abelian_heights_eq_lem_2376 polynomial_rings_eq_lem_3828) core_arithmetic_eq_lem_24924 hc

end Corollaries
