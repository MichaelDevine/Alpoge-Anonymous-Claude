module

public import Proofs.CoreArithmetic.AbelianHeightsNs352CoreArithmetic3880
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq
public import Proofs.AbelianHeights.CorollariesNormLePred38
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart44
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart11
public import Proofs.AbelianHeights.CorollariesLe128
public import Proofs.AbelianHeights.CorollariesLocalEq60Part8
public import Proofs.AbelianHeights.CorollariesLocalEq60Part4
public import Proofs.AbelianHeights.CorollariesLocalEq450
public import Proofs.AbelianHeights.CorollariesLocalEq60Part7
public import Proofs.AbelianHeights.CorollariesCoreArithmeticLtPart6

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement

theorem core_arithmetic_eq_lem_24286 : IsNormNeZeroPred2 :=
  abelian_heights_eq_lem_968 abelian_heights_exists_lem_160

theorem core_arithmetic_eq_lem_3476 : PrimeSpectrumValStruct20 :=
  abelian_heights_exists_lem_32 abelian_heights_eq_lem_2600

theorem core_arithmetic_eq_lem_15812 : IsAbelianHeightsEqPred340 := fun hU =>
  (discr_finrank_abs_exists_lem_4 fun ε hε hε' d =>
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, abelian_heights_eq_lem_1248 d ε A hε hε' hA core_arithmetic_eq_lem_3476 abelian_heights_eq_lem_2426
      prime_spectrum_eq_lem_20⟩).2

theorem core_arithmetic_eq_lem_1122 : IsAbelianHeightsEqPred246 :=
  core_arithmetic_prop_lem_3730 zeta_lseries_eq_lem_36 deriv_eq_lem_500 core_arithmetic_eq_lem_24286

theorem core_arithmetic_eq_lem_24964 : IsAbelianHeightsEqPred780 :=
  core_arithmetic_prop_lem_1606 zeta_lseries_eq_lem_36 deriv_eq_lem_500 core_arithmetic_eq_lem_24286
    abelian_heights_eq_lem_1248 core_arithmetic_eq_lem_3476 abelian_heights_eq_lem_2426 prime_spectrum_eq_lem_20

theorem core_arithmetic_eq_lem_5990 : IsAbelianHeightsEqPred1100 :=
  core_arithmetic_eq_lem_8522 core_arithmetic_eq_lem_24964

theorem core_arithmetic_eq_lem_10308 : IsAbelianHeightsEqPred1158 :=
  core_arithmetic_prop_lem_2878 zeta_lseries_eq_lem_36 deriv_eq_lem_500 core_arithmetic_eq_lem_24286
    core_arithmetic_lt_lem_694 core_arithmetic_ne_zero_lem_244 abelian_heights_eq_lem_238 core_arithmetic_eq_lem_23686

theorem core_arithmetic_eq_lem_1800 : IsPrimeExistsPred88 :=
  core_arithmetic_prop_lem_1402 zeta_lseries_eq_lem_36 deriv_eq_lem_500 core_arithmetic_eq_lem_24286

theorem core_arithmetic_eq_lem_12008 : IsAbelianHeightsEqPred1136 :=
  core_arithmetic_prop_lem_3094 zeta_lseries_eq_lem_36 deriv_eq_lem_500 core_arithmetic_eq_lem_24286
    core_arithmetic_eq_lem_15812

theorem core_arithmetic_eq_lem_1968 : IsAbelianHeightsEqPred194 :=
  core_arithmetic_prop_lem_3254 zeta_lseries_eq_lem_36 deriv_eq_lem_500 core_arithmetic_eq_lem_24286
    core_arithmetic_eq_lem_13278

end Corollaries.AbelianHeightsNs352
