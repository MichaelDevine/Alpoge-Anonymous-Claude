module
public import Proofs.AbelianHeights.CorollariesLogNormAbs
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2498
public import Proofs.AbelianHeights.CorollariesAbstractAbelianHeights852
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart48
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart69
public import Proofs.MatrixLinear.CorollariesMvpolyPoly824
public import Proofs.PolynomialRings.CorollariesPolynomialRings726
public import Proofs.MatrixLinear.CorollariesMatrixLinearDvd
public import Proofs.WittSubspace.CorollariesWittSubspaceDvdPart2
public import Proofs.WittSubspace.CorollariesMatrixLinearEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart14
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart5
public import Proofs.AbelianHeights.CorollariesValuesAbelianHeightsValues
public import Proofs.WittSubspace.CorollariesPadicEq26
public import Proofs.AbelianHeights.CorollariesAbelianHeights318
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart15
public import Proofs.AbelianHeights.CorollariesAbelianHeights142
public import Proofs.AbelianHeights.CorollariesLogHeightLePart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart2

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_14280 : IsPrimeNeZeroPred18 ∧ IsPadicValPrimeNeZeroPred2 ∧ IsPrimeNeZeroPred :=
  core_arithmetic_prop_lem_1712 abelian_heights_eq_lem_3076 abelian_heights_eq_lem_1978
    abelian_heights_eq_lem_2932 prime_eq_lem_84

theorem core_arithmetic_prop_lem_314 (hA : IsAbelianHeightsEqPred462)
    (h_step_hyp_44120 : IsAbelianHeightsEqPred84) : IsAbelianHeightsEqPred852 :=
  h_step_hyp_44120 abelian_heights_lt_lem_152.1 abs_lt_lem_488 core_arithmetic_dvd_lem_94 hA

theorem core_arithmetic_prop_lem_3376 (hA : IsAbelianHeightsEqPred462) (hU : IsAbelianHeightsEqPred1052)
    (hP : IsAbelianHeightsEqPred160) : IsLogPrimeInjNeZeroPred abelianHeightsDef_668 :=
  hP abelian_heights_lt_lem_152.1 abs_lt_lem_488 core_arithmetic_dvd_lem_94 (hU hA core_arithmetic_dvd_lem_94)
    (prime_eq_lem_180 core_arithmetic_dvd_lem_94) (polynomial_rings_eq_lem_146 matrix_linear_eq_lem_10924)
    matrix_linear_eq_lem_14098 witt_subspace_eq_lem_3424

theorem core_arithmetic_prop_lem_2092 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (hL : IsAbelianHeightsEqPred374) (h_eq_hyp_3940 : IsCardNeZeroPred10) (h_le_hyp_930 : IsAbelianHeightsEqPred520)
    (hE : IsAbelianHeightsEqPred876) : IsAbelianHeightsEqPred524 := fun K hK ↦
  hE K (hL K abelian_heights_lt_lem_152.2.1 (core_arithmetic_prop_lem_3376 hA hU hP)
      core_arithmetic_eq_lem_14280.2.1 core_arithmetic_eq_lem_14280.2.2 (hS K hK))
    (h_le_hyp_930 (core_arithmetic_prop_lem_314 hA h_step_hyp_44120) abelian_heights_lt_lem_152.2.1 h_eq_hyp_3940)

theorem core_arithmetic_prop_lem_3064 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (hL : IsAbelianHeightsEqPred374) (h_eq_hyp_3940 : IsCardNeZeroPred10) (h_le_hyp_930 : IsAbelianHeightsEqPred520)
    (hE : IsAbelianHeightsEqPred876) (hD : IsAbelianHeightsEqPred926) : IsAbelianHeightsEqPred696 :=
  fun K hK ↦ hD _ (core_arithmetic_prop_lem_2092 hA h_step_hyp_44120 hU hP hS hL h_eq_hyp_3940 h_le_hyp_930 hE K hK)

theorem core_arithmetic_prop_lem_1528 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (h_eq_hyp_3940 : IsCardNeZeroPred10) (hT : IsAbelianHeightsEqPred968)
    (hR : IsAbelianHeightsEqPred904) : IsAbelianHeightsEqPred510 := fun K hK ↦
  hR _ abelian_heights_eq_lem_628 core_arithmetic_eq_lem_6572
    (hT K abelian_heights_lt_lem_152.2.2.2 (core_arithmetic_prop_lem_314 hA h_step_hyp_44120)
      (core_arithmetic_prop_lem_3376 hA hU hP) core_arithmetic_eq_lem_14280.1 core_arithmetic_eq_lem_14280.2.1
      core_arithmetic_eq_lem_14280.2.2 (hS K hK) h_eq_hyp_3940)

theorem core_arithmetic_prop_lem_1392 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (h_eq_hyp_3940 : IsCardNeZeroPred10) (hT : IsAbelianHeightsEqPred968)
    (hR : IsAbelianHeightsEqPred904) (hC : IsAbelianHeightsEqPred216) :
    IsAbelianHeightsEqPred28 := fun K hK ↦
  hC _ abs_lt_lem_488 (core_arithmetic_prop_lem_1528 hA h_step_hyp_44120 hU hP hS h_eq_hyp_3940 hT hR K hK)

theorem core_arithmetic_prop_lem_3076 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (hL : IsAbelianHeightsEqPred374) (h_eq_hyp_3940 : IsCardNeZeroPred10) (h_le_hyp_930 : IsAbelianHeightsEqPred520)
    (hE : IsAbelianHeightsEqPred876) (hT : IsAbelianHeightsEqPred968)
    (hR : IsAbelianHeightsEqPred904) (hC : IsAbelianHeightsEqPred216)
    (hI : IsAbelianHeightsEqPred720) : IsAbelianHeightsEqPred526 := fun K c hK hc ↦
  hI c (abelianHeightsDef_488 K) (abelianHeightsDef_252 K) hc
    (core_arithmetic_prop_lem_2092 hA h_step_hyp_44120 hU hP hS hL h_eq_hyp_3940 h_le_hyp_930 hE K hK)
    (core_arithmetic_prop_lem_314 hA h_step_hyp_44120) abelian_heights_lt_lem_152.2.2.1 abelian_heights_lt_lem_152.2.1
    (core_arithmetic_prop_lem_1392 hA h_step_hyp_44120 hU hP hS h_eq_hyp_3940 hT hR hC K hK)

theorem core_arithmetic_prop_lem_2922 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (hL : IsAbelianHeightsEqPred374) (h_eq_hyp_3940 : IsCardNeZeroPred10) (h_le_hyp_930 : IsAbelianHeightsEqPred520)
    (hE : IsAbelianHeightsEqPred876) (hSM : IsLogEqPred14)
    (hMin : IsLogEqPred10) : IsAbelianHeightsEqPred1098 := fun K hK ↦
  hMin _ (core_arithmetic_prop_lem_2092 hA h_step_hyp_44120 hU hP hS hL h_eq_hyp_3940 h_le_hyp_930 hE K hK)
    (hSM abelian_heights_eq_lem_238 bij_eq_lem_12) abelian_heights_lt_lem_152
    log_height_eq_lem_72

end Corollaries
