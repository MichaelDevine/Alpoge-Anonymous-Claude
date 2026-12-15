module
public import Proofs.AbelianHeights.CorollariesCoprimeSeparableCoeff
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart54
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart65
public import Proofs.AbelianHeights.CorollariesPrimeNeZero
public import Proofs.WittSubspace.CorollariesPadicNormIff
public import Proofs.CoreArithmetic.CorollariesSumLe188

@[expose] public section

namespace Corollaries

theorem core_arithmetic_prop_lem_364 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (hL : IsAbelianHeightsEqPred374) (h_eq_hyp_3940 : IsCardNeZeroPred10) (h_le_hyp_930 : IsAbelianHeightsEqPred520)
    (hE : IsAbelianHeightsEqPred876)
    (hI : IsAbelianHeightsEqPred632) : IsAbelianHeightsEqPred384 := fun K c hK hc ↦
  hI c (abelianHeightsDef_488 K) abelian_heights_lt_lem_152 (core_arithmetic_prop_lem_314 hA h_step_hyp_44120)
    (core_arithmetic_prop_lem_2092 hA h_step_hyp_44120 hU hP hS hL h_eq_hyp_3940 h_le_hyp_930 hE K hK) hc

theorem core_arithmetic_prop_lem_1296 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (hL : IsAbelianHeightsEqPred374) (h_eq_hyp_3940 : IsCardNeZeroPred10) (h_le_hyp_930 : IsAbelianHeightsEqPred520)
    (hE : IsAbelianHeightsEqPred876)
    (hR : IsAbelianHeightsEqPred860) (hI : IsAbelianHeightsEqPred114) :
    IsAbelianHeightsEqPred864 := fun K c hK hc ↦
  hI c (abelianHeightsDef_488 K) abelian_heights_lt_lem_152 (core_arithmetic_prop_lem_314 hA h_step_hyp_44120) (hR c hc)
    (core_arithmetic_prop_lem_2092 hA h_step_hyp_44120 hU hP hS hL h_eq_hyp_3940 h_le_hyp_930 hE K hK)

theorem core_arithmetic_prop_lem_1532 (hA : IsAbelianHeightsEqPred462) (h_step_hyp_44120 : IsAbelianHeightsEqPred84)
    (hU : IsAbelianHeightsEqPred1052) (hP : IsAbelianHeightsEqPred160) (hS : IsAbelianHeightsEqPred62)
    (hL : IsAbelianHeightsEqPred374) (h_eq_hyp_3940 : IsCardNeZeroPred10) (h_le_hyp_930 : IsAbelianHeightsEqPred520)
    (hE : IsAbelianHeightsEqPred876)
    (hR : IsAbelianHeightsEqPred34) (hI : IsAbelianHeightsEqPred946) :
    IsAbelianHeightsEqPred790 := fun K E hK hM ↦
  hI (abelianHeightsDef_488 K) E abelian_heights_lt_lem_152 (core_arithmetic_prop_lem_314 hA h_step_hyp_44120)
    (hR E core_arithmetic_eq_lem_7074 hM)
    (prod_mem_lem_208 witt_subspace_eq_lem_3480 core_arithmetic_eq_lem_7074) core_arithmetic_eq_lem_18572
    (core_arithmetic_prop_lem_2092 hA h_step_hyp_44120 hU hP hS hL h_eq_hyp_3940 h_le_hyp_930 hE K hK)

end Corollaries
