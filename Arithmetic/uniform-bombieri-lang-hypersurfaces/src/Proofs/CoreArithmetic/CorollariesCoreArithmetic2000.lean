module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumIdealPart3
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumIdealPart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem core_arithmetic_prop_lem_2000 (hKr : IsMvpolyPolyPrimeExistsPred6) (h_eq_hyp_8782 : MvpolyPolyCoeffStruct14)
    (h_step_hyp_15964 : IsMatrixDetPrimeExistsPred6) (h_ne_zero_hyp_832 : IsMatrixDetPrimeEqZeroPred)
    (h_le_hyp_4844 : IsPolyPrimeNatDegExistsPred2) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (polynomialRingsDef_310 : MvpolyPolyIdealStruct30)
    (h_step_hyp_34332 : PolyIdealHasSumStruct) (h_step_hyp_9082 : IsPrimeZmodExistsPred22) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred)
    (h_eq_hyp_2486 : IsAbelianHeightsIffPred10) (h_eq_hyp_2228 : IsAnalyticOrderEqZeroPred) (h_coeff_eq_hyp_4 : IsAbelianHeightsEqPred250) (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2)
    (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12) (h_step_hyp_29500 : WittSubspaceFactorsNs) (h_step_hyp_56518 : PrimeSpectrumIdealNormIdealStruct22)
    (h_eq_hyp_2758 : IdealNormIdealDiscrStruct) (hD : IsMatrixPrimeCardExistsPred2) (h_step_hyp_44922 : PrimeProdZmodStruct) : IsAbelianHeightsEqPred944 := by
  intro hL
  have hT : AbelianHeightsStruct128 := ⟨hKr, h_eq_hyp_8782, h_step_hyp_15964, h_ne_zero_hyp_832, h_le_hyp_4844, h_step_hyp_22306, polynomialRingsDef_310, h_step_hyp_34332, h_step_hyp_9082, h_step_hyp_9506, h_eq_hyp_2486, h_eq_hyp_2228,
    h_coeff_eq_hyp_4, h_mem_hyp_660, h_le_hyp_7008, h_eq_hyp_5290, val_fld_4384⟩
  exact ⟨abelian_heights_prop_lem_232 hT h_step_hyp_29500 h_step_hyp_56518 h_eq_hyp_2758 hD h_step_hyp_44922 hL,
    abelian_heights_prop_lem_314 hT h_step_hyp_29500 h_step_hyp_56518 h_eq_hyp_2758 hL⟩

end Corollaries
