module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries

theorem core_arithmetic_prop_lem_2162 (h_step_hyp_61222 : CoreArithmeticNs1998) (h_step_hyp_36902 : MatrixLinearNs2628) (hMod : IsMatrixPrimeZmodExistsPred6)
    (h_eq_hyp_8428 : IsDiscrCoeffSumExistsPred) (h_step_hyp_58250 : CombinatoricsGraphValuesNs4) (h_step_hyp_17296 : IsSubmoduleCoeffAbsExistsPred) (h_step_hyp_16858 : IsPrimeCoeffSumExistsPred)
    (h_step_hyp_27196 : IsNormExistsPred78) (h_step_hyp_55598 : ZetaLSeriesNs34) (h_step_hyp_21138 : CombinatoricsGraphNs78)
    (h_step_hyp_38564 : IsAbelianHeightsEqPred704) (h_step_hyp_56968 : IsAbelianHeightsEqPred614) (h_sum_hyp_356 : AbelianHeightsLoopNs2) (h_step_hyp_29370 : IsPrimeCardZmodLePred2)
    (h_step_hyp_28130 : IsMatrixPrimeNormLePred) (h_step_hyp_58172 : IsPrimeNormAbsExistsPred) (h_step_hyp_42918 : CombinatoricsGraphNs414)
    (h_step_hyp_15340 : IsAbelianHeightsEqPred276) (h_eq_hyp_5746 : IsAbelianHeightsEqPred420) (h_step_hyp_21366 : IsAbelianHeightsEqPred812)
    (h_eq_hyp_5370 : AbelianHeightsNs522) (h_step_hyp_36462 : AbelianHeightsStruct120) (h_step_hyp_26900 : PrimeSpectrumPrimeStruct4) (h_step_hyp_6928 : PrimeProdZmodStruct)
    (h_step_hyp_29934 : IsSurjIffPred2) (h_step_hyp_14140 : AbelianHeightsStruct228) :
    FinrankPrimeStruct10 ∧ IsDiscrFinrankPrimeNeZeroPred2 ∧ IsDiscrFinrankPrimeNeZeroPred := by
  have h_eq_hyp_9460 := h_step_hyp_58250 h_eq_hyp_8428
  have h_eq_hyp_4276 := h_step_hyp_55598 h_step_hyp_17296 h_step_hyp_16858 hMod h_step_hyp_29934 h_step_hyp_6928
  have cardDef_78 := h_step_hyp_56968 (h_step_hyp_38564 h_step_hyp_21138) hMod h_eq_hyp_9460
  have h_eq_hyp_5778 := h_sum_hyp_356 h_step_hyp_36462 h_step_hyp_14140 h_step_hyp_6928 h_eq_hyp_4276 h_step_hyp_61222 h_step_hyp_36902 h_step_hyp_27196
  have h_eq_hyp_6460 := h_step_hyp_42918 h_step_hyp_29370 h_step_hyp_28130 h_step_hyp_58172
  have h_eq_hyp_4220 := h_step_hyp_15340 h_step_hyp_61222 h_step_hyp_36902 hMod h_eq_hyp_9460 h_step_hyp_17296 h_step_hyp_27196 h_eq_hyp_4276 cardDef_78 h_eq_hyp_5778 h_eq_hyp_6460
  have h_step_hyp_31214 := h_step_hyp_21366 h_eq_hyp_4220 (h_eq_hyp_5746 h_step_hyp_26900 h_step_hyp_6928 h_step_hyp_14140 h_eq_hyp_4276 h_step_hyp_61222 h_step_hyp_36902 h_step_hyp_27196)
  exact ⟨h_step_hyp_31214, h_eq_hyp_5370 h_step_hyp_31214⟩

end Arithmetic2.Variants.MatrixLinearNs12
