module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic2044
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart4

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_1904 (hA : IsMatrixDetMemPred8) (hM : IsMatrixDetExistsPred42)
    (hD : IsMatrixDetExistsPred20) (hR : IsMatrixLinearEqPred906) (h_mem_hyp_1476 : IsMatrixLtPred38)
    (h_step_hyp_60506 : IsSubmoduleMatrixLtPred) (hN : IsMatrixExistsPred62) (hT : IsPolynomialRingsEqPred988)
    (hS : IsMatrixNormExistsPred6) (h_step_hyp_24732 : IsMatrixExistsPred162)
    (h_le_hyp_5486 : IsPolynomialRingsEqPred390) (hF : IsPolynomialRingsEqPred1692)
    (h_step_hyp_26796 : IsMatrixExpNormExistsPred6) (h_step_hyp_21432 : IsMatrixNormExistsPred4) (h_step_hyp_7114 : IsMatrixDetExistsPred46)
    (hJC : IsPolynomialRingsEqPred1320) (hJP : IsPolynomialRingsEqPred226) (h_step_hyp_56438 : IsMvpolyPolyWeightedHomogExistsPred38)
    (h_step_hyp_31896 : IsPolynomialRingsEqPred222) (hG : MvpolyPolyIdealStruct32)
    (h_step_hyp_35448 : MvpolyPolyIdealStruct138) (hH : IsMvpolyPolyAbsNeZeroPred12)
    (hL : IsMvpolyPolyDiffExistsPred) (h_ne_zero_hyp_806 : IsPolynomialRingsEqPred344) (hI : MvpolyPolyIdealStruct150)
    (h_step_hyp_13994 : IsPolynomialRingsEqPred42) : IsPolynomialRingsExistsPred222 :=
  h_step_hyp_13994 (hJP hS h_step_hyp_21432) (h_step_hyp_31896 h_step_hyp_56438)
    (core_arithmetic_prop_lem_1366 hA hM hD hR h_mem_hyp_1476 h_step_hyp_60506 hN hT hS h_step_hyp_24732 h_le_hyp_5486 hF) hS h_step_hyp_21432
    (hJC hA (core_arithmetic_prop_lem_2044 hA hM hD hR) h_step_hyp_7114 hS h_step_hyp_21432 h_step_hyp_26796) hG h_step_hyp_35448 (h_ne_zero_hyp_806 hH hL) hI

theorem core_arithmetic_prop_lem_2038 (matrix_eq_zero_lem_168 : IsPolynomialRingsExistsPred222) (hH : IsMatrixExistsPred122)
    (hC : IsPolynomialRingsEqPred68) (hO : IsPolynomialRingsEqPred510) : IsMvpolyPolyExistsPred244 :=
  hO matrix_eq_zero_lem_168 (core_arithmetic_prop_lem_3898 hH hC)

end Arithmetic2.AbelianHeights
