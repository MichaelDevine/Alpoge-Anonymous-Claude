module
public import Proofs.PolynomialRings.AbelianHeightsMatrix878

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_2044 (hA : IsMatrixDetMemPred8) (hM : IsMatrixDetExistsPred42)
    (hD : IsMatrixDetExistsPred20) (hR : IsMatrixLinearEqPred906) : IsMatrixExistsPred182 :=
  hR hA hM hD

theorem core_arithmetic_prop_lem_1634 (hA : IsMatrixDetMemPred8)
    (h_mem_hyp_1476 : IsMatrixLtPred38) (hS : IsSubmoduleMatrixLtPred) (hN : IsMatrixExistsPred62)
    (hT : IsPolynomialRingsEqPred988) : IsMatrixDetExistsPred50 :=
  hT hA h_mem_hyp_1476 hS hN

theorem core_arithmetic_prop_lem_1596 (hA : IsMatrixDetMemPred8) (hM : IsMatrixDetExistsPred42)
    (hD : IsMatrixDetExistsPred20) (hR : IsMatrixLinearEqPred906) (h₁ : IsMatrixLtPred38) (h₂ : IsSubmoduleMatrixLtPred)
    (h₃ : IsMatrixSumLtPred4) (h₄ : IsMatrixExpAbsExistsPred) (h₅ : IsMatrixLinearEqPred932)
    (hT : IsMatrixDetIffPred4) (hP : IsMatrixLinearEqPred494) : IsMatrixExistsPred124 :=
  hP hA (core_arithmetic_prop_lem_2044 hA hM hD hR) (h₅ h₁ h₂ h₃ h₄) hT

theorem core_arithmetic_prop_lem_1366 (hA : IsMatrixDetMemPred8)
    (hM : IsMatrixDetExistsPred42) (hD : IsMatrixDetExistsPred20) (hR : IsMatrixLinearEqPred906)
    (h_mem_hyp_1476 : IsMatrixLtPred38) (h_step_hyp_60506 : IsSubmoduleMatrixLtPred) (hN : IsMatrixExistsPred62) (hT : IsPolynomialRingsEqPred988)
    (hS : IsMatrixNormExistsPred6) (h_step_hyp_24732 : IsMatrixExistsPred162)
    (h_le_hyp_5486 : IsPolynomialRingsEqPred390) (hF : IsPolynomialRingsEqPred1692) :
    IsMatrixExistsPred60 :=
  hF hA (core_arithmetic_prop_lem_2044 hA hM hD hR) h_step_hyp_24732
    (h_le_hyp_5486 hA (core_arithmetic_prop_lem_1634 hA h_mem_hyp_1476 h_step_hyp_60506 hN hT) hS)

theorem core_arithmetic_prop_lem_2740 (hA : IsMatrixDetMemPred8) (hM : IsMatrixDetExistsPred42)
    (hD : IsMatrixDetExistsPred20) (hR : IsMatrixLinearEqPred906) (h_mem_hyp_1476 : IsMatrixLtPred38) (h_step_hyp_60506 : IsSubmoduleMatrixLtPred)
    (hN : IsMatrixExistsPred62) (hT : IsPolynomialRingsEqPred988)
    (hS : IsMatrixNormExistsPred6) (h_step_hyp_24732 : IsMatrixExistsPred162)
    (h_le_hyp_5486 : IsPolynomialRingsEqPred390) (hF : IsPolynomialRingsEqPred1692)
    (h_step_hyp_26796 : IsMatrixExpNormExistsPred6) (hC : IsPolynomialRingsEqPred1358) (hP : IsPolynomialRingsEqPred822)
    (h_step_hyp_26526 : IsMvpolyPolyExistsPred196) (hG : MvpolyPolyIdealStruct32) (IsConvexMeasureExistsPred82 : MvpolyPolyIdealStruct138)
    (hH : IsMvpolyPolyAbsNeZeroPred12) (hL : IsMvpolyPolyDiffExistsPred)
    (h_ne_zero_hyp_806 : IsPolynomialRingsEqPred344) (hI : MvpolyPolyIdealStruct150) (h_step_hyp_13994 : IsPolynomialRingsEqPred844) :
    IsMatrixLinearExistsPred200 :=
  h_step_hyp_13994 (hP hS) h_step_hyp_26526
    (core_arithmetic_prop_lem_1366 hA hM hD hR h_mem_hyp_1476 h_step_hyp_60506 hN hT hS h_step_hyp_24732 h_le_hyp_5486 hF) hS
    (hC hA (core_arithmetic_prop_lem_2044 hA hM hD hR)
      (core_arithmetic_prop_lem_1634 hA h_mem_hyp_1476 h_step_hyp_60506 hN hT) hS h_step_hyp_26796) hG IsConvexMeasureExistsPred82 (h_ne_zero_hyp_806 hH hL) hI

theorem core_arithmetic_prop_lem_3898 (hH : IsMatrixExistsPred122)
    (hO : IsPolynomialRingsEqPred68) : IsMatrixExistsPred114 :=
  hO hH

theorem core_arithmetic_prop_lem_1822 (hA : IsMatrixDetMemPred8) (hM : IsMatrixDetExistsPred42)
    (hD : IsMatrixDetExistsPred20) (hR : IsMatrixLinearEqPred906) (h_mem_hyp_1476 : IsMatrixLtPred38) (h_step_hyp_60506 : IsSubmoduleMatrixLtPred)
    (hN : IsMatrixExistsPred62) (hT : IsPolynomialRingsEqPred988)
    (hS : IsMatrixNormExistsPred6) (h_step_hyp_24732 : IsMatrixExistsPred162)
    (h_le_hyp_5486 : IsPolynomialRingsEqPred390) (hF : IsPolynomialRingsEqPred1692)
    (h_step_hyp_26796 : IsMatrixExpNormExistsPred6) (h_step_hyp_11352 : IsMatrixExistsPred122) (h_mem_hyp_3848 : IsMatrixNormExistsPred8)
    (h_step_hyp_27358 : IsMatrixExistsPred216) (IsConvexMeasureExistsPred82 : IsPolynomialRingsEqPred1658)
    (hBC : IsPolynomialRingsEqPred486) (h_step_hyp_40716 : IsPolynomialRingsEqPred102)
    (h_step_hyp_20534 : IsMvpolyPolyExistsPred272) (hG : MvpolyPolyIdealStruct32)
    (h_step_hyp_35448 : MvpolyPolyIdealStruct138) (hH : IsMvpolyPolyAbsNeZeroPred12)
    (hL : IsMvpolyPolyDiffExistsPred) (h_ne_zero_hyp_806 : IsPolynomialRingsEqPred344) (hI : MvpolyPolyIdealStruct150)
    (h_step_hyp_13994 : IsPolynomialRingsEqPred216) : IsPolynomialRingsExistsPred38 :=
  h_step_hyp_13994 (h_step_hyp_40716 h_mem_hyp_3848) h_step_hyp_20534
    (core_arithmetic_prop_lem_1366 hA hM hD hR h_mem_hyp_1476 h_step_hyp_60506 hN hT hS h_step_hyp_24732 h_le_hyp_5486 hF)
    (IsConvexMeasureExistsPred82 hA (core_arithmetic_prop_lem_2044 hA hM hD hR)
      (core_arithmetic_prop_lem_1634 hA h_mem_hyp_1476 h_step_hyp_60506 hN hT) h_mem_hyp_3848 h_step_hyp_27358) hS h_mem_hyp_3848
    (hBC hA (core_arithmetic_prop_lem_2044 hA hM hD hR)
      (core_arithmetic_prop_lem_1634 hA h_mem_hyp_1476 h_step_hyp_60506 hN hT) h_mem_hyp_3848 h_step_hyp_26796 h_step_hyp_11352)
    hG h_step_hyp_35448 (h_ne_zero_hyp_806 hH hL) hI

end Arithmetic2.AbelianHeights
