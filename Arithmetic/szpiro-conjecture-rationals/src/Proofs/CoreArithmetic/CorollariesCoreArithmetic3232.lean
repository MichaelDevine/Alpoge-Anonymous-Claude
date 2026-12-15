module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2582
public import Proofs.MatrixLinear.CorollariesMatrixZmodIff
public import Proofs.CoreArithmetic.CorollariesSum10
public import Proofs.MatrixLinear.CorollariesSum2
public import Proofs.MatrixLinear.CorollariesMatrixLinear610
public import Proofs.MatrixLinear.CorollariesMatrixLinear282
public import Proofs.MatrixLinear.CorollariesMatrixEq1698
public import Proofs.MatrixLinear.CorollariesMatrixLinearExistsPart4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticDvdPart6
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart11
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs250
public import Proofs.MatrixLinear.CorollariesMatrixLinear1444
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart124
public import Proofs.WittSubspace.CorollariesIdeal
public import Proofs.AbelianHeights.CorollariesCoeffNorm
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart8
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart23

@[expose] public section

namespace Corollaries

theorem core_arithmetic_prop_lem_3232 (h_step_hyp_25126 : IsPrimeLePred22) (h_step_hyp_50896 : IsMatrixPrimeExistsPred14)
    (h_step_hyp_23672 : IsPrimeNeZeroPred34) (h_step_hyp_9994 : MatrixLinearNs1166) : IsWittSubspaceNeZeroPred36 :=
  have h_step_hyp_55074 := core_arithmetic_eq_lem_25380 core_arithmetic_eq_lem_19434 matrix_linear_eq_lem_946 h_step_hyp_50896
  have h_eq_hyp_2986 := matrix_linear_eq_lem_13010 core_arithmetic_eq_lem_19434 matrix_linear_eq_lem_946
  have hType := matrix_linear_eq_lem_13056 matrix_linear_ne_zero_lem_172
  have h_eq_hyp_7428 := matrix_linear_eq_lem_2258 matrix_linear_eq_lem_11122 matrix_linear_eq_lem_4326
    core_arithmetic_eq_lem_9816 hType
  abelian_heights_dvd_lem_6 h_step_hyp_25126 h_step_hyp_55074 h_eq_hyp_2986 matrix_linear_ne_zero_lem_172
    (abelian_heights_dvd_lem_74 hType h_eq_hyp_7428 h_step_hyp_55074 h_eq_hyp_2986 h_step_hyp_23672 core_arithmetic_eq_lem_19434
      matrix_linear_eq_lem_946)
    (abs_eq_lem_1344 (matrix_linear_eq_lem_3530 h_step_hyp_9994) core_arithmetic_eq_lem_9934)

theorem core_arithmetic_prop_lem_234 (h_step_hyp_25126 : IsPrimeLePred22) (h_step_hyp_50896 : IsMatrixPrimeExistsPred14)
    (h_step_hyp_23672 : IsPrimeNeZeroPred34) (h_step_hyp_9994 : MatrixLinearNs1166) (h_step_hyp_20638 : IsAbelianHeightsExistsPred252)
    (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_6154 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_5076 : IsAbsNeZeroPred42)
    (h_step_hyp_37654 : IsAbelianHeightsEqPred742) (h_step_hyp_54644 : IsMatrixLinearEqPred1540) : IsWittSubspaceEqPred1526 := fun h_eq_hyp_5358 hMod =>
  abelian_heights_eq_lem_3150 h_step_hyp_20638 h_mem_hyp_4378 core_arithmetic_eq_lem_5334 h_step_hyp_6154
    (core_arithmetic_prop_lem_3232 h_step_hyp_25126 h_step_hyp_50896 h_step_hyp_23672 h_step_hyp_9994) h_step_hyp_5076 (h_step_hyp_54644 h_eq_hyp_5358).2.2.2
    (h_step_hyp_37654 h_eq_hyp_5358) (h_step_hyp_54644 h_eq_hyp_5358).1 hMod

end Corollaries
