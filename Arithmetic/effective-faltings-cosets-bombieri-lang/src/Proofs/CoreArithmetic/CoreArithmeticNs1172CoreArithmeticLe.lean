import Proofs.CoreArithmetic.ExplicitConstantsFormIntegerConstant
import Proofs.CoreArithmetic.CorollariesAbsLe672
import Proofs.CoreArithmetic.CorollariesCoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticNs242CoreArithmetic2240
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart54
import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart5
import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart53
import Proofs.CoreArithmetic.CorollariesAbsLe142
import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart49
import Proofs.MatrixLinear.CorollariesMvpolyPolyEq
import Proofs.AbelianHeights.CorollariesLogNeZero
import Proofs.CoreArithmetic.CorollariesLinearRecurrenceEq
import Proofs.CoreArithmetic.CorollariesAbsLe694
import Proofs.WittSubspace.CorollariesWittSubspaceNot
import Proofs.AbelianHeights.CorollariesAbsLe1550
import Proofs.CoreArithmetic.CorollariesLogLe624
import Proofs.WittSubspace.CorollariesLogSumMem
import Proofs.AbelianHeights.CorollariesCardLePred138
import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart13
import Proofs.CombinatoricsGraph.CorollariesAbelianHeightsEq
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart79
import Proofs.WittSubspace.CorollariesWittSubspaceNotPart2

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1172

open AbcStatement Corollaries

theorem core_arithmetic_le_lem_1620 {K : ℕ} (hK : NaturalInequalityAt (1 / (((49 : ℕ) : ℝ) + 1)) K) : IsAbsNePred4 (1 / 50) K := by
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · have := hK 1 1 2 one_pos one_pos (by simp) rfl
      norm_num at this
    · exact_mod_cast h
  rw [show (1 : ℝ) / (((49 : ℕ) : ℝ) + 1) = 1 / 50 by norm_num] at hK
  exact core_arithmetic_ne_zero_lem_244 _ _ (by norm_num) (by norm_num) matrix_linear_le_lem_796 (core_arithmetic_lt_lem_694 _ _ hK)

theorem core_arithmetic_eq_lem_15550 : IsAbsNePred4 (1 / 50) (ExplicitConstantsForm.integerConstant 49) :=
  core_arithmetic_le_lem_1620 (ExplicitConstantsForm.core_arithmetic_eq_lem_4678 49)

theorem core_arithmetic_prop_lem_3018 :
    IsAbelianHeightsNeZeroPred74 (1 / (abelianHeightsDef_642 : ℝ)) (abelianHeightsDef_768 (ExplicitConstantsForm.integerConstant 49)) :=
  witt_subspace_eq_lem_1060 _ abelian_heights_lt_lem_152.2.1
    (core_arithmetic_prop_lem_3376 norm_lt_lem_118 matrix_linear_eq_lem_8086 abelian_heights_eq_lem_118)
    core_arithmetic_eq_lem_14280.2.1 core_arithmetic_eq_lem_14280.2.2 (witt_subspace_eq_lem_2206 _ core_arithmetic_eq_lem_15550)

theorem core_arithmetic_eq_lem_25032 : IsAbelianHeightsNeZeroPred56 (coreArithmeticDef_2072 (ExplicitConstantsForm.integerConstant 49)) :=
  core_arithmetic_prop_lem_2092 norm_lt_lem_118 abelian_heights_eq_lem_1220 matrix_linear_eq_lem_8086
    abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206 witt_subspace_eq_lem_1060 card_le_lem_986
    combinatorics_graph_eq_lem_2666 core_arithmetic_eq_lem_21374 _ core_arithmetic_eq_lem_15550

theorem core_arithmetic_eq_lem_754 : IsLogAbsNeZeroPred4 (abelianHeightsDef_46 (ExplicitConstantsForm.integerConstant 49)) :=
  log_abs_le_lem_60 _ core_arithmetic_eq_lem_25032

theorem core_arithmetic_eq_lem_11488 : IsLogAbsNeZeroPred (abelianHeightsDef_420 (ExplicitConstantsForm.integerConstant 49)) :=
  abelian_heights_eq_lem_2156 _ core_arithmetic_eq_lem_25032
    (abelian_heights_eq_lem_2266 abelian_heights_eq_lem_238 bij_eq_lem_12) abelian_heights_lt_lem_152
    log_height_eq_lem_72

theorem core_arithmetic_eq_lem_22 : IsAbelianHeightsNeZeroPred4 (abelianHeightsDef_462 (ExplicitConstantsForm.integerConstant 49)) :=
  core_arithmetic_prop_lem_1528 norm_lt_lem_118 abelian_heights_eq_lem_1220 matrix_linear_eq_lem_8086
    abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206 card_le_lem_986
    witt_subspace_le_lem_888 core_arithmetic_eq_lem_8042 _ core_arithmetic_eq_lem_15550

theorem core_arithmetic_eq_lem_25466 : IsCardNeZeroPred2 (abelianHeightsDef_252 (ExplicitConstantsForm.integerConstant 49)) :=
  core_arithmetic_prop_lem_1392 norm_lt_lem_118 abelian_heights_eq_lem_1220 matrix_linear_eq_lem_8086
    abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206 card_le_lem_986
    witt_subspace_le_lem_888 core_arithmetic_eq_lem_8042 combinatorics_graph_eq_lem_2494 _ core_arithmetic_eq_lem_15550

theorem core_arithmetic_prop_lem_2874 :
    IsFinrankCardNeZeroPred (abelianHeightsDef_842 (ExplicitConstantsForm.integerConstant 49) (CoreArithmeticNs242.coreArithmeticDef_386 ExplicitConstantsForm.coreArithmeticDef_1928)) :=
  core_arithmetic_prop_lem_3076 norm_lt_lem_118 abelian_heights_eq_lem_1220 matrix_linear_eq_lem_8086
    abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206 witt_subspace_eq_lem_1060 card_le_lem_986
    combinatorics_graph_eq_lem_2666 core_arithmetic_eq_lem_21374 witt_subspace_le_lem_888
    core_arithmetic_eq_lem_8042 combinatorics_graph_eq_lem_2494 abelian_heights_eq_lem_1444 _ _ core_arithmetic_eq_lem_15550
    (CoreArithmeticNs242.core_arithmetic_eq_lem_13222 ExplicitConstantsForm.core_arithmetic_eq_lem_9692)

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1172
