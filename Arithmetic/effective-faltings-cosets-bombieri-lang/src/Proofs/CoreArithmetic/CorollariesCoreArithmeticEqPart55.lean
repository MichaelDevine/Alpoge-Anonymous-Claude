module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart54
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CorollariesAbsLe142
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart53
public import Proofs.MatrixLinear.CorollariesMvpolyPolyEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart49
public import Proofs.WittSubspace.CorollariesLogSumMem
public import Proofs.WittSubspace.CorollariesWittSubspaceNot
public import Proofs.AbelianHeights.CorollariesCardLePred138
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart5
public import Proofs.CoreArithmetic.CorollariesLogLe624
public import Proofs.WittSubspace.CorollariesWittSubspaceNotPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart79
public import Proofs.CombinatoricsGraph.CorollariesAbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesLogNeZero
public import Proofs.CoreArithmetic.CorollariesAbsLe694
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart13
public import Proofs.AbelianHeights.CorollariesAbsLe1550
public import Proofs.CoreArithmetic.CorollariesLinearRecurrenceEq
public import Proofs.CoreArithmetic.CorollariesAbelianHeightsLt

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_eq_lem_19038 : IsAbelianHeightsEqPred852 :=
  core_arithmetic_prop_lem_314 norm_lt_lem_118 abelian_heights_eq_lem_1220

theorem core_arithmetic_eq_lem_1932 : IsAbelianHeightsEqPred524 :=
  core_arithmetic_prop_lem_2092 norm_lt_lem_118 abelian_heights_eq_lem_1220
    matrix_linear_eq_lem_8086 abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206
    witt_subspace_eq_lem_1060 card_le_lem_986 combinatorics_graph_eq_lem_2666
    core_arithmetic_eq_lem_21374

theorem core_arithmetic_eq_lem_24204 : IsAbelianHeightsEqPred696 :=
  fun K hK ↦ log_abs_le_lem_60 _ (core_arithmetic_eq_lem_1932 K hK)

theorem core_arithmetic_eq_lem_6214 : IsAbelianHeightsEqPred510 :=
  core_arithmetic_prop_lem_1528 norm_lt_lem_118 abelian_heights_eq_lem_1220
    matrix_linear_eq_lem_8086 abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206
    card_le_lem_986 witt_subspace_le_lem_888 core_arithmetic_eq_lem_8042

theorem core_arithmetic_eq_lem_1514 : IsAbelianHeightsEqPred28 :=
  fun K hK ↦ combinatorics_graph_eq_lem_2494 _ abs_lt_lem_488 (core_arithmetic_eq_lem_6214 K hK)

theorem core_arithmetic_eq_lem_20024 : IsAbelianHeightsEqPred526 := fun K c hK hc ↦
  abelian_heights_eq_lem_1444 c (abelianHeightsDef_488 K) (abelianHeightsDef_252 K) hc (core_arithmetic_eq_lem_1932 K hK)
    core_arithmetic_eq_lem_19038 abelian_heights_lt_lem_152.2.2.1 abelian_heights_lt_lem_152.2.1
    (core_arithmetic_eq_lem_1514 K hK)

theorem core_arithmetic_eq_lem_2262 : IsAbelianHeightsEqPred1098 := fun K hK ↦
  abelian_heights_eq_lem_2156 _ (core_arithmetic_eq_lem_1932 K hK)
    (abelian_heights_eq_lem_2266 abelian_heights_eq_lem_238 bij_eq_lem_12)
    abelian_heights_lt_lem_152 log_height_eq_lem_72

theorem core_arithmetic_prop_lem_3406 (K : ℕ → ℕ) (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    IsAbelianHeightsNeZeroPred56 (coreArithmeticDef_2072 (abelianHeightsDef_698 K 1)) :=
  core_arithmetic_eq_lem_1932 _ (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK))

theorem core_arithmetic_prop_lem_2530 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    IsLogAbsNeZeroPred4 (abelianHeightsDef_46 (abelianHeightsDef_698 K 1)) :=
  core_arithmetic_eq_lem_24204 _ (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK))

theorem core_arithmetic_prop_lem_3118 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    IsAbelianHeightsNeZeroPred4 (abelianHeightsDef_462 (abelianHeightsDef_698 K 1)) :=
  core_arithmetic_eq_lem_6214 _ (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK))

theorem core_arithmetic_prop_lem_3462 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    IsCardNeZeroPred2 (abelianHeightsDef_252 (abelianHeightsDef_698 K 1)) :=
  core_arithmetic_eq_lem_1514 _ (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK))

theorem core_arithmetic_prop_lem_1106 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : IsCoreArithmeticEqPred524 c) :
    IsFinrankCardNeZeroPred (abelianHeightsDef_842 (abelianHeightsDef_698 K 1) c) :=
  core_arithmetic_eq_lem_20024 _ c (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK)) hc

theorem core_arithmetic_prop_lem_3322 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    IsLogAbsNeZeroPred (abelianHeightsDef_420 (abelianHeightsDef_698 K 1)) :=
  core_arithmetic_eq_lem_2262 _ (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK))

end Corollaries
