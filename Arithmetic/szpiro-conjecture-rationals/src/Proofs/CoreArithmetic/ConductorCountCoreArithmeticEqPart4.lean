module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticEq
public import Proofs.CoreArithmetic.ConductorCountCoreArithmetic2246
public import Proofs.CoreArithmetic.ConductorCountSumMemCoprime
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticEqPart2
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsEqPart3
public import Proofs.CombinatoricsGraph.ConductorCountAbsLt352
public import Proofs.CoreArithmetic.ConductorCountSumLe1364
public import Proofs.CoreArithmetic.ConductorCountDisjointSuppCoprime
public import Proofs.CoreArithmetic.ConductorCountSumMem328
public import Proofs.AbelianHeights.ConductorCountDivisibilityAbelianHeightsDvd
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticEqPart5
public import Proofs.CoreArithmetic.ConductorCountPrimeProd
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsIff
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticEqPart6
public import Proofs.AbelianHeights.ConductorCountZmodIff
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsDvdPart4
public import Proofs.AbelianHeights.ConductorCountTranslateAbelianHeightsEq
public import Proofs.AbelianHeights.ConductorCountIdealZmodIff
public import Proofs.CoreArithmetic.ConductorCountCoreArithmetic1728
public import Proofs.CoreArithmetic.ConductorCountLinearRecurrenceEq
public import Proofs.CombinatoricsGraph.ConductorCountCombinatoricsGraphAbs
public import Proofs.WittSubspace.ConductorCountWittSubspaceEqPart2
public import Proofs.CombinatoricsGraph.ConductorCountCombinatoricsGraphLe
public import Proofs.WittSubspace.ConductorCountWittSubspaceIff
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticLePart3
public import Proofs.WittSubspace.ConductorCountWittSubspaceEq
public import Proofs.CombinatoricsGraph.ConductorCountCombinatoricsGraphLePart2
public import Proofs.CombinatoricsGraph.ConductorCountCardEqZero
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsNe
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticEq
public import Proofs.CombinatoricsGraph.ConductorCountCombinatoricsGraphLt
public import Proofs.CoreArithmetic.ConductorCountZmodIffPrime
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticExists
public import Proofs.AbelianHeights.ConductorCountPrimeIff14
public import Proofs.ConvexMeasure.ConductorCountNcardAbsLePart2
public import Proofs.ConvexMeasure.ConductorCountConvexMeasure564
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsEq
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsCoprime
public import Proofs.CoreArithmetic.ConductorCountAbsLe1274
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticDvdPart3
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticDvd
public import Proofs.WittSubspace.ConductorCountWittSubspaceEqPart4
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticIff
public import Proofs.ConvexMeasure.ConductorCountAbsIff28
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsDvdPart2
public import Proofs.CoreArithmetic.ConductorCountSumMem1610
public import Proofs.AbelianHeights.ConductorCountDivisibilityAbelianHeightsLe
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsDvd
public import Proofs.CoreArithmetic.ConductorCountCombinatoricsGraphLt
public import Proofs.CombinatoricsGraph.ConductorCountCoreArithmeticEq
public import Proofs.WittSubspace.ConductorCountCoreArithmeticEq
public import Proofs.CoreArithmetic.ConductorCountCombinatoricsGraphLtPart2
public import Proofs.AbelianHeights.ConductorCountDiscriminantIff300
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsEqPart2
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticEqPart3
public import Proofs.CoreArithmetic.ConductorCountIff300
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticLe
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticEqPart7
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsLe
public import Proofs.AbelianHeights.ConductorCountAbelianHeights400
public import Proofs.AbelianHeights.ConductorCountAbelianHeights736
public import Proofs.WittSubspace.ConductorCountWittSubspace804
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsIffPart2
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsEqPart4
public import Proofs.AbelianHeights.ConductorCountSymm
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsDvdPart3
public import Proofs.CoreArithmetic.ConductorCountSumLe1360
public import Proofs.WittSubspace.ConductorCountNormDvdPrime
public import Proofs.CoreArithmetic.ConductorCountAbsSumLe
public import Proofs.WittSubspace.ConductorCountWittSubspaceEqPart3
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticDvdPart2
public import Proofs.CoreArithmetic.ConductorCountCoreArithmeticLePart2

@[expose] public section

namespace Corollaries.ConductorCount

open AbcStatement Corollaries.ConvexMeasureNs782

theorem core_arithmetic_eq_lem_21134 : IsPrimeExistsPred168 :=
  abelian_heights_exists_lem_70 abelian_heights_eq_lem_2498 abelian_heights_exists_lem_80
    (abelian_heights_dvd_lem_196 core_arithmetic_eq_lem_6368 zmod_iff_lem_28)
    (abs_eq_lem_1318 core_arithmetic_eq_lem_6368) abs_le_lem_920

theorem core_arithmetic_eq_lem_21516 : IsPrimeExistsPred14 := abelian_heights_eq_lem_1710 core_arithmetic_eq_lem_21134

theorem core_arithmetic_eq_lem_10040 : IsPrimeEqPred36 :=
  abelian_heights_eq_lem_2308 abelian_heights_eq_lem_840 abelian_heights_eq_lem_2004 prime_eq_lem_24
    abelian_heights_eq_lem_1490

theorem core_arithmetic_eq_lem_15368 : IsPrimeValNeZeroPred10 := abelian_heights_eq_lem_3046 core_arithmetic_eq_lem_10040

theorem core_arithmetic_eq_lem_14360 : IsPrimeValNeZeroPred8 :=
  abelian_heights_eq_lem_1130 core_arithmetic_eq_lem_15368 (val_le_lem_16 abs_le_lem_920)

theorem core_arithmetic_eq_lem_3208 : IsWittSubspaceNeZeroPred30 primeDef_272 :=
  prime_eq_lem_192 witt_subspace_lt_lem_44 abelian_heights_eq_lem_2706
    abs_le_lem_920

theorem core_arithmetic_eq_lem_13748 : IsPrimeNeZeroPred36 :=
  prime_eq_lem_222 core_arithmetic_eq_lem_21516
    (core_arithmetic_eq_lem_19896 abs_eq_lem_1410 prime_eq_lem_184 abs_le_lem_920)

theorem core_arithmetic_eq_lem_19152 : IsAbelianHeightsNeZeroPred44 :=
  prime_le_lem_100 core_arithmetic_eq_lem_13748

theorem core_arithmetic_eq_lem_12966 : IsWittSubspaceEqPred1170 :=
  abelian_heights_eq_lem_1394 abelian_heights_eq_lem_460 abelian_heights_eq_lem_1112
    prime_eq_lem_282 core_arithmetic_eq_lem_19152

theorem core_arithmetic_eq_lem_25242 : IsCoreArithmeticNeZeroPred4 := supp_ne_zero_lem_10 witt_subspace_eq_lem_796

theorem core_arithmetic_eq_lem_7410 : IsCoprimeEqZeroPred :=
  abs_eq_lem_932 core_arithmetic_ne_zero_lem_438 core_arithmetic_eq_lem_25242 supp_prod_mem_lem_4

theorem core_arithmetic_eq_lem_13880 : IsHasSumPrimeAbsLePred :=
  coeff_eq_lem_956
    (core_arithmetic_ne_zero_lem_196 witt_subspace_eq_lem_516 (combinatorics_graph_eq_lem_4694 sum_mem_lem_2064)
      core_arithmetic_ne_zero_lem_676
      (core_arithmetic_exists_lem_788 sum_mem_lem_2064 (combinatorics_graph_eq_lem_4694 sum_mem_lem_2064)))
    core_arithmetic_le_lem_3736

theorem core_arithmetic_eq_lem_24434 : IsCoreArithmeticLePred504 := prime_eq_lem_286 core_arithmetic_lt_lem_186

theorem core_arithmetic_eq_lem_1632 : IsHasSumAbsSumLePred := core_arithmetic_eq_lem_23092 core_arithmetic_eq_lem_24434

theorem core_arithmetic_eq_lem_18818 : IsPrimeAbsSumLePred :=
  core_arithmetic_eq_lem_9270 core_arithmetic_eq_lem_7410
    (core_arithmetic_ne_zero_lem_156 core_arithmetic_eq_lem_7410 core_arithmetic_eq_lem_6134 core_arithmetic_eq_lem_13880
      core_arithmetic_eq_lem_1632)
    core_arithmetic_eq_lem_13880 core_arithmetic_eq_lem_1632

theorem core_arithmetic_eq_lem_11052 : IsPrimeLtPred8 :=
  core_arithmetic_eq_lem_6380 core_arithmetic_eq_lem_18818 core_arithmetic_le_lem_3736 core_arithmetic_eq_lem_1632
    convex_measure_eq_lem_5140

theorem convex_measure_eq_lem_1456 : NcardAbsStruct2 :=
  combinatorics_graph_eq_lem_3648
    (convex_measure_le_lem_3316 abs_le_lem_568 convex_measure_eq_lem_4622 sum_mem_lem_1748
      convex_measure_eq_lem_5992 convex_measure_eq_lem_5140 convex_measure_lt_lem_6 core_arithmetic_eq_lem_5272)
    convex_measure_eq_lem_5140

theorem core_arithmetic_prop_lem_2854 (C₁ C₂ : ℕ → ℕ) (h₁ : IsCardLePred90 C₁)
    (h₂ : IsCardNeZeroPred18 C₂) : IsCardAbsSumIffPred C₁ C₂ :=
  core_arithmetic_prop_lem_2246 h₁ h₂ (combinatorics_graph_eq_lem_4114 card_prod_mem_lem_60) card_prod_mem_lem_60
    core_arithmetic_eq_lem_5272 witt_subspace_eq_lem_1724
    (combinatorics_graph_eq_lem_5288
      (core_arithmetic_ne_zero_lem_272 witt_subspace_eq_lem_1724 core_arithmetic_eq_lem_6134)
      (witt_subspace_eq_lem_368 witt_subspace_eq_lem_1724 core_arithmetic_eq_lem_6134)
      supp_prod_mem_lem_4)
    (core_arithmetic_lt_lem_680 convex_measure_eq_lem_1456 core_arithmetic_eq_lem_25242 supp_prod_mem_lem_4)
    (combinatorics_graph_eq_lem_4828 core_arithmetic_eq_lem_11028
      (witt_subspace_eq_lem_212 witt_subspace_eq_lem_1724) witt_subspace_eq_lem_1724)
    combinatorics_graph_lt_lem_556 core_arithmetic_le_lem_3402 core_arithmetic_eq_lem_22842 core_arithmetic_le_lem_1904

theorem core_arithmetic_eq_lem_15538 : IsAbelianHeightsEqPred64 :=
  core_arithmetic_prop_lem_3672 core_arithmetic_eq_lem_408 core_arithmetic_eq_lem_23696
    core_arithmetic_prop_lem_2854 (combinatorics_graph_eq_lem_4114 card_prod_mem_lem_60) convex_measure_eq_lem_5140
    core_arithmetic_eq_lem_18818 combinatorics_graph_lt_lem_336 combinatorics_graph_lt_lem_584

theorem core_arithmetic_eq_lem_2448 : IsAbelianHeightsEqPred372 :=
  core_arithmetic_prop_lem_3584 core_arithmetic_eq_lem_15538
    core_arithmetic_eq_lem_3208 core_arithmetic_eq_lem_12966

theorem core_arithmetic_eq_lem_25604 : IsAbelianHeightsEqPred564 :=
  core_arithmetic_eq_lem_2320 core_arithmetic_eq_lem_2448

theorem core_arithmetic_eq_lem_22196 : IsAbelianHeightsEqPred304 :=
  core_arithmetic_prop_lem_150 core_arithmetic_eq_lem_25604 core_arithmetic_eq_lem_11052
    core_arithmetic_eq_lem_3208 core_arithmetic_eq_lem_8252

theorem computable_exists_lem_4 : IsComputableEqPred150 :=
  core_arithmetic_eq_lem_25234 computable_exists_lem_10

theorem computable_prop_lem_120 (hA : IsComputableExistsPred136)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ IsCoprimeCardLePred C) :
    ∃ D : ℕ → ℕ, Computable D ∧ IsNcardAbsLePred12 D := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  exact ⟨_, computable_exists_lem_4 K C hK hC, core_arithmetic_eq_lem_2448 K C hK' hC'⟩

end Corollaries.ConductorCount
