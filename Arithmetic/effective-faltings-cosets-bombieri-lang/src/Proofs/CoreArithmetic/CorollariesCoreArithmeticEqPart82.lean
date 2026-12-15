module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart55
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic364
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart66
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic236
public import Proofs.LinearRecurrence.CorollariesLinearRecurrence134
public import Proofs.AbelianHeights.CorollariesLogNeZeroPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart51
public import Proofs.AbelianHeights.CorollariesLogLe234
public import Proofs.AbelianHeights.CorollariesCoprimeAbsLe
public import Proofs.AbelianHeights.CorollariesLogLt24
public import Proofs.CoreArithmetic.CorollariesComputableEq818Part2
public import Proofs.CombinatoricsGraph.CorollariesCoreArithmeticLe
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNePart4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart20
public import Proofs.CoreArithmetic.CorollariesComputableEq376
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart84
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart73
public import Proofs.WittSubspace.CorollariesNormLe184
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart57
public import Proofs.AbelianHeights.CorollariesAbelianHeights50
public import Proofs.AbelianHeights.CorollariesFinrankLt70
public import Proofs.ArtinGalois.CorollariesFinrankLe186
public import Proofs.ArtinGalois.CorollariesLogHeightFinrank
public import Proofs.CoreArithmetic.CorollariesComputableEq818
public import Proofs.CoreArithmetic.CorollariesCardLe52
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraph1228

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_eq_lem_13376 : IsAbelianHeightsEqPred384 :=
  core_arithmetic_prop_lem_364 norm_lt_lem_118 abelian_heights_eq_lem_1220
    matrix_linear_eq_lem_8086 abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206
    witt_subspace_eq_lem_1060 card_le_lem_986 combinatorics_graph_eq_lem_2666
    core_arithmetic_eq_lem_21374 abelian_heights_eq_lem_3090

theorem core_arithmetic_eq_lem_14080 : IsAbelianHeightsEqPred864 :=
  core_arithmetic_prop_lem_1296 norm_lt_lem_118 abelian_heights_eq_lem_1220
    matrix_linear_eq_lem_8086 abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206
    witt_subspace_eq_lem_1060 card_le_lem_986 combinatorics_graph_eq_lem_2666
    core_arithmetic_eq_lem_21374
    prime_spectrum_eq_lem abelian_heights_eq_lem_2322

theorem core_arithmetic_eq_lem_25216 : IsAbelianHeightsEqPred790 :=
  core_arithmetic_prop_lem_1532 norm_lt_lem_118 abelian_heights_eq_lem_1220
    matrix_linear_eq_lem_8086 abelian_heights_eq_lem_118 witt_subspace_eq_lem_2206
    witt_subspace_eq_lem_1060 card_le_lem_986 combinatorics_graph_eq_lem_2666
    core_arithmetic_eq_lem_21374
    abelian_heights_eq_lem_312 abelian_heights_eq_lem_2842

theorem core_arithmetic_prop_lem_3298 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : IsCoreArithmeticEqPred524 c) :
    IsAbelianHeightsNeZeroPred26 (abelianHeightsDef_788 (abelianHeightsDef_698 K 1) c) :=
  core_arithmetic_eq_lem_13376 _ c (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK)) hc

theorem core_arithmetic_prop_lem_1802 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : PrimeSpectrumDiscrFinrankStruct18 1 3 {2} c) :
    IsLogSumNeZeroPred2 (abelianHeightsDef_524 (abelianHeightsDef_698 K 1) c) :=
  core_arithmetic_eq_lem_14080 _ c (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK)) hc

theorem core_arithmetic_prop_lem_1086 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (E : ℕ) (hE : IsCoprimeSeparableCoeffNeZeroPred6 E) :
    IsPrimeExistsPred146 (abelianHeightsDef_630 (abelianHeightsDef_698 K 1) E) :=
  core_arithmetic_eq_lem_25216 _ E
    (core_arithmetic_eq_lem_2774 _ (core_arithmetic_eq_lem_9466 K hK)) hE

theorem core_arithmetic_eq_lem_14636 : IsLinearRecurrenceLePred16 :=
  core_arithmetic_eq_lem_18568 combinatorics_graph_eq_lem_4010

theorem core_arithmetic_eq_lem_25052 : IsLinearRecurrenceLePred22 :=
  core_arithmetic_prop_lem_2794 combinatorics_graph_eq_lem_4010 abs_ne_zero_lem_72

theorem core_arithmetic_eq_lem_9242 : IsLinearRecurrenceLePred20 :=
  core_arithmetic_prop_lem_3388 combinatorics_graph_eq_lem_4010
    core_arithmetic_eq_lem_2138

theorem core_arithmetic_eq_lem_25552 : IsCoreArithmeticEqPred38 :=
  core_arithmetic_prop_lem_1804 core_arithmetic_le_lem_1812
    core_arithmetic_eq_lem_20452

theorem core_arithmetic_eq_lem_13784 : IsArtinGaloisEqPred742 :=
  core_arithmetic_prop_lem_236 log_height_abs_le_lem_4 abelian_heights_eq_lem_3010

theorem core_arithmetic_eq_lem_10336 : IsArtinGaloisEqPred282 :=
  core_arithmetic_prop_lem_3624 log_height_abs_le_lem_4 abelian_heights_eq_lem_3010
    abelian_heights_eq_lem_1738 artin_galois_eq_lem_4090

theorem core_arithmetic_eq_lem_10972 : IsArtinGaloisEqPred48 :=
  core_arithmetic_prop_lem_1856 log_height_abs_le_lem_4 abelian_heights_eq_lem_3010
    abelian_heights_eq_lem_1738 artin_galois_eq_lem_5520

theorem core_arithmetic_eq_lem_7482 : IsLinearRecurrenceEqPred34 :=
  linear_recurrence_prop_lem_92 nat_deg_le_lem_228
    combinatorics_graph_eq_lem_5434

end Corollaries
