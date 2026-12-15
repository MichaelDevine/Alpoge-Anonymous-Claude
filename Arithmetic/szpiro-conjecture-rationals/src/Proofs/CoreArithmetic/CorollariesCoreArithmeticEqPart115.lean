module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2498
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart126
public import Proofs.AbelianHeights.CorollariesValuesAbelianHeightsValuesPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart83
public import Proofs.AbelianHeights.CorollariesAbstractAbelianHeights852Part2
public import Proofs.CoreArithmetic.CorollariesAbsLe142Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart69
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart76
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart82
public import Proofs.MatrixLinear.CorollariesMatrixLinearDvdPart5
public import Proofs.WittSubspace.CorollariesMatrixLinearEq
public import Proofs.PolynomialRings.CorollariesPolynomialRings726Part2
public import Proofs.MatrixLinear.CorollariesMvpolyPolyEqPart2
public import Proofs.MatrixLinear.CorollariesMvpolyPoly824Part2
public import Proofs.AbelianHeights.CorollariesLogNeZeroPart4
public import Proofs.CoreArithmetic.CorollariesAbsLe1400
public import Proofs.WittSubspace.CorollariesWittSubspaceNotPart3
public import Proofs.AbelianHeights.CorollariesAbsLe1550Part2
public import Proofs.AbelianHeights.CorollariesLogNeZeroPart3
public import Proofs.WittSubspace.CorollariesLogSumMemPart2
public import Proofs.WittSubspace.CorollariesPadicEq26
public import Proofs.AbelianHeights.CorollariesLogHeightLePart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart5
public import Proofs.WittSubspace.CorollariesWittSubspaceDvdPart5
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart14
public import Proofs.AbelianHeights.CorollariesAbelianHeights142Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart15
public import Proofs.AbelianHeights.CorollariesAbelianHeights318
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart28
public import Proofs.CombinatoricsGraph.CorollariesAbelianHeightsEqPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart120
public import Proofs.WittSubspace.CorollariesAbelianHeights16

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_15228 (h : IsAbsExistsPred270) : IsWittSubspaceExistsPred290 :=
  core_arithmetic_prop_lem_1540 abelian_heights_lt_lem_152 abs_lt_lem_488 core_arithmetic_dvd_lem_94
    norm_lt_lem_108 matrix_linear_eq_lem_10924 polynomial_rings_eq_lem_146
    matrix_linear_eq_lem_14098 witt_subspace_eq_lem_3424 matrix_linear_le_lem_2176
    prime_eq_lem_180 abelian_heights_eq_lem_1952 abelian_heights_eq_lem_1284
    abelian_heights_eq_lem_3076 abelian_heights_eq_lem_1978 abelian_heights_eq_lem_2932
    prime_eq_lem_84 witt_subspace_eq_lem_3384 witt_subspace_eq_lem_3002
    (core_arithmetic_prop_lem_2448 abelian_heights_lt_lem_152.1 abelian_heights_eq_lem_2392) h

theorem core_arithmetic_eq_lem_24314 (h : IsAbsExistsPred270) : IsLogAbsExistsPred :=
  log_abs_le_lem_112 (core_arithmetic_eq_lem_15228 h)

theorem core_arithmetic_eq_lem_15764 (h : IsAbsExistsPred270) : IsWittSubspaceExistsPred172 :=
  core_arithmetic_prop_lem_3158 abelian_heights_lt_lem_152 abs_lt_lem_488 core_arithmetic_dvd_lem_94
    norm_lt_lem_108 matrix_linear_eq_lem_10924 polynomial_rings_eq_lem_146
    matrix_linear_eq_lem_14098 witt_subspace_eq_lem_3424 matrix_linear_le_lem_2176
    prime_eq_lem_180 abelian_heights_eq_lem_1952 abelian_heights_eq_lem_1284
    abelian_heights_eq_lem_3076 abelian_heights_eq_lem_1978 abelian_heights_eq_lem_2932
    prime_eq_lem_84 witt_subspace_eq_lem_3384 witt_subspace_eq_lem_2026
    abelian_heights_eq_lem_628 core_arithmetic_eq_lem_6572 core_arithmetic_eq_lem_17454 h

theorem core_arithmetic_eq_lem_24294 (h : IsAbsExistsPred270) : IsCardExistsPred76 :=
  combinatorics_graph_eq_lem_5768 abs_lt_lem_488 (core_arithmetic_eq_lem_15764 h)

theorem core_arithmetic_prop_lem_554 (h : IsAbsExistsPred270) (hL : IsLogAbsExistsPred8) :
    IsFinrankCardExistsPred14 :=
  abelian_heights_eq_lem_2902 hL (core_arithmetic_eq_lem_15228 h)
    (abelian_heights_eq_lem_1284 abelian_heights_lt_lem_152.1 abs_lt_lem_488 core_arithmetic_dvd_lem_94
      norm_lt_lem_108)
    abelian_heights_lt_lem_152.2.2.1 abelian_heights_lt_lem_152.2.1 (core_arithmetic_eq_lem_24294 h)

theorem core_arithmetic_prop_lem_3644 (hM : IsAbelianHeightsNeZeroPred84) (h : IsAbsExistsPred270) :
    IsLogAbsExistsPred4 :=
  abelian_heights_eq_lem_1634 (core_arithmetic_eq_lem_15228 h)
    (log_eq_lem_136 hM bij_eq_lem_12) abelian_heights_lt_lem_152
    log_height_eq_lem_72

end Corollaries
