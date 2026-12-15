module
public import Proofs.MatrixLinear.MatrixLinearNs12DetNeZero
public import Proofs.CoreArithmetic.MatrixLinearNs12AbelianHeightsExists
public import Proofs.CombinatoricsGraph.MatrixLinearNs12CardEqZero
public import Proofs.CoreArithmetic.MatrixLinearNs12ZmodZmod102
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticEqPart11
public import Proofs.MatrixLinear.MatrixLinearNs12LinIndepZmod
public import Proofs.CoreArithmetic.MatrixLinearNs12AbelianHeightsMem
public import Proofs.CombinatoricsGraph.MatrixLinearNs12CombinatoricsGraphNe
public import Proofs.CombinatoricsGraph.MatrixLinearNs12AbelianHeightsLe

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries

theorem core_arithmetic_eq_lem_13108 (h : CombinatoricsGraphNs78) : IsMatrixDetPrimeNeZeroPred6 :=
  combinatorics_graph_eq_lem_500 zmod_ne_zero_lem_72
    (matrix_linear_ne_lem_74 core_arithmetic_eq_lem_10646 core_arithmetic_ne_zero_lem_312)
    (abs_eq_lem_1552 core_arithmetic_eq_lem_2316) (combinatorics_graph_eq_lem_2854 h)

theorem core_arithmetic_eq_lem_7290 : IsAbelianHeightsEqPred704 :=
  fun h => matrix_linear_eq_lem_2828 (core_arithmetic_eq_lem_13108 h)

end Arithmetic2.Variants.MatrixLinearNs12
