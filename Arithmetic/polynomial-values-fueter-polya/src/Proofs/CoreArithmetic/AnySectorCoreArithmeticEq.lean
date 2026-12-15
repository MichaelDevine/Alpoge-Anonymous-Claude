import Proofs.CoreArithmetic.SectorPackingCoreArithmetic2590
import Proofs.CoreArithmetic.AnySectorCoreArithmeticEqPart2
import Proofs.PolynomialRings.AnySectorPolynomialRings846
import Proofs.PolynomialRings.AnySectorCombinatoricsGraph410

namespace Arithmetic2.Deduction.AnySector
open Arithmetic2.Deduction.BinaryValues

theorem core_arithmetic_eq_lem_8232 : DegreeTwo := by
  have n := SectorPacking.core_arithmetic_prop_lem_2590
  have h := BinaryValues.core_arithmetic_prop_lem_2590
  have c := h.coreArithmeticDef_296 matrix_linear_eq_lem_128
  have d := h.polynomial_rings_eq_lem_1728 h.polynomial_rings_eq_lem_2702
  have a := h.polynomial_rings_eq_lem_3628 h.polynomial_rings_eq_lem_2702
  have g := h.artin_galois_eq_lem_9820 c h.matrixAbsDef_16 h.combinatorics_graph_exists_lem_192 d
  have matrix_linear_le_lem_1054 := h.polynomial_rings_eq_lem_4536 c h.matrixAbsDef_16 d h.combinatorics_graph_eq_lem_576
  have polynomial_rings_eq_lem_2330 := h.polynomial_rings_eq_lem_2426 c h.matrixAbsDef_16 h.combinatorics_graph_eq_lem_576 (h.polynomial_rings_eq_lem_3186 c) h.polynomial_rings_eq_lem_3744
  have t := h.abs_eq_lem_246 h.polynomial_rings_eq_lem_7172 h.transport h.polynomial_rings_ne_zero_lem_518 h.core_arithmetic_lt_lem_488 h.abelianHeightsDef_528 g
    (h.polynomial_rings_eq_lem_4356 c h.matrixAbsDef_16 h.combinatorics_graph_exists_lem_192 d h.polynomial_rings_eq_lem_3076 h.core_arithmetic_eq_lem_21192) matrix_linear_le_lem_1054 h.artin_galois_eq_lem_9200 polynomial_rings_eq_lem_2330 h.polynomial_rings_eq_lem_4906
  have s := h.polynomial_rings_exists_lem_44 h.polynomial_rings_eq_lem_7172 h.transport (h.polynomial_rings_eq_lem_7028 h.polynomial_rings_eq_lem_2702) t
    (h.polynomial_rings_eq_lem_214 h.polynomial_rings_eq_lem_7172 h.transport h.witt_subspace_eq_lem_3216) h.polynomial_rings_ne_zero_lem_518 h.core_arithmetic_lt_lem_488 h.combinatorics_graph_eq_lem_3318
  have m := h.deg_le_lem_56 h.polynomial_rings_eq_lem_7172 a h.polynomial_rings_eq_lem_636 h.transport s
    (h.polynomial_rings_eq_lem_688 h.polynomial_rings_eq_lem_7172 (h.polynomial_rings_eq_lem_3826 a) h.polynomial_rings_eq_lem_636 h.polyDef_34 s)
  have o := (h.polynomial_rings_eq_lem_6854 h.transport).1
  exact polynomial_rings_eq_lem_6434 core_arithmetic_prop_lem_2 (polynomial_rings_eq_lem_3658 h.combinatorics_graph_eq_lem_6222 (polynomial_rings_eq_lem_3932 h.polynomial_rings_eq_lem_7172 h.transport
    (n.polynomial_rings_eq_lem_5666 h.transport m) (n.polynomial_rings_ne_zero_lem_430 (n.polynomial_rings_eq_lem_3598 h.polynomial_rings_eq_lem_2702) h.abelianHeightsDef_528 g matrix_linear_le_lem_1054 h.artin_galois_eq_lem_9200 polynomial_rings_eq_lem_2330) o
    (h.abs_eq_lem_1340 h.combinatorics_graph_exists_lem_192 h.val_lt_lem_298 (h.zeta_lseries_eq_lem h.zeta_lseries_eq_lem_24)) h.combinatorics_graph_eq_lem_1676)
    (polynomial_rings_exists_lem_378 (h.mvpoly_poly_irred_exists_lem_4 polynomialRingsDef_430 h.combinatorics_graph_exists_lem_192 h.parameter h.IsCoreArithmeticLtPred80)))

end Arithmetic2.Deduction.AnySector
