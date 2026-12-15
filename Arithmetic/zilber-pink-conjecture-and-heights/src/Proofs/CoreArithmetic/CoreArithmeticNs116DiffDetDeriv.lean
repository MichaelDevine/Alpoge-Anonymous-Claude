import Proofs.CoreArithmetic.CoreArithmeticNs116ArithmeticAction
import Proofs.MatrixLinear.MatrixLinearNs2382MatrixLinearMvpoly
import Proofs.MatrixLinear.MatrixLinearNs1136MvpolyPolyAbs
import Proofs.MatrixLinear.MatrixLinearNs588MatrixEq2694
import Proofs.CoreArithmetic.CoreArithmeticNs2470ArtinGaloisMem
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs968MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs844Lam
import Proofs.MatrixLinear.MatrixLinearNs2894MatrixLinearLt
import Proofs.MatrixLinear.MatrixLinearNs2296Cone2
import Proofs.MatrixLinear.MatrixLinearNs1470CombinatoricsGraphNs1064
import Proofs.MatrixLinear.MatrixLinearNs2792LinearRecurrenceNat
import Proofs.MatrixLinear.UDen
import Proofs.MatrixLinear.MatrixLinearNs190MatrixLinearNe
import Proofs.MatrixLinear.MatrixLinearNs1852CoreArithmeticMem

set_option autoImplicit false
namespace MatrixLinearNs642.CoreArithmeticNs116
open CoreArithmeticNs2720

theorem diff_det_deriv_eq_lem : DiffOnDiffAnalyticStruct := MatrixLinearNs844.diff_det_deriv_eq_lem (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_14468 ⟨⟩) (core_arithmetic_eq_lem_4204 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩)
theorem matrix_linear_eq_lem_5780 : IsComplexAnalyticIffPred14 := CombinatoricsGraphNs968.matrix_linear_eq_lem_5780 diff_det_deriv_eq_lem
theorem combinatorics_graph_prop_of_finrank_mono_lem : IsPolynomialRingsEqPred982 := MatrixLinearNs2382.polynomial_rings_mem_lem_534 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_5948 ⟨⟩) (core_arithmetic_eq_lem_10630 ⟨⟩) matrix_linear_eq_lem_5780
  (MatrixLinearNs588.matrix_linear_eq_lem_7418 CoreArithmeticNs192.CoreArithmeticNs116.log_le_lem CoreArithmeticNs192.CoreArithmeticNs116.arithmeticAction matrix_linear_eq_lem_5780) CoreArithmeticNs2470.artin_galois_mem_lem_526
theorem matrix_linear_nonempty_lem_12 : IsPolynomialRingsExistsPred100 := MatrixLinearNs2894.artin_galois_iff_lem_332 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_21636 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩) (core_arithmetic_eq_lem_664 ⟨⟩)
theorem combinatorics_graph_eq_lem_462 : IsMatrixLinearExistsPred158 := MatrixLinearNs2296.combinatorics_graph_eq_lem_462 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩)

theorem core_arithmetic_eq_lem_11114 : ZilberPink :=
  MatrixLinearNs1136.mvpoly_poly_abs_eq_zero_lem_8 (core_arithmetic_eq_lem_24544 ⟨⟩) diff_det_deriv_eq_lem combinatorics_graph_prop_of_finrank_mono_lem (B.matrix_linear_eq_of_mvpoly_poly_lem (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩)) matrix_linear_nonempty_lem_12 combinatorics_graph_eq_lem_462 (MatrixLinearNs1470.matrixLinearDef_1116 matrix_linear_nonempty_lem_12 combinatorics_graph_eq_lem_462) (MatrixLinearNs2792.nu_2 (core_arithmetic_eq_lem_24544 ⟨⟩) matrix_linear_nonempty_lem_12)
    (U.matrix_linear_eq_lem_1176 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_9722 ⟨⟩) (core_arithmetic_eq_lem_20924 ⟨⟩) (core_arithmetic_eq_lem_4390 ⟨⟩) matrix_linear_nonempty_lem_12)
    (MatrixLinearNs190.core_arithmetic_eq_lem_20596 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_4294 ⟨⟩) matrix_linear_nonempty_lem_12 combinatorics_graph_eq_lem_462)
    (MatrixLinearNs1852.artin_galois_prop_lem_526 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_4294 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩) matrix_linear_nonempty_lem_12)

end MatrixLinearNs642.CoreArithmeticNs116
