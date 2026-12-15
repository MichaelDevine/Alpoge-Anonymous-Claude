import Proofs.CoreArithmetic.JCoreArithmeticEqPart8
import Proofs.PolynomialRings.BMono
import Proofs.MatrixLinear.BCoreArithmetic1216
import Proofs.CombinatoricsGraph.TCardEq402
import Proofs.MatrixLinear.RDetNormExists
import Proofs.CoreArithmetic.UAbsSumLe
import Proofs.CombinatoricsGraph.ArtinGaloisNs1354LogHeightEq
import Proofs.MatrixLinear.MatrixLinearNs1834MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs434PolyIdealPrime
import Proofs.PolynomialRings.BCoreArithmeticLe
import Proofs.CoreArithmetic.BConvexMeasureEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs490MatrixIffSubmodule
import Proofs.CoreArithmetic.MatrixLinearNs2644DerivNormIntegral
import Proofs.PolynomialRings.PolynomialRingsNs632PolynomialRingsLe
import Proofs.CombinatoricsGraph.MatrixLinearNs1568MatrixEq2602
import Proofs.MatrixLinear.CoreArithmeticNs3740NormEqZero
import Proofs.CoreArithmetic.CoreArithmeticNs116DiffDetDeriv
import Proofs.CoreArithmetic.CoreArithmeticNs3310CoreArithmeticEqPart6

set_option autoImplicit false
namespace PureShimuraBounds.B
open CoreArithmeticNs1418 CoreArithmeticNs1418.CoreArithmeticNs3310 CoreArithmeticNs2720 MatrixLinearNs642.CoreArithmeticNs116

theorem abs_sum_le_of_matrix_det_lem : IsFinrankNcardAbsLePred :=
  have b := U.MatrixLinearNs1632.core_arithmetic_eq_lem_17920 (core_arithmetic_eq_lem_3062 ⟨⟩)
  have g := U.PolynomialRingsNs1888.sum_prod_eq_lem_152 abs_exists_lem b
  have l := U.CoreArithmeticNs2850.convexMeasureDef_16 abs_exists_lem (core_arithmetic_eq_lem_13628 ⟨⟩) (core_arithmetic_eq_lem_22460 ⟨⟩) (core_arithmetic_eq_lem_1044 ⟨⟩) (core_arithmetic_eq_lem_24868 ⟨⟩) U.CoreArithmeticNs1416.conjecture_proved_entry
  have c := U.PolynomialRingsNs1500.polynomial_rings_eq_lem_3250 (core_arithmetic_eq_lem_18268 ⟨⟩) (core_arithmetic_eq_lem_23308 ⟨⟩) (core_arithmetic_eq_lem_23154 ⟨⟩) (core_arithmetic_eq_lem_16588 ⟨⟩)
  U.abs_sum_le_of_matrix_det_lem (U.PolynomialRingsNs954.polynomial_rings_exists_lem_382 abs_exists_lem (core_arithmetic_eq_lem_3366 ⟨⟩) b (U.TensorLiouvilleNs96.witt_subspace_prop_lem_944 (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_24438 ⟨⟩) (core_arithmetic_eq_lem_21636 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩) b)
      (U.MatrixLinearNs1902.matrix_linear_eq_lem_5254 abs_exists_lem (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_3366 ⟨⟩) b) g c) l (U.MatrixLinearNs1244.matrix_linear_prop_lem_1048 abs_exists_lem b g U.MatrixLinearNs1452.matrixLinearDef_1292 U.CoreArithmeticNs1416.conjecture_proved_entry)
    (U.MatrixLinearNs2428.convexMeasureDef_16 abs_exists_lem (core_arithmetic_eq_lem_13628 ⟨⟩) (core_arithmetic_eq_lem_22460 ⟨⟩) (core_arithmetic_eq_lem_1044 ⟨⟩) (core_arithmetic_eq_lem_24868 ⟨⟩) U.MatrixLinearNs1452.matrixLinearDef_1292 U.CoreArithmeticNs1416.conjecture_proved_entry l) (U.ArtinGaloisNs3128.artin_galois_eq_lem_7748 CoreArithmeticNs1418.J.core_arithmetic_iff_lem_596 abs_exists_lem)
    (U.artin_galois_prop_lem_3008 abs_exists_lem CoreArithmeticNs1418.J.core_arithmetic_iff_lem_596 core_arithmetic_eq_lem_2178 MatrixLinearNs2372.core_arithmetic_eq_lem_24072 core_arithmetic_eq_lem_1910 core_arithmetic_eq_lem_6310 IsCombinatoricsGraphLtPred14.card_le_of_mvpoly_poly_lem_20 (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_eq_lem_9222 CoreArithmeticNs1418.J.core_arithmetic_eq_lem_22106 card_eq_lem_134)
      (IsCombinatoricsGraphLtPred14.eqn (core_arithmetic_eq_lem_21038 ⟨⟩) IsCombinatoricsGraphLtPred14.cut) CoreArithmeticNs1418.J.core_arithmetic_eq_lem_4152 (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_eq_lem_12960 CoreArithmeticNs1418.J.core_arithmetic_eq_lem_22106)) c core_arithmetic_eq_lem_2178 core_arithmetic_eq_lem_1910 core_arithmetic_eq_lem_6310
theorem core_arithmetic_eq_lem_20368 (combinatorics_graph_eq_lem_5646 : IsMatrixLinearLePred98) : IsMatrixLinearLtPred70 := matrix_linear_eq_lem_660 J.core_arithmetic_eq_lem_19040 J.core_arithmetic_eq_lem_18500 (MatrixLinearNs2644.deriv_norm_integral_le_lem (core_arithmetic_eq_lem_14176 ⟨⟩) (core_arithmetic_eq_lem_5948 ⟨⟩) (core_arithmetic_eq_lem_10630 ⟨⟩) (core_arithmetic_eq_lem_23154 ⟨⟩)
  (core_arithmetic_eq_lem_22122 ⟨⟩) J.core_arithmetic_eq_lem_19040 J.core_arithmetic_eq_lem_4008 J.core_arithmetic_eq_lem_23114 J.core_arithmetic_eq_lem_19596 J.core_arithmetic_eq_lem_19462 J.core_arithmetic_eq_lem_11280 J.core_arithmetic_eq_lem_12524 J.core_arithmetic_eq_lem_16022 J.core_arithmetic_eq_lem_18500
  J.core_arithmetic_eq_lem_16114 J.core_arithmetic_eq_lem_21466) combinatorics_graph_eq_lem_5646

theorem core_arithmetic_eq_lem_25824 (alg : matrix_linear_eq_lem_1086) (h_step_hyp_40054 : IsMatrixLinearEqPred1884) (combinatorics_graph_eq_lem_5646 : IsMatrixLinearLePred98) : IsAbsExistsPred178 :=
  have s := ArtinGaloisNs1354.artin_galois_eq_lem_5126 ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16
  have d := MatrixLinearNs1834.den (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩) (MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_exists_lem_66 (core_arithmetic_eq_lem_22260 ⟨⟩) MatrixLinearNs2372.core_arithmetic_eq_lem_24072)
  have i := convex_measure_eq_lem_2560 J.core_arithmetic_eq_lem_19040 J.core_arithmetic_eq_lem_22304 J.core_arithmetic_eq_lem_12524
  PureShimuraBounds.B.top matrix_linear_nonempty_lem_12 combinatorics_graph_eq_lem_462 s (core_arithmetic_eq_lem_42 combinatorics_graph_eq_lem_462 ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16 s) (convex_eq_lem_2 ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16) d (MatrixLinearNs1834.sum_exists_lem_6 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_4294 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_22260 ⟨⟩)
      (core_arithmetic_eq_lem_7694 ⟨⟩) (core_arithmetic_eq_lem_9818 ⟨⟩) matrix_linear_nonempty_lem_12 combinatorics_graph_eq_lem_462 ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16 d MatrixLinearNs2372.core_arithmetic_eq_lem_24072) (MatrixLinearNs434.polyIdealPrimeDef MatrixLinearNs2372.combinatorics_graph_eq_lem_3918 MatrixLinearNs2372.matrix_linear_eq_lem_5724)
    (PureShimura.CoreArithmeticNs3740.R.matrix_linear_eq_lem_9676 J.core_arithmetic_eq_lem_21578 PureShimura.CoreArithmeticNs3740.matrix_linear_eq_lem_3198) PureShimura.CoreArithmeticNs3740.T.card_eq_lem_402 (artin_galois_prop_lem_2776 J.core_arithmetic_eq_lem_19040 i)
    (polynomial_rings_eq_lem_2430 J.core_arithmetic_eq_lem_19040 J.core_arithmetic_eq_lem_22304 matrix_linear_nonempty_lem_12 (MatrixLinearNs642.MatrixLinearNs1470.matrixLinearDef_1116 matrix_linear_nonempty_lem_12 combinatorics_graph_eq_lem_462) i)
    (CombinatoricsGraphNs490.complex_analytic_eq_lem_152 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_4294 ⟨⟩) (core_arithmetic_eq_lem_22260 ⟨⟩) (core_arithmetic_eq_lem_9818 ⟨⟩) ConvexMeasureNs2090.matrix_linear_eq_lem_9220 C.core_arithmetic_eq_lem_8550)
    (h_step_hyp_40054 (alg J.core_arithmetic_eq_lem_13120)) abs_sum_le_of_matrix_det_lem (PolynomialRingsNs632.artin_galois_eq_lem_7748 abs_exists_lem (core_arithmetic_eq_lem_3366 ⟨⟩)) (PolynomialRingsNs632.artin_galois_eq_lem_6736 abs_exists_lem (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_6940 ⟨⟩) J.core_arithmetic_eq_lem_19040 matrix_linear_nonempty_lem_12
      (MatrixLinearNs642.MatrixLinearNs1852.artin_galois_prop_lem_526 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_4294 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩) matrix_linear_nonempty_lem_12)) (core_arithmetic_eq_lem_20368 combinatorics_graph_eq_lem_5646) core_arithmetic_eq_lem_2178 MatrixLinearNs2372.core_arithmetic_eq_lem_24072

end PureShimuraBounds.B
