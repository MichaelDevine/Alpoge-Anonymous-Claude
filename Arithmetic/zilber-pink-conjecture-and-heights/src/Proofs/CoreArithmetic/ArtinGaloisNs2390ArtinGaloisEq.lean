import Proofs.CoreArithmetic.ArtinGaloisNs2390Sum
import Proofs.CoreArithmetic.CoreArithmeticNs3976ArtinGaloisMem
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearExists
import Proofs.PolynomialRings.PPolynomialRingsNe
import Proofs.ArtinGalois.PArtinGaloisDet
import Proofs.MatrixLinear.PCoreArithmeticExists
import Proofs.MatrixLinear.PMatrixLinearEqPart5
import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisEqPart3
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearEqPart5
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearIff
import Proofs.SchemesCurves.MatrixLinearNs2048SchemesCurvesInj
import Proofs.LinearRecurrence.MatrixLinearNs2048LinearRecurrenceIffPart2
import Proofs.CoreArithmetic.MatrixLinearNs2048CoreArithmeticEq
import Proofs.ArtinGalois.MatrixLinearNs2048PrimeStruct30
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearEqPart2
import Proofs.LinearRecurrence.MatrixLinearNs2048LinearRecurrenceIff
import Proofs.CoreArithmetic.CoreArithmeticNs1206CoreArithmeticEqPart5

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs2048.ArtinGaloisNs2390

theorem artin_galois_eq_lem_8370 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) : IsPolynomialRingsEqPred850 :=
  matrix_linear_prop_lem_328 (fun _ _ _ hm _ _ _ polynomial_rings_eq_lem_1228 => co hm polynomial_rings_eq_lem_1228 core_arithmetic_eq_lem_16654 wz) fun _ _ _ hm => CoreArithmeticNs3976.sum_iff_lem a2 abs_subset_lem matrix_linear_eq_lem_12148 three_pos dvd_rfl hm
theorem tor : IsFinrankNcardAbsLePred8 := matrix_linear_eq_lem_3772 P.core_arithmetic_eq_lem_3378 schemes_curves_eq_lem_2516
theorem primeDef_2 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (matrix_linear_eq_lem_6526 : MatrixLinearNs806.IsFinrankExistsPred98) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (c2 : MatrixLinearNs826.IsPolynomialRingsEqPred1016)
    (el : MatrixLinearNs826.IsAbsExistsPred82) (matrixLinearDef_900 : MatrixLinearNs1452.IsIdealIffPred6) (r1 : MatrixLinearNs1452.MvpolyPolyStruct108) (r2 : MatrixLinearNs1452.IsFinrankExistsPred134) (matrix_linear_le_lem_238 : MatrixLinearNs1452.IsCardExistsPred128) (matrix_linear_le_lem_1950 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (val_fld_864 : MatrixLinearNs1452.IsMatrixLinearExistsPred482) (polynomial_rings_mem_lem_312 : CoreArithmeticNs830) : convexMeasureDef_164 :=
  have idealSubmoduleDef := P.mvpoly_poly_ideal_eq_zero_lem_10 ch artinGaloisDef_260 P.artin_galois_le_of_submodule_sum_lem
  have fr := P.matrix_linear_prop_lem_1014 ch artinGaloisDef_260 idealSubmoduleDef
  P.polynomial_rings_eq_lem_1046 c2 matrix_linear_eq_lem_6526 P.int P.finrank_exists_of_card_abs_lem (artin_galois_eq_lem_8918 matrixLinearDef_900 tor artin_galois_eq_lem_5162) core_arithmetic_eq_lem_16654 linear_recurrence_eq_lem_30 matrix_linear_eq_lem_7528 polynomial_rings_mem_lem_312 (artin_galois_eq_lem_8370 a2 abs_subset_lem matrix_linear_eq_lem_12148 wz)
    (P.gen ch artinGaloisDef_260 core_arithmetic_eq_lem_16654 idealSubmoduleDef (P.linear_recurrence_le_lem core_arithmetic_eq_lem_16654 idealSubmoduleDef (P.matrix_linear_eq_lem_2322 P.mvpoly_poly_deriv_eq_lem_24 idealSubmoduleDef el) (P.core_arithmetic_eventually_lem_14 ch artinGaloisDef_260 abs_subset_lem P.matrix_linear_eq_of_mvpoly_poly_lem_274)))
    (matrix_linear_exists_lem_1506 core_arithmetic_eq_lem_13184 (CoreArithmeticNs1734.CoreArithmeticNs1206.combinatorics_graph_eq_zero_of_sum_lem_20 r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864)) fr (P.tau_2 a2 abs_subset_lem core_arithmetic_eq_lem_16654 P.finrank_exists_of_card_abs_lem idealSubmoduleDef matrix_linear_eq_lem_6156 fr) (P.artin_galois_eq_lem_8704 artinGaloisDef_260 core_arithmetic_eq_lem_16654 idealSubmoduleDef)

end PureShimura.MatrixLinearNs2048.ArtinGaloisNs2390
