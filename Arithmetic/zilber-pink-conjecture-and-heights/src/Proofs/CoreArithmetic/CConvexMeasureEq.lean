import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530
import Proofs.MatrixLinear.CombinatoricsGraphNs948MatrixLinearEqPart4
import Proofs.MatrixLinear.AMatrixLinearEqPart7
import Proofs.CoreArithmetic.QCoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.QCombinatoricsGraph234
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticEqPart4

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs78.C
open PureShimura ArtinGaloisNs2270 CombinatoricsGraphNs948
theorem convex_measure_eq_lem_30 (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (tensorKronecker : CoreArithmeticNs3740.ArtinGaloisStruct496) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (card_norm_prod_iff_lem : AbelianHeightsNs16.IsDiffOnDiffDerivExistsPred4) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (S : WittSubspaceNs1120) : PolynomialRingsNs78.IsMvpolyPolyLogHeightExistsPred6 S :=
    fun n R abs_lt_lem_418 hn ⟨_, a₀, nu⟩ ⟨_, a₁, ch⟩ ⟨_, a₂, ta⟩ => by
  have r := matrix_linear_eq_lem_5174 core_arithmetic_le_lem_6338
  have b : IsCardEqPred4 S := matrix_linear_eq_lem_9822 S core_arithmetic_le_lem_6338 matrix_linear_eq_lem_10838
  obtain ⟨_, p, core_arithmetic_ne_zero_lem_632⟩ := MatrixLinearNs1772.Q.core_arithmetic_exists_lem_1050 abs_lt_lem_418 cn tensorKronecker matrix_linear_le_lem_368 a₀ a₁ a₂ nu ch ta
  obtain ⟨_, q, cl⟩ := CombinatoricsGraphNs948.A.matrix_linear_exists_lem_576 abs_lt_lem_418 cn matrix_linear_le_lem_368 r b hn
  have t : 2 * n ≤ A 1 R := core_arithmetic_le_lem_90 abs_lt_lem_418 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) hn
  exact IsMatrixLinearLePred (CombinatoricsGraphNs948.A.matrix_linear_exists_lem_964 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 12) abs_lt_lem_418) CombinatoricsGraphNs948.A.bij_eq_lem_46 (matrix_linear_eq_lem_13150 E.WittSubspaceNs112.matrix_linear_eq_lem_7418 CombinatoricsGraphNs948.A.matrix_linear_eq_lem_7804) combinatorics_graph_eq_lem_4772 (matrix_linear_eq_lem_13748 CombinatoricsGraphNs948.A.matrix_linear_eq_lem_7804 matrix_linear_eq_lem_2012) r b
    polynomial_rings_eq_lem_3716 (polynomial_rings_eq_lem_6526 S) (CombinatoricsGraphNs948.A.submodule_abs_le_of_matrix_lem aut cn matrix_linear_le_lem_368 r b) (C₂ := 2 * n + 8) (IsIdealAbsExistsPred hn) (up (ad abs_lt_lem_418 t (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)))) (up q) (up t) p
    (fun e => CombinatoricsGraphNs948.A.matrix_linear_eq_lem_980 CombinatoricsGraphNs948.A.fin (CombinatoricsGraphNs948.A.polynomial_rings_eq_lem_7418 CombinatoricsGraphNs948.A.matrix_linear_eq_lem_7804 CombinatoricsGraphNs948.A.fin (G.core_arithmetic_eq_lem_15124 H.artin_galois_eq_lem_4258)) (matrix_linear_eq_lem_6852 e)) (fun _ _ => by omega) cl
    (CombinatoricsGraphNs948.A.matrix_linear_eq_lem_8838 matrix_linear_eq_lem_9276 r b polynomial_rings_eq_lem_3716 (polynomial_rings_eq_lem_6526 S) (CombinatoricsGraphNs948.A.deriv_sum_eq_zero_lem card_norm_prod_iff_lem matrix_linear_le_lem_368 core_arithmetic_le_lem_6338 val_fld_3436 r) n) core_arithmetic_ne_zero_lem_632)
theorem matrix_linear_eq_zero_lem_392 (pf : MatrixLinearNs1772.MatrixLinearNs1980) (core_arithmetic_prop_lem_698 : MatrixLinearNs1772.submoduleDef_258) (det_eq_of_cont_lem : MatrixLinearNs1772.IsCoreArithmeticExistsPred452) (det_exists_lem_50 : MatrixLinearNs1772.IsMvpolyPolyExistsPred230) (polynomial_rings_eq_lem_5700 : MatrixLinearNs1772.IsArtinGaloisExistsPred218) (pl : MatrixLinearNs1772.IsMatrixLePred6) (S : WittSubspaceNs1120) : PolynomialRingsNs78.IsCoprimeAbsExistsPred6 S :=
    fun D n R cr abs_lt_lem_418 hn ⟨_, a₁, core_arithmetic_eq_lem_15206⟩ ⟨_, a₂, matrixDef_332⟩ ⟨_, a₃, hk⟩ =>
  have t : ∀ {j}, 2 ≤ A j R := IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
  IsMatrixLinearLePred (MatrixLinearNs1772.Q.combinatorics_graph_exists_lem_124 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 4) abs_lt_lem_418) S X.linear_recurrence_eq_lem_990 polynomial_rings_eq_lem_3716 pl MatrixLinearNs1772.Q.IsSubmoduleIffPred W.LinearRecurrenceNs124.exp_norm_le_lem_38 cr (IsIdealAbsExistsPred hn) (IsIdealAbsExistsPred a₁) (IsIdealAbsExistsPred a₂)
    (ad abs_lt_lem_418 (ad abs_lt_lem_418 (core_arithmetic_le_lem_90 abs_lt_lem_418 t (tensorPower abs_lt_lem_418 (IsIdealAbsExistsPred hn) t)) (core_arithmetic_le_lem_90 abs_lt_lem_418 t (IsIdealAbsExistsPred a₃))) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) core_arithmetic_eq_lem_15206 matrixDef_332
    (MatrixLinearNs1772.Q.combinatorics_graph_prop_lem_234 S pf core_arithmetic_prop_lem_698 det_eq_of_cont_lem det_exists_lem_50 MatrixLinearNs1772.Q.IsSubmoduleIffPred polynomial_rings_eq_lem_5700 hk))
end PureShimuraBounds.PolynomialRingsNs78.C
