import Proofs.MatrixLinear.FMatrixLinearEq
import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearExistsPart2
import Proofs.PolynomialRings.KAbsEq264
import Proofs.MatrixLinear.SchemesCurvesNs650AbsEq1304
import Proofs.MatrixLinear.XAbsEq1518
import Proofs.CoreArithmetic.ArtinGaloisNs1208CoreArithmeticExists
import Proofs.CoreArithmetic.XCoreArithmeticEqPart4

set_option autoImplicit false
namespace PureShimura.PolynomialRingsNs1568.H.X
open W PureShimuraBounds PureShimuraBounds.ArtinGaloisNs2270 PureShimuraBounds.MatrixLinearNs1368
theorem core_arithmetic_exists_lem_1006 {R : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear R) (bs' : IsConvexMeasureEqPred2) (polynomial_rings_prop_lem_342 : IsMvpolyPolyValIffPred2) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (deriv_norm_integral_le_lem_2 : MvpolyPolyIdealStruct6) (derivDef_58 : PolynomialRingsStruct108) (sc : IsDiffOnDiffDetExistsPred) (IsDerivExistsPred14 : MvpolyPolyMatrixStruct36) (tb : IsMvpolyPolyTotDegExistsPred18)
    (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (sd : IsDiffOnDiffDerivNeZeroPred) {n : ℕ} (h : n ≤ R) : ∃ c ≤ A 114 R, MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsDetLogAbsExistsPred => h n) c :=
  have IsMvpolyPolyCoeffNeZeroPred := F.abs_exists_lem_330 abs_lt_lem_418 polynomial_rings_prop_lem_342 h
  IsMatrixLinearLePred (j := 2) (k := 112) (ArtinGaloisNs1208.core_arithmetic_exists_lem_876 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) IsDerivExistsPred14 (IsMatrixLinearLePred (j := 30) (k := 82) (matrix_linear_exists_of_abs_lem_12 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) polynomial_rings_prop_lem_342 derivDef_58 (IsIdealAbsExistsPred h)
    (fun e l => (CombinatoricsGraphNs1096.abs_le_lem_2194 abs_lt_lem_418 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 tb (l.trans h)).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (core_arithmetic_le_lem_5182 (by decide))), p.2⟩)
    (mvpoly_poly_le_of_submodule_lem (MatrixLinearNs1874.mvpoly_poly_abs_exists_lem_16 abs_lt_lem_418 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (j := 0) abs_lt_lem_418 (by decide)))) (mvpoly_poly_le_of_submodule_lem IsMvpolyPolyCoeffNeZeroPred) (fun e l => mvpoly_poly_le_of_submodule_lem (Y.matrix_linear_exists_lem_736 abs_lt_lem_418 tb (l.trans h)))
    (IsMatrixLinearLePred (j := 21) (k := 61) (SchemesCurvesNs650.matrix_linear_exists_lem_644 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) bs' polynomial_rings_prop_lem_342 pr deriv_norm_integral_le_lem_2 (CoreArithmeticNs1206.sum_eq_of_diff_lem polynomial_rings_prop_lem_342 pr sc) (IsIdealAbsExistsPred h)
      (fun e l => mvpoly_poly_le_of_submodule_lem (LT.A.CombinatoricsGraphNs618.matrix_linear_exists_lem_380 abs_lt_lem_418 combinatorics_graph_eq_lem_5472 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (j := 0) abs_lt_lem_418 (by norm_num)) (l.trans h))) (mvpoly_poly_le_of_submodule_lem (K.polynomial_rings_exists_lem_514 abs_lt_lem_418 bs' polynomial_rings_prop_lem_342 pr deriv_norm_integral_le_lem_2 polynomial_rings_iff_lem_290 sd h)) (mvpoly_poly_le_of_submodule_lem IsMvpolyPolyCoeffNeZeroPred)
      fun e l => IsMatrixLinearLePred (j := 60) (k := 1) (Y.matrix_linear_exists_lem_654 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (IsIdealAbsExistsPred (l.trans h)) (ArtinGaloisNs2270.ad (j := 0) abs_lt_lem_418 (l.trans h) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)))))))))
end PureShimura.PolynomialRingsNs1568.H.X
