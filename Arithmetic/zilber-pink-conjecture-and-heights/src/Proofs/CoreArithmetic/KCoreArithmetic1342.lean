import Proofs.MatrixLinear.KMatrixLinear28
import Proofs.ArtinGalois.KPolynomialRingsNs1422
import Proofs.ArtinGalois.KMvpolyPolyExists
import Proofs.MatrixLinear.KInjEq388
import Proofs.MatrixLinear.KMvpolyPolyExists
import Proofs.CoreArithmetic.KSchemesCurvesEqPart2
import Proofs.CoreArithmetic.MLinIndepSum

set_option autoImplicit false
namespace PureShimura.ArtinGaloisNs3102.K

theorem core_arithmetic_prop_lem_1342 (hc : Lie.IsFinrankClosedConvexExistsPred) (core_arithmetic_eq_lem_13896 : Lie.IsMatrixLinearExistsPred480) (ext : PureShimura.Top.IsSubmoduleMatrixAbsExistsPred10) (matrix_linear_mem_of_mvpoly_poly_lem_134 : Top.IsFinrankExistsPred134) (up : Top.TensorLiouvilleNs96) (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (val_exists_lem_92 : BinaryPolynomial.IsArtinGaloisExistsPred68)
    (coreArithmeticDef_1672 : MatrixLinearNs2372.CurveReduction.IsMatrixExistsPred210) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (sum_iff_lem_44 : IsMatrixLinearEqPred1402) (abs_lt_lem_418 : CoreArithmeticNs1450.IsPrimeExistsPred156) (artin_galois_lt_lem_126 : TensorLiouvilleNs180.IsLinearRecurrenceExistsPred54) (fin : TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred) (tac_step_4 : TensorLiouvilleNs180.IsAbelianHeightsLtPred4)
    (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) (ty : TensorLiouvilleNs180.IsPrimeNatDegNormExistsPred) (matrix_linear_iff_lem_120 : IsInjExistsPred20) (S : WittSubspaceNs1120) (abs_exists_lem_148 : ArtinGaloisNs1064.IsPrimeExistsPred8 S) (h : ArtinGaloisNs880.IsMvpolyPolySumEqPred2 S) : CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S :=
  ideal_exists_of_mvpoly_poly_lem_12 S (matrix_linear_eq_lem_4026 sp matrix_linear_lt_lem_352 sum_iff_lem_44 abs_lt_lem_418 (artin_galois_eq_lem_9794 hc) matrix_linear_iff_lem_120 (schemes_curves_eq_lem_1218 artin_galois_lt_lem_126 fin matrix_linear_lt_lem_352) (complex_analytic_eq_lem_2 ext sp hc core_arithmetic_eq_lem_13896 Lie.core_arithmetic_eq_lem_20314 matrix_linear_mem_of_mvpoly_poly_lem_134 up (artin_galois_eq_lem_9794 hc) matrixLinearDef_1120
    (threeSiteGhzOrWittVar val_exists_lem_92 (artin_galois_eq_lem_9794 hc) schemes_curves_eq_lem_2204) LT.M.matrix_linear_eq_lem_6136) S (core_arithmetic_eq_lem_1284 fin ty PolynomialRingsNs1422 deriv_sum_eq_zero_lem (artin_galois_eq_lem_3146 coreArithmeticDef_1672) (artin_galois_eq_lem_9794 hc) rep (convex_measure_eq_lem_138 matrix_linear_ne_zero_lem_760) IsSubmoduleIffPred (schemes_curves_eq_lem_1218 artin_galois_lt_lem_126 fin matrix_linear_lt_lem_352) S
      (core_arithmetic_eq_lem_3584 matrix_linear_lt_lem_352 artinGaloisDef_260 fin tac_step_4 PolynomialRingsNs1422 (convex_measure_eq_lem_138 matrix_linear_ne_zero_lem_760) S abs_exists_lem_148) h))

end PureShimura.ArtinGaloisNs3102.K
