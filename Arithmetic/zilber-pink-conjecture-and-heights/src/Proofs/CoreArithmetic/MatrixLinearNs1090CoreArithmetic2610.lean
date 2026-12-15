import Proofs.MatrixLinear.MatrixLinearNs1090Top
import Proofs.PolynomialRings.MatrixLinearNs1090Prod104
import Proofs.CoreArithmetic.MatrixLinearNs1090MatrixDetMem
import Proofs.CoreArithmetic.MatrixLinearNs1090CoreArithmeticLt
import Proofs.PolynomialRings.PolynomialRingsNs1214NormIntegralEq
import Proofs.MatrixLinear.PolynomialRingsNs1214PolynomialRingsEq
import Proofs.MatrixLinear.PolynomialRingsNs1214PolynomialRingsNs1928

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1090

theorem core_arithmetic_prop_lem_2610 (em : ArtinGaloisStruct224) (mvpoly_poly_eq_lem_1152 : IsPrimeDvdPred16) (hu : IsSubmoduleExistsPred72) (combinatoricsGraphDef_234 : CoreArithmeticNs3962) (IsIntegralExistsPred : SurjCardStruct) (IsMvpolyPolyCoeffNeZeroPred : IsPolyLogSuppNeZeroPred) (discrDef_16 : WittSubspaceStruct140) (matrixLinearDef_666 : CoreArithmeticNs1856) (ap : CoreArithmeticNs1770) (cl : IsFinrankPrimeValExistsPred)
    (v : MatrixLinearNs44.ConvexMeasureNs1330) (mkPlacedTensor : IsMatrixLinearEqPred1402) (fn : IsZetaLseriesExistsPred2) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (ne : Nonempty WittSubspaceNs1120) (artinGaloisDef_132 : ∀ S, IsArtinGaloisEqPred1432 S) : CoreArithmeticNs3080 :=
  top em mvpoly_poly_eq_lem_1152 hu combinatoricsGraphDef_234 IsIntegralExistsPred ne fun S => have g := combinatorics_graph_eq_lem_20 v.lv mkPlacedTensor S
    ⟨g, core_arithmetic_eq_lem_60 IsMvpolyPolyCoeffNeZeroPred discrDef_16 matrixLinearDef_666 (matrix_det_mem_lem_10 v.lv fn MatrixLinearSizeNs) S g (matrix_linear_eq_lem_11710 S (core_arithmetic_lt_lem_330 ap cl S g
      (polynomial_rings_ne_zero_of_matrix_abs_lem v hk pc (MatrixLinearNs44.PolynomialRingsNs1214.norm_integral_eq_of_measurable_lem v.lv v.ho v.nu) MatrixLinearNs44.PolynomialRingsNs1214.matrix_linear_eq_lem_12430 MatrixLinearNs44.PolynomialRingsNs1214.core_arithmetic_eq_lem_7616 (artinGaloisDef_132 S))))⟩

end PureShimura.MatrixLinearNs1090
