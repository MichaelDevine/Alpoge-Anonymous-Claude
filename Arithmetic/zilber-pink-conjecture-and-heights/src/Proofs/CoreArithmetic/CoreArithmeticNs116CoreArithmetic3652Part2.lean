import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2726Iff160
import Proofs.ConvexMeasure.XSumZmodLe
import Proofs.MatrixLinear.AMatrixZmodMem
import Proofs.MatrixLinear.MatrixLinearNs2726CardLe1116
import Proofs.CoreArithmetic.MatrixLinearNs2726CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs2726MatrixLinear1996
import Proofs.MatrixLinear.MatrixLinearNs2726MvpolyPolyDeriv
import Proofs.MatrixLinear.HMatrixLinearEq
import Proofs.PolynomialRings.HBox
import Proofs.CoreArithmetic.LSmall
import Proofs.MatrixLinear.LAbsEq292
import Proofs.MatrixLinear.BArtinGaloisLe
import Proofs.MatrixLinear.BDetCardLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2726.CoreArithmeticNs116

theorem core_arithmetic_prop_lem_3652 : MatrixLinearNs2726.MatrixLinearNs2264 :=
  { alg := MatrixLinearNs2726.A.matrix_linear_eq_lem_5176
    exit := MatrixLinearNs2726.X.cont_eq_lem_220
    ncard_eq_lem_16 := MatrixLinearNs2726.B.matrix_linear_eq_lem_10506
    coreArithmeticDef_256 := MatrixLinearNs2726.abs_eq_lem_62
    val_fld_1420 := MatrixLinearNs2726.core_arithmetic_le_lem_642
    lan := MatrixLinearNs2726.L.abs_le_lem_146
    step := MatrixLinearNs2726.MatrixLinearNs164
    artin_galois_exists_lem_670 := MatrixLinearNs2726.L.abs_eq_lem_292
    det := MatrixLinearNs2726.B.submodule_eq_lem_258
    reg := MatrixLinearNs2726.H.matrix_linear_eq_lem_4466
    hyp := MatrixLinearNs2726.H.det_eq_lem_124
    val_fld_3478 := MatrixLinearNs2726.matrix_linear_eq_lem_13500
    card_le_of_mvpoly_poly_lem_20 := MatrixLinearNs2726.core_arithmetic_eq_lem_5578 }

theorem core_arithmetic_eq_lem_2052 : MatrixLinearNs2726.IsFinrankLePred52 ∧ MatrixLinearNs2726.TensorLiouvilleNs22 ∧ MatrixLinearNs2726.IsCardAbsExistsPred12 := MatrixLinearNs2726.matrix_linear_prop_lem_2180 core_arithmetic_prop_lem_3652

end MatrixLinearNs2726.CoreArithmeticNs116
