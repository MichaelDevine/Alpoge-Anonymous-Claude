import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff
import Proofs.MatrixLinear.MatrixLinearNs328TensorLiouvilleLe

namespace SmoothHypersurfaces.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_16568 : LinIndepSubmoduleMatrixStruct2 := fun _ _ _ _ x => ⟨MatrixLinearNs328.core_arithmetic_iff_lem_14 x, MatrixLinearNs328.tensor_liouville_le_lem_6 x, MatrixLinearNs328.convex_measure_mem_lem_2 x, MatrixLinearNs328.polynomial_rings_mem_lem_2 x, MatrixLinearNs328.mvpoly_poly_eq_lem_28 x, MatrixLinearNs328.matrixDef_10 x⟩

end SmoothHypersurfaces.CoreArithmeticNs3214
