import Proofs.CoreArithmetic.ProjectiveHeightsArtinGalois40
import Proofs.CoreArithmetic.TopCoreArithmeticEqPart9

namespace Arithmetic2.ProjectiveHeights

theorem core_arithmetic_eq_lem_74 : Birational fun n => ack 9 (n + 1) := fun n => UniformPoints2.Top.core_arithmetic_iff_lem_764 n _ le_rfl

theorem core_arithmetic_eq_lem_6186 : General := (matrix_linear_prop_lem_2180 core_arithmetic_eq_lem_74).1.1

theorem mvpolyPolyDef_276 : WittSubspaceNs904 := (matrix_linear_prop_lem_2180 core_arithmetic_eq_lem_74).1.2.1

theorem core_arithmetic_eq_lem_24464 : Hyperbolic := (matrix_linear_prop_lem_2180 core_arithmetic_eq_lem_74).1.2.2.1

theorem convex_measure_prop_lem_12 : TensorLiouvilleNs8 := (matrix_linear_prop_lem_2180 core_arithmetic_eq_lem_74).1.2.2.2

end Arithmetic2.ProjectiveHeights
