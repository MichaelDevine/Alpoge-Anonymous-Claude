import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearExists
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs2116MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs3740
open Matrix
section h_step_hyp_23312
variable {m : ℕ}
end h_step_hyp_23312
theorem core_arithmetic_eq_lem_16706 : MatrixLinearNs2558 := fun m => ⟨2 * m + 3, PureShimuraBounds.MatrixLinearNs2116.matrix_linear_eq_lem_11402 m⟩
end PureShimura.CoreArithmeticNs3740
