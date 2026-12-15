import Proofs.LinearRecurrence.MatrixLinearNs1676ArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs2116MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearPred2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix LinearRecurrenceNs18
theorem core_arithmetic_eq_lem_4184 (IsMatrixSumEqPred2 : CoreArithmeticNs3740.MatrixLinearNs2558) : MatrixLinearNs734 := fun m => .up (.abelianHeightsDef_120 ⟨_, PureShimuraBounds.MatrixLinearNs2116.matrix_linear_le_lem_1160 m⟩ fun R b s => PureShimuraBounds.MatrixLinearNs2116.artin_galois_eq_lem_7742 m R b s)
end PureShimura.MatrixLinearNs1676
