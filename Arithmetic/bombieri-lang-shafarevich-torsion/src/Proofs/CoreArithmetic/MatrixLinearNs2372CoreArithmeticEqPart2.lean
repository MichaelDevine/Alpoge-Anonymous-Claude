import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs3592MatrixEq460
import Proofs.CoreArithmetic.CoreArithmeticNs3120MatrixAbsLt
import Proofs.CoreArithmetic.CoreArithmeticNs2448CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs484MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1542SubmoduleAbsEq
set_option autoImplicit false

namespace MatrixLinearNs2372

theorem core_arithmetic_eq_lem_2146 : CoreArithmeticNs1968 := by
  intro g τ₀ h
  refine ⟨fun s hs => ⟨CoreArithmeticNs3120.core_arithmetic_eq_lem_13194 h hs, CoreArithmeticNs3120.core_arithmetic_eq_zero_lem_156 h s⟩,
    fun Y hY hS => CoreArithmeticNs3120.core_arithmetic_eq_lem_25038 h hY hS, fun s hs => ⟨CoreArithmeticNs2448.core_arithmetic_eq_lem_2554 h hs,
      MatrixLinearNs484.matrix_linear_prop_lem_1254 h hs⟩, fun 𝔩 h_step_hyp_14904 => MatrixLinearNs1542.finrank_iff_lem_14 𝔩 h_step_hyp_14904 ?_⟩
  intro Y hY hS
  exact (CoreArithmeticNs3120.core_arithmetic_eq_lem_25038 h hY hS).exists

end MatrixLinearNs2372
