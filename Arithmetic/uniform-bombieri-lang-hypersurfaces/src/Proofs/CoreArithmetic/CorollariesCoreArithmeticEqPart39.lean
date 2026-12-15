module

public import Proofs.CoreArithmetic.CorollariesMatrixDetPrime
public import Proofs.MatrixLinear.MatrixLinearNs458ZmodNeZero
public import Proofs.MatrixLinear.MatrixLinearNs458MatrixLinearLe

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_11260 : IsMatrixDetPrimeExistsPred6 := by
  intro p hp l combinatorics_graph_ne_zero_lem_98 A₁ A₂ hA₁ hA₂ hs₁ hs₂ τ₁ τ₂ hτ₁ hτ₂ ψ hψ h_step_hyp_58592
  exact MatrixLinearNs458.matrix_prop_of_det_lem_4 hp.out combinatorics_graph_ne_zero_lem_98 hA₁ hA₂ hs₁ hs₂ hτ₁ hτ₂ hψ h_step_hyp_58592

theorem core_arithmetic_eq_lem_14680 : IsMatrixDetPrimeEqZeroPred := by
  intro p hp l _ A hA hs τ hτ J c matrix_eq_zero_lem_168 hc h_dvd_hyp_154 a
  exact MatrixLinearNs458.matrix_linear_le_of_matrix_det_lem_24 hp.out hA hs hτ matrix_eq_zero_lem_168 hc h_dvd_hyp_154 a

end Corollaries
