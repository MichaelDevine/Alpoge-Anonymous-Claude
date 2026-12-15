import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
set_option autoImplicit false

namespace MatrixLinearNs2372

theorem core_arithmetic_eq_lem_12652 : IsMatrixLinearEqPred1440 := by
  intro h_exists_hyp_322 h_step_hyp_24732 h_step_hyp_24362 g
  obtain ⟨c, hc, matrix_linear_mem_of_ideal_lem_42⟩ := h_step_hyp_24732 g
  obtain ⟨c', η, hc', h_lt_hyp_1382, hη, h_mem_hyp_3566⟩ := h_step_hyp_24362 g c hc
  obtain ⟨M₀, h_step_hyp_8892, h_step_hyp_24042⟩ := h_exists_hyp_322 g c' hc'
  refine ⟨M₀, h_step_hyp_8892, fun M hM hdvd => ?_⟩
  obtain ⟨h4, 𝒯, hbase⟩ := h_step_hyp_24042 M hM hdvd
  exact ⟨𝒯, hM, h4, c, c', η, hc', h_lt_hyp_1382, hη, matrix_linear_mem_of_ideal_lem_42, h_mem_hyp_3566, hbase⟩

end MatrixLinearNs2372
