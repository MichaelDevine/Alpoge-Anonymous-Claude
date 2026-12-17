module
public import Proofs.Matrix.MatrixDetTrace26

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix

theorem det_ne_zero_of_matrix_zmod_lem_3 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (aux_sym_5952 : AuxNs6298 J) : J.det ≠ 0 ∧ J 1 0 ≠ 0 := by
  refine ⟨by simpa using aux_sym_5952.2 0, fun h0 => aux_sym_5952.2 (J 0 0) ?_⟩
  have h_step_11541 : J 1 1 = -J 0 0 := by
    have h := aux_sym_5952.1
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  rw [Matrix.det_fin_two, h0, h_step_11541]
  ring

theorem aux_lem_6779 (h : matrixDetTraceDef_6) : matrixZmodPrimeDef_5 := by
  intro p _ K _ ψ J s V Z ν c hψ hp aux_sym_5952 hs aux_sym_8036 hg hV h_step_45006 hν h_step_17130 aux_sym_5944 hc
  obtain ⟨aux_sym_6395, h_step_42554⟩ := det_ne_zero_of_matrix_zmod_lem_3 aux_sym_5952
  exact h p K ψ J s V Z ν c hψ hp aux_sym_5952.1 aux_sym_6395 h_step_42554 hs aux_sym_8036 hg hV h_step_45006 hν h_step_17130 aux_sym_5944 hc

end aux_sym_5167.AuxNs105.aux_sym_66
