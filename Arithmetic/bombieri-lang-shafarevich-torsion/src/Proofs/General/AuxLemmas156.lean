import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Matrix.MatrixSubmoduleLinearMapNeZero
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_10405 : aux_sym_3085.auxDef_13684 := by
  intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' h_step_43419 y' F' aux_sym_2758
  subst aux_sym_2758
  obtain ⟨Φ, hΦ⟩ := aux_sym_3085.P.MatrixSubmoduleNs10.split g g'
  obtain ⟨H₂, s⟩ := aux_sym_3085.P.MatrixSubmoduleNs10.exists_of_matrix_complex_lem_13 Φ (⟨⟨ϑ, F.aux_sym_6746, F.ne, F.val⟩⟩ : aux_sym_3085.aux_sym_10109 e' Λ u H y)
    (⟨⟨h_step_43419, F'.aux_sym_6746, F'.ne, F'.val⟩⟩ : aux_sym_3085.aux_sym_10109 e' Λ' u' H' y')
  refine ⟨_, _, H₂, aux_sym_3085.P.MatrixSubmoduleNs10.of_complex_lem_367 Φ F.base F'.base, s, fun z z' => ⟨?_, fun p => ?_⟩⟩
  · rw [aux_sym_3085.P.MatrixSubmoduleNs10.aux_iff_lem_351, hΦ]
  · rw [aux_sym_3085.P.MatrixSubmoduleNs10.iff_of_complex_lem_124, hΦ]
