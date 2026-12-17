module
public import Proofs.Measure.MeasurableMeasureIntegral17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

private lemma eq_zero_of_matrix_complex_lem_4 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M} {ε : aux_sym_10374 g M → ℂ}
    (hε : ∀ c, ‖ε c‖ = 1) (h : ∀ c, ε c * matrixComplexDef_138 M τ (σ c) = 0) (c : aux_sym_10374 g M) :
    matrixComplexDef_138 M τ c = 0 := by
  have aux_sym_8036 : ε (σ.symm c) ≠ 0 := by
    intro h0
    have := hε (σ.symm c)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have := h (σ.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact (mul_eq_zero.mp this).resolve_left aux_sym_8036

theorem aux_lem_32979 : matrixDetComplexDef_5 := by
  intro g M τ σ ε v κ b₀ hb₀ hε hb aux_sym_6589 hκ
  subst hκ
  have h : ∀ c, ε c * matrixComplexDef_138 M τ (σ c) = 0 := fun c => by
    simpa using congrFun aux_sym_6589 c
  have hsup : (⨆ c, ‖matrixComplexDef_138 M τ c‖) = 0 := by
    simp only [eq_zero_of_matrix_complex_lem_4 hε h, norm_zero, Real.iSup_const_zero]
  rw [hsup] at hb
  norm_num at hb
  linarith

end aux_sym_5167.aux_sym_6953
