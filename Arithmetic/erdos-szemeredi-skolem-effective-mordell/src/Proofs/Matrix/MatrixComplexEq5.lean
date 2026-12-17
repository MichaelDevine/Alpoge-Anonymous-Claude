module
public import Proofs.Matrix.MatrixComplexDeriv15

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

private lemma eq_of_matrix_complex_lem_19 {g N M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}
    {ε : aux_sym_10374 g M → ℂ} {κ lam : ℂ} (hκ : κ ≠ 0)
    (h_step_22216 : ∀ c c', auxDef_3789 M N c c' → ε c = ε c')
    (hnz : ∀ c, ∃ c', auxDef_3789 M N c c' ∧ matrixComplexDef_138 M τ c' ≠ 0)
    (aux_sym_4336 : ∀ c, matrixComplexDef_138 M τ' c = κ * ε c * matrixComplexDef_138 M τ c)
    (h_step_1732 : matrixComplexDef_138 M τ' = lam • matrixComplexDef_138 M τ) (c : aux_sym_10374 g M) :
    ε c = lam / κ := by
  obtain ⟨c', h_step_35289, aux_sym_8036⟩ := hnz c
  have h1 := aux_sym_4336 c'
  rw [h_step_1732, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : lam = κ * ε c' := mul_right_cancel₀ aux_sym_8036 h1
  rw [h_step_22216 c c' h_step_35289, h2, mul_div_cancel_left₀ _ hκ]

theorem aux_lem_31669 : auxDef_690 := by
  intro aux_sym_4336 hnz g N hN
  obtain ⟨K, hK, hKM⟩ := aux_sym_4336 g N hN
  refine ⟨K, hK, fun M hM h_step_45660 h_step_9493 γ τ hγ hcong hτ h_step_1732 => ?_⟩
  obtain ⟨ε, -, h_step_22216, hκ⟩ := hKM M hM h_step_45660 h_step_9493 γ hγ hcong
  obtain ⟨lam, aux_sym_6910, h_step_5225⟩ := h_step_1732
  obtain ⟨κ, h_step_18868, h_step_12013⟩ := hκ τ hτ
  have h_step_38735 : ∀ c, ε c = lam / κ := eq_of_matrix_complex_lem_19 h_step_18868 h_step_22216
    (fun c => hnz g N M τ c hN hM h_step_9493 hτ) h_step_12013 h_step_5225
  refine ⟨hγ, fun σ hσ => ?_⟩
  obtain ⟨h_step_5308, h_step_13650, h_step_38499⟩ := hκ σ hσ
  refine ⟨h_step_5308 * (lam / κ), mul_ne_zero h_step_13650 (div_ne_zero aux_sym_6910 h_step_18868), ?_⟩
  funext c
  rw [h_step_38499 c, h_step_38735 c, Pi.smul_apply, smul_eq_mul]

end aux_sym_5167.aux_sym_6953
