module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred232

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

private lemma core_arithmetic_eq_of_matrix_lem_70 {g N M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}
    {ε : CoreArithmeticNs3768 g M → ℂ} {κ lam : ℂ} (hκ : κ ≠ 0)
    (h_mem_hyp_1784 : ∀ c c', IsMatrixLinearDvdPred2 M N c c' → ε c = ε c')
    (hnz : ∀ c, ∃ c', IsMatrixLinearDvdPred2 M N c c' ∧ matrixDef_668 M τ c' ≠ 0)
    (sumDef_264 : ∀ c, matrixDef_668 M τ' c = κ * ε c * matrixDef_668 M τ c)
    (h_step_hyp_2004 : matrixDef_668 M τ' = lam • matrixDef_668 M τ) (c : CoreArithmeticNs3768 g M) :
    ε c = lam / κ := by
  obtain ⟨c', h_step_hyp_39990, coeff_ne_zero_of_val_lem⟩ := hnz c
  have h1 := sumDef_264 c'
  rw [h_step_hyp_2004, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : lam = κ * ε c' := mul_right_cancel₀ coeff_ne_zero_of_val_lem h1
  rw [h_mem_hyp_1784 c c' h_step_hyp_39990, h2, mul_div_cancel_left₀ _ hκ]

theorem core_arithmetic_eq_lem_24514 : IsCoreArithmeticEqPred110 := by
  intro sumDef_264 hnz g N hN
  obtain ⟨K, hK, hKM⟩ := sumDef_264 g N hN
  refine ⟨K, hK, fun M hM h_step_hyp_51562 h_dvd_hyp_42 γ τ hγ hcong hτ h_step_hyp_2004 => ?_⟩
  obtain ⟨ε, -, h_mem_hyp_1784, hκ⟩ := hKM M hM h_step_hyp_51562 h_dvd_hyp_42 γ hγ hcong
  obtain ⟨lam, val_fld_4140, h_step_hyp_5972⟩ := h_step_hyp_2004
  obtain ⟨κ, h_le_hyp_5262, h_sqrt_le_hyp_18⟩ := hκ τ hτ
  have h_step_hyp_43844 : ∀ c, ε c = lam / κ := core_arithmetic_eq_of_matrix_lem_70 h_le_hyp_5262 h_mem_hyp_1784
    (fun c => hnz g N M τ c hN hM h_dvd_hyp_42 hτ) h_sqrt_le_hyp_18 h_step_hyp_5972
  refine ⟨hγ, fun σ hσ => ?_⟩
  obtain ⟨h_step_hyp_6084, h_step_hyp_15464, h_step_hyp_43594⟩ := hκ σ hσ
  refine ⟨h_step_hyp_6084 * (lam / κ), mul_ne_zero h_step_hyp_15464 (div_ne_zero val_fld_4140 h_le_hyp_5262), ?_⟩
  funext c
  rw [h_step_hyp_43594 c, h_step_hyp_43844 c, Pi.smul_apply, smul_eq_mul]

end Arithmetic2.AbelianHeights
