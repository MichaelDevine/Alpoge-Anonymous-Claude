module
public import Proofs.MvPolynomial.MvpolyMatrixComplex52

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

theorem aux_lem_3308 : auxDef_10159 := by
  intro h_step_21196 hT hC g
  obtain ⟨K, hK, h_step_21196⟩ := h_step_21196 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM aux_sym_2075 τ₁ τ₂ h₁ h₂ h_step_1732 z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := h_step_21196 M hM (dvd_trans ⟨K₂, rfl⟩ aux_sym_2075) τ₁ τ₂ h₁ h₂ h_step_1732
  have h_step_50112 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ aux_sym_2075
  obtain ⟨ε, h_step_9407, h_step_20134⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ aux_sym_2075) h_step_50112 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_step_20134 τ₁ h₁
  obtain ⟨κ, hκ, h_step_19575⟩ := h_step_1732
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', h_step_44515, aux_sym_8036⟩ := hC g M τ₁ c hM h_step_50112 h₁
    have e₁ := congrFun h_step_19575 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [matrixComplexDef_138, Pi.smul_apply, smul_eq_mul] at e₁ aux_sym_8036
    rw [h_step_9407 c c' h_step_44515]
    apply mul_right_cancel₀ aux_sym_8036
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end aux_sym_5167.aux_sym_6953
