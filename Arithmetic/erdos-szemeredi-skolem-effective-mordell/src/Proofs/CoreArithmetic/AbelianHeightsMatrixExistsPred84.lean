module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3484

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

def IsMatrixExistsPred84 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 (M * N) γ → ∃ ε : CoreArithmeticNs3768 g M → ℂ,
        (∀ c c', IsMatrixLinearDvdPred2 M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A *ᵥ z) c = h z * ε c * matrixDef_362 M τ z c

theorem core_arithmetic_prop_lem_1024 (hB : IsMatrixLtPred48)
    (hE : IsMatrixExistsPred138) (h_step_hyp_58680 : IsDiffMatrixExistsPred2) (h_step_hyp_9386 : IsContMatrixExistsPred)
    (h_step_hyp_49488 : IsDiffMatrixExistsPred16) (hInj : IsMatrixExistsPred136) (matrix_eq_zero_lem_168 : IsMatrixExistsPred90)
    (hT : IsMatrixExistsPred84) (hC : IsMatrixExistsPred202) :
    IsMatrixExistsPred150 := by
  intro g
  obtain ⟨K, hK, h_mem_hyp_1704⟩ := matrix_mem_lem_228 hB hE h_step_hyp_58680 h_step_hyp_9386 h_step_hyp_49488 hInj matrix_eq_zero_lem_168 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM log_height_le_lem_26 τ₁ τ₂ h₁ h₂ h_step_hyp_2004 z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := h_mem_hyp_1704 M hM (dvd_trans ⟨K₂, rfl⟩ log_height_le_lem_26) τ₁ τ₂ h₁ h₂ h_step_hyp_2004
  have h_ne_hyp_404 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ log_height_le_lem_26
  obtain ⟨ε, h_step_hyp_10716, h_step_hyp_22758⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ log_height_le_lem_26) h_ne_hyp_404 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_step_hyp_22758 τ₁ h₁
  obtain ⟨κ, hκ, h_step_hyp_22132⟩ := h_step_hyp_2004
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', h_step_hyp_50286, coeff_ne_zero_of_val_lem⟩ := hC g 2 M τ₁ c le_rfl hM h_ne_hyp_404 h₁
    have e₁ := congrFun h_step_hyp_22132 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [matrixDef_668, Pi.smul_apply, smul_eq_mul] at e₁ coeff_ne_zero_of_val_lem
    rw [h_step_hyp_10716 c c' h_step_hyp_50286]
    apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end Arithmetic2.AbelianHeights
