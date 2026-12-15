module
public import Proofs.ConvexMeasure.AbelianHeightsMatrix904

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

private lemma core_arithmetic_eq_zero_of_matrix_norm_lem {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M} {ε : CoreArithmeticNs3768 g M → ℂ}
    (hε : ∀ c, ‖ε c‖ = 1) (h : ∀ c, ε c * matrixDef_668 M τ (σ c) = 0) (c : CoreArithmeticNs3768 g M) :
    matrixDef_668 M τ c = 0 := by
  have coeff_ne_zero_of_val_lem : ε (σ.symm c) ≠ 0 := by
    intro h0
    have := hε (σ.symm c)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have := h (σ.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact (mul_eq_zero.mp this).resolve_left coeff_ne_zero_of_val_lem

theorem core_arithmetic_eq_zero_lem_1058 : IsMatrixDetNormNeZeroPred := by
  intro g M τ σ ε v κ b₀ hb₀ hε hb core_arithmetic_eq_lem_15176 hκ
  subst hκ
  have h : ∀ c, ε c * matrixDef_668 M τ (σ c) = 0 := fun c => by
    simpa using congrFun core_arithmetic_eq_lem_15176 c
  have hsup : (⨆ c, ‖matrixDef_668 M τ c‖) = 0 := by
    simp only [core_arithmetic_eq_zero_of_matrix_norm_lem hε h, norm_zero, Real.iSup_const_zero]
  rw [hsup] at hb
  norm_num at hb
  linarith

end Arithmetic2.AbelianHeights
