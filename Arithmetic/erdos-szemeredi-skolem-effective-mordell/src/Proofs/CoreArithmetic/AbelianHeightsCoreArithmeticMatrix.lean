module

public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic318
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart67

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma core_arithmetic_prop_of_matrix_lem_142 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs3394 4 γ) : CoreArithmeticNs3394 2 γ := fun i j =>
  dvd_trans ⟨2, by norm_num⟩ (h i j)

private lemma det_eq_of_matrix_lem_222 (hC : IsMatrixDetExistsPred48) (hV : IsMatrixDetExistsPred78)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (h4 : CoreArithmeticNs3394 4 γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {s : ℂ}
    (hs : IsMatrixPropPred14 γ τ s) : s ^ 2 = (matrixMatrixDef_60 γ τ).det := by
  obtain ⟨c, hc⟩ := hC g γ hγ (core_arithmetic_prop_of_matrix_lem_142 h4)
  obtain ⟨τ₀, h_step_hyp_15398, s₀, hs₀, h_step_hyp_60306⟩ := hV g γ hγ h4
  have diff_det_eq_of_matrix_lem_6 : (matrixMatrixDef_60 γ τ₀).det ≠ 0 :=
    (matrix_linear_eq_lem_14128 g γ hγ τ₀ h_step_hyp_15398).1.ne_zero
  have hc₀ := hc τ₀ h_step_hyp_15398 s₀ hs₀
  rw [h_step_hyp_60306] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (matrixMatrixDef_60 γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right diff_det_eq_of_matrix_lem_6)
  rw [hc τ hτ s hs, hc1, one_mul]

theorem core_arithmetic_eq_lem_1152 : IsCoreArithmeticEqPred1242 := by
  intro hC hV g γ hγ h4 τ hτ z
  obtain ⟨s, -, hs⟩ := core_arithmetic_ne_zero_of_matrix_lem_8 hγ (core_arithmetic_prop_of_matrix_lem_142 h4) hτ
  have hsq := det_eq_of_matrix_lem_222 hC hV hγ h4 hτ hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixMatrixDef_60 γ τ)⁻¹ᵀ) *ᵥ z
  have hθ : sumMatrixDef_6 (matrixMatrixDef_20 γ τ) 0 0 ((matrixMatrixDef_60 γ τ)⁻¹ᵀ *ᵥ z) =
      s * sumMatrixDef_6 τ 0 0 z * Complex.exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have matrix_linear_eq_lem_5150 : Complex.exp (2 * Real.pi * I * q) = Complex.exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, matrix_linear_eq_lem_5150]
  ring

end Arithmetic2.AbelianHeights
