module

public import Proofs.Matrix.MatrixDetComplex36
import Proofs.Matrix.MatrixDetComplexEq33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma of_matrix_lem_366 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs5772 4 γ) : AuxNs5772 2 γ := fun i j =>
  dvd_trans ⟨2, by norm_num⟩ (h i j)

private lemma det_eq_of_matrix_complex_lem_21 (hC : matrixDetComplexDef_54) (hV : matrixDetComplexDef_75)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (h4 : AuxNs5772 4 γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {s : ℂ}
    (hs : matrixComplexExpDef_5 γ τ s) : s ^ 2 = (matrixComplexDef_27 γ τ).det := by
  obtain ⟨c, hc⟩ := hC g γ hγ (of_matrix_lem_366 h4)
  obtain ⟨τ₀, h_step_13602, s₀, hs₀, h_step_53367⟩ := hV g γ hγ h4
  have aux_sym_6395 : (matrixComplexDef_27 γ τ₀).det ≠ 0 :=
    (aux_lem_33507 g γ hγ τ₀ h_step_13602).1.ne_zero
  have hc₀ := hc τ₀ h_step_13602 s₀ hs₀
  rw [h_step_53367] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (matrixComplexDef_27 γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right aux_sym_6395)
  rw [hc τ hτ s hs, hc1, one_mul]

theorem aux_lem_1668 : auxDef_5914 := by
  intro hC hV g γ hγ h4 τ hτ z
  obtain ⟨s, -, hs⟩ := complex_ne_zero_of_matrix_lem_7 hγ (of_matrix_lem_366 h4) hτ
  have hsq := det_eq_of_matrix_complex_lem_21 hC hV hγ h4 hτ hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixComplexDef_27 γ τ)⁻¹ᵀ) *ᵥ z
  have hθ : matrixComplexExpDef_12 (matrixComplexDef_3 γ τ) 0 0 ((matrixComplexDef_27 γ τ)⁻¹ᵀ *ᵥ z) =
      s * matrixComplexExpDef_12 τ 0 0 z * Complex.exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have aux_sym_4200 : Complex.exp (2 * Real.pi * I * q) = Complex.exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, aux_sym_4200]
  ring

end aux_sym_5167.aux_sym_6953
