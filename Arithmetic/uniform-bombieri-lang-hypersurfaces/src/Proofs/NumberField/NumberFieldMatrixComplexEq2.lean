module
public import Proofs.NumberField.NumberFieldMatrixZmodIff

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}

private lemma eq_of_complex_lem_218 {τ : ℍ} {a b a' b' : ℤ}
    (h : (a : ℂ) + b * τ = a' + b' * τ) : a = a' ∧ b = b' := by
  have aux_sym_6739 := congrArg Complex.im h
  have aux_sym_8919 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, coe_re, coe_im, zero_mul, add_zero, zero_add, sub_zero] at aux_sym_6739 aux_sym_8919
  have hb : (b : ℝ) = b' := mul_right_cancel₀ τ.im_pos.ne' aux_sym_6739
  have ha : (a : ℝ) = a' := by rw [hb] at aux_sym_8919; linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private lemma complex_ne_zero_lem_65 (hX : aux_sym_9908 X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h0
  obtain ⟨hd, hc⟩ := eq_of_complex_lem_218 (τ := τ₁) (a := X 1 1) (b := X 1 0) (a' := 0) (b' := 0)
    (by push_cast; linear_combination h0)
  have aux_sym_6395 := hX.1
  rw [Matrix.det_fin_two, hd, hc] at aux_sym_6395
  simp at aux_sym_6395

private lemma aux_eq_lem_775 (hX : aux_sym_9908 X τ₁ τ₂) :
    matrixDetComplexDef_48 X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [matrixDetComplexDef_48, div_eq_iff (complex_ne_zero_lem_65 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma aux_eq_lem_5005 (hX : aux_sym_9908 X τ₁ τ₂) :
    matrixDetComplexDef_48 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [matrixDetComplexDef_48, div_mul_eq_mul_div, div_eq_iff (complex_ne_zero_lem_65 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem eq_of_complex_lem_385 {τ₁ τ₂ : ℍ} {β : ℂ}
    (hβ : β ∈ aux_decl_480 (aux_sym_2315 τ₁) (aux_sym_2315 τ₂)) (h_step_45916 : β ≠ 0) :
    ∃ X, aux_sym_9908 X τ₁ τ₂ ∧ matrixDetComplexDef_48 X τ₁ = β := by
  obtain ⟨m, n, h₁⟩ := PeriodPair.mem_lattice.1 (hβ 1 (aux_sym_2315 τ₁).ω₁_mem_lattice)
  obtain ⟨m', n', h₂⟩ := PeriodPair.mem_lattice.1 (hβ _ (aux_sym_2315 τ₁).ω₂_mem_lattice)
  simp only [aux_sym_2315, mul_one] at h₁ h₂
  have aux_sym_6395 : ((n' : ℂ) - n * τ₁) * β = m * n' - m' * n := by
    linear_combination (-(n' : ℂ)) * h₁ + (n : ℂ) * h₂
  have h_step_6688 : (m : ℂ) * τ₁ - m' = ((n' : ℂ) - n * τ₁) * τ₂ := by
    linear_combination (τ₁ : ℂ) * h₁ - h₂
  have hw : (n' : ℂ) - n * τ₁ ≠ 0 := by
    intro h0
    obtain ⟨hn', hn⟩ := eq_of_complex_lem_218 (τ := τ₁) (a := n') (b := -n) (a' := 0) (b' := 0)
      (by push_cast; linear_combination h0)
    have aux_sym_1930 : n = 0 := by omega
    subst aux_sym_1930 hn'
    obtain ⟨-, hm⟩ := eq_of_complex_lem_218 (τ := τ₁) (a := m') (b := 0) (a' := 0) (b' := m)
      (by push_cast at h₁ h₂ ⊢; linear_combination h₂ - (τ₁ : ℂ) * h₁)
    subst hm
    exact h_step_45916 (by rw [← h₁]; simp)
  have hpos : 0 < ((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2 := by
    have h := Complex.normSq_pos.2 hw
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at h
    nlinarith
  have h_step_38824 : ((m : ℝ) * n' - m' * n) * τ₁.im =
      τ₂.im * (((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2) := by
    have aux_sym_6739 := congrArg Complex.im h_step_6688
    have aux_sym_8919 := congrArg Complex.re h_step_6688
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at aux_sym_6739 aux_sym_8919
    linear_combination ((n' : ℝ) - n * τ₁.re) * aux_sym_6739 + (n * τ₁.im) * aux_sym_8919
  have h_step_36473 : (0 : ℝ) < m * n' - m' * n :=
    pos_of_mul_pos_left (h_step_38824 ▸ mul_pos τ₂.im_pos hpos) τ₁.im_pos.le
  refine ⟨!![m, -m'; -n, n'], ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have : (0 : ℤ) < m * n' - m' * n := by exact_mod_cast h_step_36473
    linarith
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination h_step_6688
  · rw [matrixDetComplexDef_48, div_eq_iff, Matrix.det_fin_two_of]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination -aux_sym_6395
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      contrapose! hw
      linear_combination hw

theorem eq_of_matrix_lem_535 {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : aux_sym_9908 X τ₁ τ₂)
    (hX' : aux_sym_9908 X' τ₁ τ₂) (h : matrixDetComplexDef_48 X τ₁ = matrixDetComplexDef_48 X' τ₁) : X = X' := by
  have h₁ : (X 0 0 : ℂ) - X 1 0 * τ₂ = X' 0 0 - X' 1 0 * τ₂ := by
    rw [← aux_eq_lem_775 hX, ← aux_eq_lem_775 hX', h]
  have h₂ : (X 1 1 : ℂ) * τ₂ - X 0 1 = X' 1 1 * τ₂ - X' 0 1 := by
    rw [← aux_eq_lem_5005 hX, ← aux_eq_lem_5005 hX', h]
  obtain ⟨ha, hc⟩ := eq_of_complex_lem_218 (τ := τ₂) (a := X 0 0) (b := -X 1 0) (a' := X' 0 0)
    (b' := -X' 1 0) (by push_cast; linear_combination h₁)
  obtain ⟨hb, hd⟩ := eq_of_complex_lem_218 (τ := τ₂) (a := -X 0 1) (b := X 1 1) (a' := -X' 0 1)
    (b' := X' 1 1) (by push_cast; linear_combination h₂)
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · simpa using hb
  · simpa using hc
  · exact hd

end AuxNs3019.AuxNs273
