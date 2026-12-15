module
public import Proofs.MatrixLinear.ConvexMeasureNs62AbelianHeightsIff

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}

private lemma matrix_linear_eq_lem_2820 {τ : ℍ} {a b a' b' : ℤ}
    (h : (a : ℂ) + b * τ = a' + b' * τ) : a = a' ∧ b = b' := by
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, coe_re, coe_im, zero_mul, add_zero, zero_add, sub_zero] at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
  have hb : (b : ℝ) = b' := mul_right_cancel₀ τ.im_pos.ne' core_arithmetic_eq_of_has_deriv_lem
  have ha : (a : ℝ) = a' := by rw [hb] at core_arithmetic_eq_of_has_deriv_lem_2; linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private lemma matrix_linear_ne_zero_lem_612 (hX : CoreArithmeticNs3616 X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h0
  obtain ⟨hd, hc⟩ := matrix_linear_eq_lem_2820 (τ := τ₁) (a := X 1 1) (b := X 1 0) (a' := 0) (b' := 0)
    (by push_cast; linear_combination h0)
  have diff_det_eq_of_matrix_lem_6 := hX.1
  rw [Matrix.det_fin_two, hd, hc] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_eq_lem_610 (hX : CoreArithmeticNs3616 X τ₁ τ₂) :
    detMatrixDef_4 X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [detMatrixDef_4, div_eq_iff (matrix_linear_ne_zero_lem_612 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma matrix_linear_eq_lem_4210 (hX : CoreArithmeticNs3616 X τ₁ τ₂) :
    detMatrixDef_4 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [detMatrixDef_4, div_mul_eq_mul_div, div_eq_iff (matrix_linear_ne_zero_lem_612 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem matrix_linear_exists_lem_540 {τ₁ τ₂ : ℍ} {β : ℂ}
    (hβ : β ∈ convexMeasureDef_76 (abelianHeightsDef_192 τ₁) (abelianHeightsDef_192 τ₂)) (h_ne_zero_hyp_1696 : β ≠ 0) :
    ∃ X, CoreArithmeticNs3616 X τ₁ τ₂ ∧ detMatrixDef_4 X τ₁ = β := by
  obtain ⟨m, n, h₁⟩ := PeriodPair.mem_lattice.1 (hβ 1 (abelianHeightsDef_192 τ₁).ω₁_mem_lattice)
  obtain ⟨m', n', h₂⟩ := PeriodPair.mem_lattice.1 (hβ _ (abelianHeightsDef_192 τ₁).ω₂_mem_lattice)
  simp only [abelianHeightsDef_192, mul_one] at h₁ h₂
  have diff_det_eq_of_matrix_lem_6 : ((n' : ℂ) - n * τ₁) * β = m * n' - m' * n := by
    linear_combination (-(n' : ℂ)) * h₁ + (n : ℂ) * h₂
  have h_eq_hyp_1168 : (m : ℂ) * τ₁ - m' = ((n' : ℂ) - n * τ₁) * τ₂ := by
    linear_combination (τ₁ : ℂ) * h₁ - h₂
  have hw : (n' : ℂ) - n * τ₁ ≠ 0 := by
    intro h0
    obtain ⟨hn', hn⟩ := matrix_linear_eq_lem_2820 (τ := τ₁) (a := n') (b := -n) (a' := 0) (b' := 0)
      (by push_cast; linear_combination h0)
    have core_arithmetic_le_lem_1142 : n = 0 := by omega
    subst core_arithmetic_le_lem_1142 hn'
    obtain ⟨-, hm⟩ := matrix_linear_eq_lem_2820 (τ := τ₁) (a := m') (b := 0) (a' := 0) (b' := m)
      (by push_cast at h₁ h₂ ⊢; linear_combination h₂ - (τ₁ : ℂ) * h₁)
    subst hm
    exact h_ne_zero_hyp_1696 (by rw [← h₁]; simp)
  have hpos : 0 < ((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2 := by
    have h := Complex.normSq_pos.2 hw
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at h
    nlinarith
  have h_eq_hyp_6764 : ((m : ℝ) * n' - m' * n) * τ₁.im =
      τ₂.im * (((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2) := by
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h_eq_hyp_1168
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h_eq_hyp_1168
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
    linear_combination ((n' : ℝ) - n * τ₁.re) * core_arithmetic_eq_of_has_deriv_lem + (n * τ₁.im) * core_arithmetic_eq_of_has_deriv_lem_2
  have h_det_lt_hyp_6 : (0 : ℝ) < m * n' - m' * n :=
    pos_of_mul_pos_left (h_eq_hyp_6764 ▸ mul_pos τ₂.im_pos hpos) τ₁.im_pos.le
  refine ⟨!![m, -m'; -n, n'], ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have : (0 : ℤ) < m * n' - m' * n := by exact_mod_cast h_det_lt_hyp_6
    linarith
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination h_eq_hyp_1168
  · rw [detMatrixDef_4, div_eq_iff, Matrix.det_fin_two_of]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination -diff_det_eq_of_matrix_lem_6
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      contrapose! hw
      linear_combination hw

theorem matrix_linear_eq_of_matrix_lem_816 {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : CoreArithmeticNs3616 X τ₁ τ₂)
    (hX' : CoreArithmeticNs3616 X' τ₁ τ₂) (h : detMatrixDef_4 X τ₁ = detMatrixDef_4 X' τ₁) : X = X' := by
  have h₁ : (X 0 0 : ℂ) - X 1 0 * τ₂ = X' 0 0 - X' 1 0 * τ₂ := by
    rw [← matrix_linear_eq_lem_610 hX, ← matrix_linear_eq_lem_610 hX', h]
  have h₂ : (X 1 1 : ℂ) * τ₂ - X 0 1 = X' 1 1 * τ₂ - X' 0 1 := by
    rw [← matrix_linear_eq_lem_4210 hX, ← matrix_linear_eq_lem_4210 hX', h]
  obtain ⟨ha, hc⟩ := matrix_linear_eq_lem_2820 (τ := τ₂) (a := X 0 0) (b := -X 1 0) (a' := X' 0 0)
    (b' := -X' 1 0) (by push_cast; linear_combination h₁)
  obtain ⟨hb, hd⟩ := matrix_linear_eq_lem_2820 (τ := τ₂) (a := -X 0 1) (b := X 1 1) (a' := -X' 0 1)
    (b' := X' 1 1) (by push_cast; linear_combination h₂)
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · simpa using hb
  · simpa using hc
  · exact hd

end Corollaries.ConvexMeasureNs62
