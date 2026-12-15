module
public import Proofs.CoreArithmetic.UpperHalfPlaneCoreArithmetic750
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private lemma combinatorics_graph_eq_zero_lem_186 : coreArithmeticDef_1272.re = 0 := by simp [coreArithmeticDef_1272, UpperHalfPlane.re]

private lemma abs_le_lem_2304 : coreArithmeticDef_1272.im = 3 / 2 := by simp [coreArithmeticDef_1272, UpperHalfPlane.im]

private lemma matrix_det_norm_eq_lem_4 (γ : SL(2, ℤ)) :
    (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma witt_subspace_lt_lem_162 (γ : SL(2, ℤ)) : 0 < 4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2 := by
  have diff_det_eq_of_matrix_lem_6 := matrix_det_norm_eq_lem_4 γ
  by_contra h
  have hc : (γ 1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  have hd : (γ 1 1 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  rw [hc, hd] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_eq_lem_6458 (γ : SL(2, ℤ)) :
    ((γ • coreArithmeticDef_1272 : ℍ) : ℂ) =
      ((γ 0 0 : ℝ) * (3 / 2 * I) + (γ 0 1 : ℝ)) / ((γ 1 0 : ℝ) * (3 / 2 * I) + (γ 1 1 : ℝ)) := by
  rw [coe_specialLinearGroup_apply]
  simp [coreArithmeticDef_1272]

private lemma matrix_linear_eq_lem_5824 (γ : SL(2, ℤ)) :
    (γ • coreArithmeticDef_1272).re =
      (9 * (γ 0 0 : ℝ) * γ 1 0 + 4 * γ 0 1 * γ 1 1)
          / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := witt_subspace_lt_lem_162 γ
  rw [UpperHalfPlane.re, matrix_linear_eq_lem_6458, Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp
  ring

private lemma matrix_linear_eq_lem_11834 (γ : SL(2, ℤ)) :
    (γ • coreArithmeticDef_1272).im = 6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := witt_subspace_lt_lem_162 γ
  have diff_det_eq_of_matrix_lem_6 := matrix_det_norm_eq_lem_4 γ
  rw [UpperHalfPlane.im, matrix_linear_eq_lem_6458, Complex.div_im]
  simp [Complex.normSq_apply]
  field_simp
  linear_combination (6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2)) * diff_det_eq_of_matrix_lem_6

theorem matrix_linear_eq_lem_7262 (γ : SL(2, ℤ)) :
    Real.cosh (dist coreArithmeticDef_1272 (γ • coreArithmeticDef_1272)) =
      ((γ 0 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2
          + 4 * (γ 0 1 : ℝ) ^ 2 / 9 + 9 * (γ 1 0 : ℝ) ^ 2 / 4) / 2 := by
  have hN := witt_subspace_lt_lem_162 γ
  have diff_det_eq_of_matrix_lem_6 := matrix_det_norm_eq_lem_4 γ
  rw [cosh_dist', matrix_linear_eq_lem_5824, matrix_linear_eq_lem_11834, combinatorics_graph_eq_zero_lem_186, abs_le_lem_2304]
  field_simp
  linear_combination (-5184 * ((γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 + 1)) * diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_eq_lem_8208 (γ : SL(2, ℤ)) :
    72 * Real.cosh (dist coreArithmeticDef_1272 (γ • coreArithmeticDef_1272)) =
      ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) := by
  rw [matrix_linear_eq_lem_7262]
  push_cast
  ring

private lemma matrix_linear_eq_zero_lem_892 {n : ℤ} (h : n ^ 2 < 1) : n = 0 :=
  Int.abs_lt_one_iff.mp ((sq_lt_one_iff_abs_lt_one n).mp h)

private lemma matrix_linear_eq_lem_7784 (γ : SL(2, ℤ))
    (h : 36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 < 88)
        : γ = 1 ∨ γ = -1 := by
  have diff_det_eq_of_matrix_lem_6 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h' := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h'
  have hc : γ 1 0 = 0 := by
    by_contra hc
    have h1 : 1 ≤ γ 1 0 ^ 2 := by
      have := sq_pos_of_ne_zero hc
      omega
    have ha : γ 0 0 = 0 := matrix_linear_eq_zero_lem_892
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 1)])
    have hb : γ 0 1 = 0 := matrix_linear_eq_zero_lem_892
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 0)])
    rw [ha, hb] at diff_det_eq_of_matrix_lem_6
    simp at diff_det_eq_of_matrix_lem_6
  rw [hc, mul_zero, sub_zero] at diff_det_eq_of_matrix_lem_6
  have hb : γ 0 1 = 0 := by
    apply matrix_linear_eq_zero_lem_892
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' diff_det_eq_of_matrix_lem_6 with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    · rw [ha, hd, hc] at h
      nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' diff_det_eq_of_matrix_lem_6 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem matrix_linear_iff_lem_1206 (γ : SL(2, ℤ)) :
    γ • coreArithmeticDef_1272 = coreArithmeticDef_1272 ↔ γ = 1 ∨ γ = -1 := by
  constructor
  · intro h
    apply matrix_linear_eq_lem_7784
    have h_step_hyp_35342 := matrix_linear_eq_lem_8208 γ
    rw [h, dist_self, Real.cosh_zero] at h_step_hyp_35342
    have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
      rw [← h_step_hyp_35342]; norm_num
    exact_mod_cast this
  · rintro (rfl | rfl) <;> simp

private lemma exp_le_lem_16 : Real.cosh (2 / 5) < 9 / 8 := by
  calc Real.cosh (2 / 5) ≤ Real.exp ((2 / 5) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ < 1 / (1 - (2 / 5) ^ 2 / 2) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    _ < 9 / 8 := by norm_num

theorem matrix_linear_le_lem_1590 {γ : SL(2, ℤ)} (hγ : γ • coreArithmeticDef_1272 ≠ coreArithmeticDef_1272) :
    2 / 5 ≤ dist coreArithmeticDef_1272 (γ • coreArithmeticDef_1272) := by
  by_contra hlt
  push Not at hlt
  apply hγ
  rw [matrix_linear_iff_lem_1206]
  apply matrix_linear_eq_lem_7784
  have h_log_hyp_450 : Real.cosh (dist coreArithmeticDef_1272 (γ • coreArithmeticDef_1272)) < Real.cosh (2 / 5) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    exact hlt
  have h_step_hyp_35342 := matrix_linear_eq_lem_8208 γ
  have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
    rw [← h_step_hyp_35342]; linarith [exp_le_lem_16]
  exact_mod_cast this

theorem log_le_of_abs_lem_16 {γ : SL(2, ℤ)} {T : ℝ} (hT : 1 ≤ T)
    (hγ : ∀ i j, |(γ i j : ℝ)| ≤ T) :
        dist coreArithmeticDef_1272 (γ • coreArithmeticDef_1272) ≤ 2 * Real.log T + 2 := by
  have hsq : ∀ i j, (γ i j : ℝ) ^ 2 ≤ T ^ 2 := fun i j => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hγ i j) 2
  set d := dist coreArithmeticDef_1272 (γ • coreArithmeticDef_1272)
  have h_log_hyp_450 : Real.cosh d ≤ 169 * T ^ 2 / 72 := by
    rw [matrix_linear_eq_lem_7262]
    linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  have matrix_linear_eq_lem_5150 : Real.exp d ≤ 2 * Real.cosh d := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-d)]
  have he : 25 / 4 ≤ Real.exp 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  have val_fld_2864 : 0 < T := by linarith
  have hrhs : Real.exp (2 * Real.log T + 2) = T ^ 2 * Real.exp 2 := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log val_fld_2864]
    ring
  rw [← Real.exp_le_exp, hrhs]
  nlinarith [sq_nonneg T]

end UpperHalfPlane
