module
public import Proofs.Norm.ComplexNormExp3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private lemma aux_eq_zero_lem_659 : complexDef_263.re = 0 := by simp [complexDef_263, UpperHalfPlane.re]

private lemma aux_eq_lem_15534 : complexDef_263.im = 3 / 2 := by simp [complexDef_263, UpperHalfPlane.im]

private lemma aux_eq_lem_15833 (γ : SL(2, ℤ)) :
    (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

private lemma aux_sym_9465 (γ : SL(2, ℤ)) : 0 < 4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2 := by
  have aux_sym_6395 := aux_eq_lem_15833 γ
  by_contra h
  have hc : (γ 1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  have hd : (γ 1 1 : ℝ) = 0 := by nlinarith [sq_nonneg (γ 1 1 : ℝ), sq_nonneg (γ 1 0 : ℝ)]
  rw [hc, hd] at aux_sym_6395
  simp at aux_sym_6395

private lemma complex_lem_176 (γ : SL(2, ℤ)) :
    ((γ • complexDef_263 : ℍ) : ℂ) =
      ((γ 0 0 : ℝ) * (3 / 2 * I) + (γ 0 1 : ℝ)) / ((γ 1 0 : ℝ) * (3 / 2 * I) + (γ 1 1 : ℝ)) := by
  rw [coe_specialLinearGroup_apply]
  simp [complexDef_263]

private lemma aux_lem_13821 (γ : SL(2, ℤ)) :
    (γ • complexDef_263).re =
      (9 * (γ 0 0 : ℝ) * γ 1 0 + 4 * γ 0 1 * γ 1 1)
          / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := aux_sym_9465 γ
  rw [UpperHalfPlane.re, complex_lem_176, Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp
  ring

private lemma aux_eq_lem_13995 (γ : SL(2, ℤ)) :
    (γ • complexDef_263).im = 6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2) := by
  have hN := aux_sym_9465 γ
  have aux_sym_6395 := aux_eq_lem_15833 γ
  rw [UpperHalfPlane.im, complex_lem_176, Complex.div_im]
  simp [Complex.normSq_apply]
  field_simp
  linear_combination (6 / (4 * (γ 1 1 : ℝ) ^ 2 + 9 * (γ 1 0 : ℝ) ^ 2)) * aux_sym_6395

theorem dist_lem_10 (γ : SL(2, ℤ)) :
    Real.cosh (dist complexDef_263 (γ • complexDef_263)) =
      ((γ 0 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2
          + 4 * (γ 0 1 : ℝ) ^ 2 / 9 + 9 * (γ 1 0 : ℝ) ^ 2 / 4) / 2 := by
  have hN := aux_sym_9465 γ
  have aux_sym_6395 := aux_eq_lem_15833 γ
  rw [cosh_dist', aux_lem_13821, aux_eq_lem_13995, aux_eq_zero_lem_659, aux_eq_lem_15534]
  field_simp
  linear_combination (-5184 * ((γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 + 1)) * aux_sym_6395

private lemma dist_lem_11 (γ : SL(2, ℤ)) :
    72 * Real.cosh (dist complexDef_263 (γ • complexDef_263)) =
      ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) := by
  rw [dist_lem_10]
  push_cast
  ring

private lemma aux_eq_zero_lem_1172 {n : ℤ} (h : n ^ 2 < 1) : n = 0 :=
  Int.abs_lt_one_iff.mp ((sq_lt_one_iff_abs_lt_one n).mp h)

private lemma aux_eq_lem_9119 (γ : SL(2, ℤ))
    (h : 36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 < 88)
        : γ = 1 ∨ γ = -1 := by
  have aux_sym_6395 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h' := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h'
  have hc : γ 1 0 = 0 := by
    by_contra hc
    have h1 : 1 ≤ γ 1 0 ^ 2 := by
      have := sq_pos_of_ne_zero hc
      omega
    have ha : γ 0 0 = 0 := aux_eq_zero_lem_1172
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 1)])
    have hb : γ 0 1 = 0 := aux_eq_zero_lem_1172
        (by nlinarith [sq_nonneg (γ 1 1), sq_nonneg (γ 0 0)])
    rw [ha, hb] at aux_sym_6395
    simp at aux_sym_6395
  rw [hc, mul_zero, sub_zero] at aux_sym_6395
  have hb : γ 0 1 = 0 := by
    apply aux_eq_zero_lem_1172
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' aux_sym_6395 with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    · rw [ha, hd, hc] at h
      nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' aux_sym_6395 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem aux_sym_10359 (γ : SL(2, ℤ)) :
    γ • complexDef_263 = complexDef_263 ↔ γ = 1 ∨ γ = -1 := by
  constructor
  · intro h
    apply aux_eq_lem_9119
    have h_step_31156 := dist_lem_11 γ
    rw [h, dist_self, Real.cosh_zero] at h_step_31156
    have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
      rw [← h_step_31156]; norm_num
    exact_mod_cast this
  · rintro (rfl | rfl) <;> simp

private lemma aux_lt_lem_38 : Real.cosh (2 / 5) < 9 / 8 := by
  calc Real.cosh (2 / 5) ≤ Real.exp ((2 / 5) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ < 1 / (1 - (2 / 5) ^ 2 / 2) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    _ < 9 / 8 := by norm_num

theorem dist_le_lem_250 {γ : SL(2, ℤ)} (hγ : γ • complexDef_263 ≠ complexDef_263) :
    2 / 5 ≤ dist complexDef_263 (γ • complexDef_263) := by
  by_contra hlt
  push Not at hlt
  apply hγ
  rw [aux_sym_10359]
  apply aux_eq_lem_9119
  have h_step_45914 : Real.cosh (dist complexDef_263 (γ • complexDef_263)) < Real.cosh (2 / 5) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    exact hlt
  have h_step_31156 := dist_lem_11 γ
  have : ((36 * γ 0 0 ^ 2 + 36 * γ 1 1 ^ 2 + 16 * γ 0 1 ^ 2 + 81 * γ 1 0 ^ 2 : ℤ) : ℝ) < 88 := by
    rw [← h_step_31156]; linarith [aux_lt_lem_38]
  exact_mod_cast this

theorem dist_log_le_lem_30 {γ : SL(2, ℤ)} {T : ℝ} (hT : 1 ≤ T)
    (hγ : ∀ i j, |(γ i j : ℝ)| ≤ T) :
        dist complexDef_263 (γ • complexDef_263) ≤ 2 * Real.log T + 2 := by
  have hsq : ∀ i j, (γ i j : ℝ) ^ 2 ≤ T ^ 2 := fun i j => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hγ i j) 2
  set d := dist complexDef_263 (γ • complexDef_263)
  have h_step_45914 : Real.cosh d ≤ 169 * T ^ 2 / 72 := by
    rw [dist_lem_10]
    linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  have aux_sym_4200 : Real.exp d ≤ 2 * Real.cosh d := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-d)]
  have he : 25 / 4 ≤ Real.exp 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  have aux_sym_4786 : 0 < T := by linarith
  have hrhs : Real.exp (2 * Real.log T + 2) = T ^ 2 * Real.exp 2 := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log aux_sym_4786]
    ring
  rw [← Real.exp_le_exp, hrhs]
  nlinarith [sq_nonneg T]

end UpperHalfPlane
