module
public import Proofs.AbelianHeights.CorollariesAbelianHeights154

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma matrix_linear_eq_zero_lem_418 (U : SL(2, ℤ)) (z : ℍ) (h : U • z = z) :
    ((U.1 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 + ((U.1 1 1 - U.1 0 0 : ℤ) : ℂ) * z - ((U.1 0 1 : ℤ) : ℂ) = 0 := by
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    at h1
  have hd : ((U.1 1 0 : ℤ) : ℂ) * z + ((U.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro hd
    rw [hd, div_zero] at h1
    exact z.ne_zero h1.symm
  rw [div_eq_iff hd] at h1
  push_cast
  linear_combination -h1

private lemma matrix_linear_eq_lem_12178 (U : SL(2, ℤ)) (h_step_hyp_48100 : U.1 1 0 = 0) (matrix_linear_le_lem_662 : U.1 0 1 = 0)
    (h_step_hyp_13094 : U.1 1 1 = U.1 0 0) : U.1 = U.1 0 0 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_hyp_48100, matrix_linear_le_lem_662, h_step_hyp_13094]

theorem matrix_linear_ne_zero_lem_180 (c : ℕ) (U : SL(2, ℤ)) (hU : U • abelianHeightsDef_154 c = abelianHeightsDef_154 c)
    (hns : ∀ s : ℤ, U.1 ≠ s • 1) :
    (c = 0 → U.1.trace = 1 ∨ U.1.trace = -1) ∧ (c ≠ 0 → U.1.trace = 0) := by
  have hq := matrix_linear_eq_zero_lem_418 U _ hU
  have diff_det_eq_of_matrix_lem_6 : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have := U.2
    rwa [Matrix.det_fin_two] at this
  have mvpoly_poly_supp_mem_lem_114 := fun h_step_hyp_48100 matrix_linear_le_lem_662 h_step_hyp_13094 => hns _ (matrix_linear_eq_lem_12178 U h_step_hyp_48100 matrix_linear_le_lem_662 h_step_hyp_13094)
  rw [Matrix.trace_fin_two]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hz : ((abelianHeightsDef_154 c : ℍ) : ℂ) = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
      simp [abelianHeightsDef_154, hc]
    rw [hz] at hq
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs : √3 ≠ 0 := by positivity
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hq
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hq
    simp [pow_two] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hfe : (f : ℝ) - a = e := by
      have : ((f : ℝ) - a - e) * √3 = 0 := by linear_combination 2 * core_arithmetic_eq_of_has_deriv_lem
      have := (mul_eq_zero.mp this).resolve_right hs
      linarith
    have h_step_hyp_19682 : f - a = e := by exact_mod_cast hfe
    have complex_analytic_lt_lem_12 : √3 / 2 * (√3 / 2) = 3 / 4 := by linear_combination h3 / 4
    rw [complex_analytic_lt_lem_12] at core_arithmetic_eq_of_has_deriv_lem_2
    have hb : (b : ℝ) = -e := by linarith
    have hb' : b = -e := by exact_mod_cast hb
    subst hb'
    have hf : f = a + e := by omega
    subst hf
    have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * e)]
    have he : 3 * e ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + e)]
    have polynomial_rings_lt_lem_106 : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have he1 : -1 ≤ e ∧ e ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := polynomial_rings_lt_lem_106
    obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := he1
    interval_cases a <;> interval_cases e <;> simp_all
  · have hz : ((abelianHeightsDef_154 c : ℍ) : ℂ) = Complex.I := by
      simp [abelianHeightsDef_154, hc]
    rw [hz] at hq
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hq
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hq
    simp [pow_two] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hf : a = f := by
      have : (f : ℝ) - a = 0 := by linarith
      exact_mod_cast (sub_eq_zero.mp this).symm
    have hb : b = -e := by
      have : (b : ℝ) = -e := by linarith
      exact_mod_cast this
    subst hf hb
    by_cases he : e = 0
    · exact absurd (mvpoly_poly_supp_mem_lem_114 he (by simp [he]) rfl) id
    · have : 1 ≤ e ^ 2 := by
        rcases lt_or_gt_of_ne he with h | h <;> nlinarith
      have : a ^ 2 ≤ 0 := by nlinarith
      have : a = 0 := by nlinarith
      subst this
      simp

end Corollaries
