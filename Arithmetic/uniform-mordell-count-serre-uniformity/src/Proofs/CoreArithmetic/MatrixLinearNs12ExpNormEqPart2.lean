module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixPrimePred4
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.Discriminant

namespace Arithmetic2.Variants.MatrixLinearNs12

open Complex ModularForm
open UpperHalfPlane hiding I

private lemma exp_norm_eq_lem_22 (τ : ℍ) :
    ‖cexp (2 * Real.pi * I * τ)‖ = Real.exp (-2 * Real.pi * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma exp_le_lem_22 : (100 : ℝ) ≤ Real.exp 5 := by
  have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc (100 : ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5

private lemma exp_le_lem_596 : (300 : ℝ) ≤ Real.exp 6 ∧ Real.exp 6 ≤ 404 := by
  have h : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  constructor
  · calc (300 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
  · calc Real.exp 1 ^ 6 ≤ 2.7182818286 ^ 6 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 6
      _ ≤ 404 := by norm_num

private lemma norm_prop_of_prod_lem {q : ℂ} (hq : ‖q‖ ≤ 1 / 100) :
    97 / 98 ≤ ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ := by
  have polynomial_rings_eq_lem_774 : ‖q‖ < 1 := by linarith
  have hP := (multipliable_one_sub_pow polynomial_rings_eq_lem_774).hasProd
  have hS : HasSum (fun n : ℕ => ‖q‖ * ‖q‖ ^ n) (‖q‖ * (1 - ‖q‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg q) polynomial_rings_eq_lem_774).mul_left ‖q‖
  have h_le_hyp_13786 : ‖q‖ * (1 - ‖q‖)⁻¹ ≤ 1 / 99 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    linarith
  have matrix_linear_eq_lem_5150 : Real.exp (1 / 99) ≤ 99 / 98 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 99) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  refine ge_of_tendsto' ((continuous_norm.tendsto _).comp hP) fun s => ?_
  have h1 := s.norm_prod_one_add_sub_one_le (fun n : ℕ => -q ^ (n + 1))
  have h2 : ∑ i ∈ s, ‖-q ^ (i + 1)‖ ≤ ‖q‖ * (1 - ‖q‖)⁻¹ := by
    refine le_trans (le_of_eq ?_) (sum_le_hasSum s (fun _ _ => by positivity) hS)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_neg, norm_pow, pow_succ']
  have h3 : Real.exp (∑ i ∈ s, ‖-q ^ (i + 1)‖) ≤ 99 / 98 :=
    (Real.exp_le_exp.2 (h2.trans h_le_hyp_13786)).trans matrix_linear_eq_lem_5150
  have h4 := norm_sub_norm_le (1 : ℂ) (∏ i ∈ s, (1 + -q ^ (i + 1)))
  simp only [Function.comp_apply, ← sub_eq_add_neg] at h1 h4 ⊢
  rw [norm_sub_rev, norm_one] at h4
  linarith

private lemma discr_exp_norm_le_lem_12 (τ : ℍ) (h5 : 5 ≤ 2 * Real.pi * τ.im)
    (core_arithmetic_eq_lem_23628 : 2 * Real.pi * τ.im ≤ 6) : 1 / 1000 ≤ ‖ModularForm.discriminant τ‖ := by
  set q : ℂ := Function.Periodic.qParam 1 τ with h_step_hyp_4582
  have h_step_hyp_14030 : q = cexp (2 * Real.pi * I * τ) := by simp [h_step_hyp_4582, Function.Periodic.qParam]
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by rw [h_step_hyp_14030, exp_norm_eq_lem_22]
  have h_norm_le_hyp_42 : ‖q‖ ≤ 1 / 100 := by
    rw [hq]
    calc Real.exp (-2 * Real.pi * τ.im) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) exp_le_lem_22
  have h_norm_le_hyp_68 : 1 / 404 ≤ ‖q‖ := by
    rw [hq]
    calc (1 : ℝ) / 404 ≤ (Real.exp 6)⁻¹ := by rw [one_div]; exact inv_anti₀ (Real.exp_pos 6) exp_le_lem_596.2
      _ = Real.exp (-6) := (Real.exp_neg 6).symm
      _ ≤ Real.exp (-2 * Real.pi * τ.im) := Real.exp_le_exp.2 (by linarith)
  have polynomial_rings_eq_lem_774 : ‖q‖ < 1 := by linarith
  have hP := norm_prop_of_prod_lem h_norm_le_hyp_42
  rw [discriminant_eq_q_prod]
  show 1 / 1000 ≤ ‖q * ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24‖
  rw [(multipliable_one_sub_pow polynomial_rings_eq_lem_774).tprod_pow, norm_mul, norm_pow]
  have h_le_hyp_12202 : (97 / 98 : ℝ) ^ 24 ≤ ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 24 :=
    pow_le_pow_left₀ (by norm_num) hP 24
  calc (1 : ℝ) / 1000 ≤ 1 / 404 * (97 / 98) ^ 24 := by norm_num
    _ ≤ ‖q‖ * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 24 :=
        mul_le_mul h_norm_le_hyp_68 h_le_hyp_12202 (by positivity) (norm_nonneg _)

private lemma core_arithmetic_le_lem_5816 (n : ℕ) : (ArithmeticFunction.sigma 3 (n + 1) : ℝ) ≤ 16 ^ n := by
  have ha := ArithmeticFunction.sigma_le_pow_succ 3 (n + 1)
  have hb : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hc : (n + 1) ^ 4 ≤ 16 ^ n :=
    calc (n + 1) ^ 4 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_left hb 4
      _ = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact_mod_cast ha.trans hc

private lemma norm_le_lem_432 (τ : ℍ) (hw : ‖cexp (2 * Real.pi * I * τ)‖ ≤ 1 / 300) :
    1 / 10 ≤ ‖ModularForm.E₄ τ‖ := by
  have hE := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) τ
  have hB : bernoulli 4 = -1 / 30 := by decide +kernel
  set w := cexp (2 * Real.pi * I * τ) with h_step_hyp_24272
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hr : 16 * ‖w‖ < 1 := by linarith
  have hsum : ‖∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * w ^ ((n : ℕ) : ℤ)‖ ≤
      ‖w‖ * (1 - 16 * ‖w‖)⁻¹ := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (ArithmeticFunction.sigma 3 n : ℂ) * w ^ (n : ℤ))]
    refine tsum_of_norm_bounded
      ((hasSum_geometric_of_lt_one (by positivity) hr).mul_left ‖w‖) fun n => ?_
    rw [norm_mul, zpow_natCast, norm_pow, Complex.norm_natCast, mul_pow, pow_succ, mul_comm _ ‖w‖,
      ← mul_assoc, mul_comm (ArithmeticFunction.sigma 3 (n + 1) : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_5816 n) (by positivity)) hw0
  have hbound : ‖w‖ * (1 - 16 * ‖w‖)⁻¹ ≤ 1 / 284 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    linarith
  have h_exp_le_hyp_114 : ModularForm.E₄ τ = 1 + 240 *
      ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * w ^ ((n : ℕ) : ℤ) := by
    rw [show ModularForm.E₄ τ = E (by norm_num : 3 ≤ 4) τ from rfl, hE, hB]
    norm_num
  rw [h_exp_le_hyp_114]
  have h1 := norm_sub_norm_le (1 : ℂ) (-(240 *
      ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * w ^ ((n : ℕ) : ℤ)))
  have h_norm_hyp_40 : ‖(240 : ℂ)‖ = 240 := by norm_num
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_one, h_norm_hyp_40] at h1
  linarith

public theorem core_arithmetic_eq_lem_10192 : IsDiscrNormLePred := by
  intro τ hτ
  have hy := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have core_arithmetic_eq_of_has_deriv_lem := τ.im_pos
  have hpi := Real.pi_gt_three
  by_cases core_arithmetic_eq_lem_23628 : 2 * Real.pi * τ.im ≤ 6
  · have h5 : 5 ≤ 2 * Real.pi * τ.im := by nlinarith
    exact (discr_exp_norm_le_lem_12 τ h5 core_arithmetic_eq_lem_23628).trans      (le_max_left _ _)
  · have hw : ‖cexp (2 * Real.pi * I * τ)‖ ≤ 1 / 300 := by
      rw [exp_norm_eq_lem_22]
      calc Real.exp (-2 * Real.pi * τ.im) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp 6)⁻¹ := Real.exp_neg 6
        _ ≤ 1 / 300 := by rw [one_div]; exact inv_anti₀ (by norm_num) exp_le_lem_596.1
    have hE := norm_le_lem_432 τ hw
    have h3 : (1 / 10 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
    refine le_trans ?_ (le_max_right _ _)
    norm_num at h3 ⊢
    exact h3

end Arithmetic2.Variants.MatrixLinearNs12
