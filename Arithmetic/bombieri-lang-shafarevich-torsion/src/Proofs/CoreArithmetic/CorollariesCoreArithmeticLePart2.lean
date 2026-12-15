module
public import Proofs.AbelianHeights.CorollariesAbelianHeights428
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma core_arithmetic_le_lem_4814 (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma core_arithmetic_le_lem_3422 {n r : ℕ} (hr : 0 < r) (hn : n ≤ 4 * r) :
    log (n : ℝ) ≤ log 4 + log (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.log_mul (by norm_num) hr'.ne']
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

private lemma core_arithmetic_eq_lem_2622 (C : ℕ → ℕ) (n : ℕ) :
    log (abelianHeightsDef_428 C n : ℝ) =
      (3 * (C (4 * n + 5) : ℝ) + 14) * log 3 + 2 * log (12 * (n : ℝ) + 18) := by
  unfold abelianHeightsDef_428
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma core_arithmetic_le_lem_6378 (n : ℕ) :
    1 < log 3 ∧ log (1152 * π) ≤ 9 * log 2 + 2 * log 3 ∧
      log 2 + 2 * log 3 ≤ log (12 * (n : ℝ) + 18) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  · have h : log (1152 * π) ≤ log ((2 : ℝ) ^ 9 * 3 ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four])
    have e : log ((2 : ℝ) ^ 9 * 3 ^ 2) = 9 * log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rwa [e] at h
  · have h : log ((2 : ℝ) * 3 ^ 2) ≤ log (12 * (n : ℝ) + 18) :=
      Real.log_le_log (by positivity) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
    have e : log ((2 : ℝ) * 3 ^ 2) = log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rwa [e] at h

theorem core_arithmetic_exists_lem_1290 : IsAbelianHeightsEqPred832 := by
  intro hH C hC n a b c ha hb hab habc
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hη]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_lt_hyp_260 : 0 < η := by rw [hη]; positivity
  have h_le_hyp_6070 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨W, hΔ, artin_galois_exists_of_submodule_matrix_lem, hN, hc⟩ := hH η h_lt_hyp_260 a b c ha hb hab habc
  have hh := hC (4 * n + 5) W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_eq_hyp_322 : (2 + η) * (1 / 2 + 1 / (((4 * n + 5 : ℕ) : ℝ) + 1)) = 1 + η := by
    rw [hη]
    push_cast
    field_simp
    ring
  have hε : η / (6 * (2 + η)) = 1 / (12 * (n : ℝ) + 18) := by
    rw [hη]
    field_simp
    ring
  have h_step_hyp_23916 : log (η / (6 * (2 + η))) = -log (12 * (n : ℝ) + 18) := by
    rw [hε, one_div, Real.log_inv]
  rw [h_step_hyp_23916, hε] at hc
  have h_step_hyp_11456 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have h_log_le_hyp_508 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  obtain ⟨h_log_le_hyp_540, hP, hL⟩ := core_arithmetic_le_lem_6378 n
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_lt_d9
  have h_log_eq_hyp_10 := Real.log_two_gt_d9
  have hP0 : 0 ≤ log (1152 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have he0 : 0 ≤ 1 / (12 * (n : ℝ) + 18) := by positivity
  have he1 : 1 / (12 * (n : ℝ) + 18) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set L := log (12 * (n : ℝ) + 18)
  set CoreArithmeticNs2718 := 1 / 2 * log (1152 * π) + 1 / (12 * (n : ℝ) + 18) / 2 - 1 / 2 - 1 / 2 * -L
    with h_step_hyp_62742
  have h_le_hyp_14556 : 0 ≤ CoreArithmeticNs2718 := by rw [h_step_hyp_62742]; linarith
  have h_le_hyp_8674 : (2 + η) * CoreArithmeticNs2718 ≤ 3 * CoreArithmeticNs2718 := mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_14556
  have h_le_hyp_8794 : (0 : ℝ) ≤ C (4 * n + 5) := (C (4 * n + 5)).cast_nonneg
  have prop_fld_2190 : (2 + η) * (C (4 * n + 5) : ℝ) ≤ 3 * (C (4 * n + 5) : ℝ) * log 3 := by
    nlinarith
  have h1 : (2 + η) * faltingsHeightInt W ≤
      (1 + η) * log (abelianHeightsDef_422 W : ℝ) + (2 + η) * (C (4 * n + 5) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ 2 + η)
    rw [mul_add, ← mul_assoc, h_eq_hyp_322] at this
    exact this
  have h_log_le_hyp_632 := core_arithmetic_le_lem_3422 (core_arithmetic_le_lem_4814 (a * b * c)) hN
  have h2 : (1 + η) * log (abelianHeightsDef_422 W : ℝ) ≤
      (1 + η) * (log 4 + log (naturalRadical (a * b * c) : ℝ)) :=
    mul_le_mul_of_nonneg_left h_log_le_hyp_632 (by linarith)
  have h4 : (1 + η) * log (4 : ℝ) ≤ 2 * log 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [h_log_le_hyp_508]; linarith)
  have h_integral_hyp_2 : (0 : ℝ) < naturalRadical (a * b * c) := by exact_mod_cast core_arithmetic_le_lem_4814 _
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hK : (0 : ℝ) < (abelianHeightsDef_428 C n : ℝ) := by
    unfold abelianHeightsDef_428
    positivity
  have h_eq_hyp_1326 : log (c : ℝ) ≤ log (abelianHeightsDef_428 C n : ℝ) +
      log (naturalRadical (a * b * c) : ℝ) * (1 + η) := by
    rw [core_arithmetic_eq_lem_2622]
    nlinarith
  rw [Real.rpow_def_of_pos h_integral_hyp_2]
  calc (c : ℝ) = exp (log c) := (Real.exp_log hcpos).symm
    _ ≤ exp (log (abelianHeightsDef_428 C n : ℝ) + log (naturalRadical (a * b * c) : ℝ) * (1 + η)) :=
      Real.exp_le_exp.mpr h_eq_hyp_1326
    _ = (abelianHeightsDef_428 C n : ℝ) * exp (log (naturalRadical (a * b * c) : ℝ) * (1 + η)) := by
      rw [Real.exp_add, Real.exp_log hK]

end Corollaries
