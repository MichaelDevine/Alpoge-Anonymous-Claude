module
public import Proofs.Weierstrass.WeierstrassCoprimeComplex
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private lemma aux_lt_lem_935 (m : ℕ) : 0 < aux_sym_9553 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_le_lem_426 {n r : ℕ} (hr : 0 < r) (hn : n ≤ 4 * r) :
    log (n : ℝ) ≤ log 4 + log (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.log_mul (by norm_num) hr'.ne']
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

private lemma log_lem_5 (C : ℕ → ℕ) (n : ℕ) :
    log (auxDef_6633 C n : ℝ) =
      (3 * (C (4 * n + 5) : ℝ) + 14) * log 3 + 2 * log (12 * (n : ℝ) + 18) := by
  unfold auxDef_6633
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma log_le_lem_830 (n : ℕ) :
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

theorem aux_lem_30861 : auxDef_10062 := by
  intro hH C hC n a b c ha hb hab habc
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hη]
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_step_6479 : 0 < η := by rw [hη]; positivity
  have h_step_21851 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨W, hΔ, aux_sym_2099, hN, hc⟩ := hH η h_step_6479 a b c ha hb hab habc
  have hh := hC (4 * n + 5) W hΔ aux_sym_2099
  have h_step_2030 : (2 + η) * (1 / 2 + 1 / (((4 * n + 5 : ℕ) : ℝ) + 1)) = 1 + η := by
    rw [hη]
    push_cast
    field_simp
    ring
  have hε : η / (6 * (2 + η)) = 1 / (12 * (n : ℝ) + 18) := by
    rw [hη]
    field_simp
    ring
  have h_step_21194 : log (η / (6 * (2 + η))) = -log (12 * (n : ℝ) + 18) := by
    rw [hε, one_div, Real.log_inv]
  rw [h_step_21194, hε] at hc
  have h_step_10053 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have h_step_25706 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  obtain ⟨h_step_27671, hP, hL⟩ := log_le_lem_830 n
  have aux_sym_7560 := Real.log_two_lt_d9
  have h_step_24669 := Real.log_two_gt_d9
  have hP0 : 0 ≤ log (1152 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have he0 : 0 ≤ 1 / (12 * (n : ℝ) + 18) := by positivity
  have he1 : 1 / (12 * (n : ℝ) + 18) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set L := log (12 * (n : ℝ) + 18)
  set aux_sym_7328 := 1 / 2 * log (1152 * π) + 1 / (12 * (n : ℝ) + 18) / 2 - 1 / 2 - 1 / 2 * -L
    with h_step_55540
  have h_step_52662 : 0 ≤ aux_sym_7328 := by rw [h_step_55540]; linarith
  have h_step_31045 : (2 + η) * aux_sym_7328 ≤ 3 * aux_sym_7328 := mul_le_mul_of_nonneg_right (by linarith) h_step_52662
  have h_step_31440 : (0 : ℝ) ≤ C (4 * n + 5) := (C (4 * n + 5)).cast_nonneg
  have aux_sym_10051 : (2 + η) * (C (4 * n + 5) : ℝ) ≤ 3 * (C (4 * n + 5) : ℝ) * log 3 := by
    nlinarith
  have h1 : (2 + η) * faltingsHeightIntInternal W ≤
      (1 + η) * log (aux_sym_5228 W : ℝ) + (2 + η) * (C (4 * n + 5) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ 2 + η)
    rw [mul_add, ← mul_assoc, h_step_2030] at this
    exact this
  have h_step_33088 := log_le_lem_426 (aux_lt_lem_935 (a * b * c)) hN
  have h2 : (1 + η) * log (aux_sym_5228 W : ℝ) ≤
      (1 + η) * (log 4 + log (aux_sym_9553 (a * b * c) : ℝ)) :=
    mul_le_mul_of_nonneg_left h_step_33088 (by linarith)
  have h4 : (1 + η) * log (4 : ℝ) ≤ 2 * log 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [h_step_25706]; linarith)
  have h_step_3470 : (0 : ℝ) < aux_sym_9553 (a * b * c) := by exact_mod_cast aux_lt_lem_935 _
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hK : (0 : ℝ) < (auxDef_6633 C n : ℝ) := by
    unfold auxDef_6633
    positivity
  have h_step_7688 : log (c : ℝ) ≤ log (auxDef_6633 C n : ℝ) +
      log (aux_sym_9553 (a * b * c) : ℝ) * (1 + η) := by
    rw [log_lem_5]
    nlinarith
  rw [Real.rpow_def_of_pos h_step_3470]
  calc (c : ℝ) = exp (log c) := (Real.exp_log hcpos).symm
    _ ≤ exp (log (auxDef_6633 C n : ℝ) + log (aux_sym_9553 (a * b * c) : ℝ) * (1 + η)) :=
      Real.exp_le_exp.mpr h_step_7688
    _ = (auxDef_6633 C n : ℝ) * exp (log (aux_sym_9553 (a * b * c) : ℝ) * (1 + η)) := by
      rw [Real.exp_add, Real.exp_log hK]

end AuxNs3019
