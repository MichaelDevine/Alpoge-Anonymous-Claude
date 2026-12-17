module
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace Nat

private lemma log_le_lem_744 {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x / c + Real.log c := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / c from _root_.div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

private lemma prime_log_mem_lem_2 {M L : ℕ} (h : M ≤ L) :
    Chebyshev.theta L - Chebyshev.theta M =
      ∑ l ∈ (Finset.Ioc M L).filter Nat.Prime, Real.log l := by
  simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) h]
  ring

theorem prime_log_le_lem_10 {L : ℕ} (hL : 2 ^ 40 ≤ L) :
    (L : ℝ) ^ 2 / (64 * Real.log L) ≤ ∑ l ∈ (Finset.Ioc (L / 8) L).filter Nat.Prime, (l : ℝ) := by
  have hML : L / 8 ≤ L := Nat.div_le_self _ _
  have h_step_22220 : (L / 8) * 8 ≤ L := by omega
  have h_step_43946 : L < (L / 8 + 1) * 8 := by omega
  have hLr : (2 : ℝ) ^ 40 ≤ L := by exact_mod_cast hL
  have h_step_25146 : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hLr
  have h_step_19180 : 0 < Real.log L := Real.log_pos (lt_of_lt_of_le (by norm_num) hLr)
  have h_step_20293 : ((L / 8 : ℕ) : ℝ) * 8 ≤ L := by exact_mod_cast h_step_22220
  have key : (L : ℝ) / 8 * (Chebyshev.theta L - Chebyshev.theta (L / 8 : ℕ)) ≤
      Real.log L * ∑ l ∈ (Finset.Ioc (L / 8) L).filter Nat.Prime, (l : ℝ) := by
    rw [prime_log_mem_lem_2 hML, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hl
    obtain ⟨⟨hlo, hhi⟩, hp⟩ := hl
    have h_step_42574 : L < l * 8 := lt_of_lt_of_le h_step_43946 (by omega)
    have h_step_28183 : (L : ℝ) < l * 8 := by exact_mod_cast h_step_42574
    have h_step_21294 : (0 : ℝ) < l := by exact_mod_cast hp.pos
    have h_step_46413 : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have h_step_39531 : Real.log l ≤ Real.log L := Real.log_le_log h_step_21294 (by exact_mod_cast hhi)
    nlinarith
  have hdiff : (L : ℝ) / 8 ≤ Chebyshev.theta L - Chebyshev.theta (L / 8 : ℕ) := by
    have hlo := Chebyshev.theta_ge L
    have aux_sym_10764 := Chebyshev.theta_le_log4_mul_x (x := ((L / 8 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have h_step_25706 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h_step_798 : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
    have h_step_3956 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h_step_31031 : 1 / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [one_div, Real.log_inv] at h
      linarith
    set s := √(L : ℝ) with hs
    have hss : s ^ 2 = L := Real.sq_sqrt h_step_25146.le
    have h_step_15819 : (2 : ℝ) ^ 20 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
    have h_step_30092 : 0 < s := lt_of_lt_of_le (by norm_num) h_step_15819
    have h_step_52458 : Real.log L = 2 * Real.log s := by
      rw [hs, Real.log_sqrt h_step_25146.le]; ring
    have hs1 := log_le_lem_744 h_step_30092 (show (0 : ℝ) < 1024 by norm_num)
    have aux_sym_9303 := log_le_lem_744 (show (0 : ℝ) < L + 1 by linarith)
      (show (0 : ℝ) < 1024 by norm_num)
    have hsL : 2 * s * Real.log L ≤ 2 * s * (s / 512 + 20 * Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [h_step_52458]; linarith
    have h_step_7051 : (2 : ℝ) ^ 20 * s ≤ s ^ 2 := by nlinarith
    rw [h_step_25706] at aux_sym_10764
    rw [h_step_798] at hs1 aux_sym_9303
    have f1 : 2 * Real.log 2 * ((L / 8 : ℕ) : ℝ) ≤ Real.log 2 * L / 4 := by nlinarith
    have f2 : (L : ℝ) / 2 ≤ L * Real.log 2 := by nlinarith
    have aux_sym_2616 : s * Real.log 2 ≤ s := by nlinarith
    have aux_sym_9157 : 2 * s * (s / 512 + 20 * Real.log 2) = s ^ 2 / 256 + 40 * (s * Real.log 2) := by ring
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Nat
