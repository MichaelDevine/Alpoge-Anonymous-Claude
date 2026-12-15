module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.ConvexMeasureNs2162

theorem log_le_lem_228 {T Θ : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 6000 ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) ∧ 4 * Θ + 1 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (pow_pos h_le_hyp_6660 _) hT
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos val_fld_2864 _
  have h_sum_hyp_338 : s ^ 2000 = T := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have det_eq_lem_132 : s ^ 2 = T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_step_hyp_55768 : Θ ^ 3 ≤ s := by
    have h1 : (Θ ^ 6000) ^ (1 / 2000 : ℝ) ≤ s := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (Θ ^ 6000) ^ (1 / 2000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le]
      norm_num
    rw [h2] at h1
    exact h1
  have h_le_hyp_2042 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_eq_hyp_6070 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_lt_hyp_2168 : 1000000 ≤ s := by norm_num at h_eq_hyp_6070; linarith
  have h_log_height_hyp_12 : Real.log T ≤ 2000 * s := by
    rw [← h_sum_hyp_338, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs0
    push_cast
    linarith
  have val_fld_1524 : 4 * s ^ 2 ≤ T := by
    rw [← h_sum_hyp_338]
    have h4 : s ≤ s ^ 1998 := le_self_pow₀ (by linarith) (by norm_num)
    calc 4 * s ^ 2 ≤ s ^ 1998 * s ^ 2 := by nlinarith [pow_pos hs0 2]
      _ = s ^ 2000 := by ring
  have hss : 1000000 * s ≤ s ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← det_eq_lem_132]
    nlinarith
  · rw [← det_eq_lem_132]
    nlinarith
  · rw [← det_eq_lem_132]
    linarith

theorem nat_deg_sum_iff_lem {T Θ b : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 6000 ≤ T) (hb : b ≤ 3 * Θ) (q : ℕ) (polynomial_rings_eq_lem_1442 : 0 < q)
    (hq : Real.log q ≤ Θ) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ b ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) ∧
      Real.log Q ≤ T / 4 := by
  obtain ⟨_, h2, h3⟩ := log_le_lem_228 hΘ hT
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have val_fld_5822 : 1 ≤ T := le_trans (one_le_pow₀ (by linarith)) hT
  have val_fld_2864 : 0 < T := by linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ val_fld_5822
  have h_step_hyp_43328 : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set L := Real.log ((q : ℝ) * T ^ 10) + max b 0 with hL
  have h_log_le_hyp_998 : 0 ≤ Real.log ((q : ℝ) * T ^ 10) := Real.log_nonneg h_step_hyp_43328
  have hmax : 0 ≤ max b 0 := le_max_right _ _
  have h_le_hyp_4022 : 0 ≤ L := by linarith
  have h_exp_hyp_44 : (q : ℝ) * T ^ 10 ≤ Real.exp L := by
    rw [hL, Real.exp_add, Real.exp_log (by linarith)]
    have : 1 ≤ Real.exp (max b 0) := Real.one_le_exp hmax
    nlinarith
  have h_exp_le_hyp_80 : 1 ≤ Real.exp L := Real.one_le_exp h_le_hyp_4022
  have hQ : Real.exp L ≤ (⌈Real.exp L⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_hyp_56302 : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos L).le
  have h_ne_zero_hyp_604 : (0 : ℝ) < ⌈Real.exp L⌉₊ := lt_of_lt_of_le (Real.exp_pos L) hQ
  have h_log_abs_hyp_6 : L ≤ Real.log ⌈Real.exp L⌉₊ := by
    have := Real.log_le_log (Real.exp_pos L) hQ
    rwa [Real.log_exp] at this
  have h_log_le_hyp_1198 : Real.log ⌈Real.exp L⌉₊ ≤ L + 1 := by
    have h1 : (⌈Real.exp L⌉₊ : ℝ) ≤ 2 * Real.exp L := by linarith
    have h2' := Real.log_le_log h_ne_zero_hyp_604 h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp] at h2'
    have h_le_hyp_2360 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hLU : L ≤ 4 * Θ + 10 * Real.log T := by
    have e : Real.log ((q : ℝ) * T ^ 10) = Real.log q + 10 * Real.log T := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
      push_cast
      ring
    have prop_fld_212 : max b 0 ≤ 3 * Θ := max_le hb (by linarith)
    rw [hL, e]
    linarith
  refine ⟨⌈Real.exp L⌉₊, by exact_mod_cast h_ne_zero_hyp_604, h_exp_hyp_44.trans hQ, ?_, ?_, ?_⟩
  · linarith [le_max_left b 0]
  · linarith
  · linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.ConvexMeasureNs2162
