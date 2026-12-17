module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.LogSqrtNs5

theorem log_le_lem_699 {d c S z Q : ℝ} (aux_sym_6653 : 0 ≤ d) (hd : d ≤ c) (hc : 100 ≤ c) (h_step_13127 : c ^ 10 ≤ S)
    (h_step_17208 : 0 ≤ Real.log Q) (hQ : Real.log Q ≤ 7 * z) (h_step_3067 : z ≤ Real.sqrt S) :
    d * Real.log Q ≤ S / 2 := by
  have hc0 : 0 ≤ c := by linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) h_step_13127
  have h1 : Real.sqrt ((c ^ 5) ^ 2) ≤ Real.sqrt S :=
    Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h_step_13127)
  rw [Real.sqrt_sq (by positivity)] at h1
  have h4 : (10 : ℝ) ^ 8 ≤ c ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  have h_step_24143 : 14 * c ≤ c ^ 5 := by
    have : c ^ 5 = c * c ^ 4 := by ring
    rw [this]; nlinarith
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have h_step_18726 : 0 ≤ 7 * z := h_step_17208.trans hQ
  calc d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQ h_step_17208 hc0
    _ ≤ c * (7 * Real.sqrt S) := by gcongr
    _ = (14 * c) * Real.sqrt S / 2 := by ring
    _ ≤ c ^ 5 * Real.sqrt S / 2 := by gcongr
    _ ≤ Real.sqrt S * Real.sqrt S / 2 := by gcongr
    _ = S / 2 := by rw [hsq]

theorem aux_sym_33 {S G aux_sym_899 z lam Y Q N d c : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ aux_sym_899)
    (h_step_8232 : Real.log S ≤ aux_sym_899) (h_step_22934 : Real.log G ≤ aux_sym_899) (h_step_22339 : Real.log Y ≤ aux_sym_899) (hY : 1 ≤ Y) (aux_sym_10234 : 1 ≤ z)
    (h_step_3067 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (aux_sym_6910 : S ^ 40 ≤ lam) (aux_sym_6653 : 0 ≤ d)
    (hd : d ≤ c) (hc1 : 1 ≤ c) (aux_sym_10160 : c ≤ aux_sym_899) :
    N * ((S ^ 30 + 4 * c * lam * (40 * Real.sqrt (2 * d * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * d * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * aux_sym_899 ^ 5 := by
  set σ := Real.sqrt (2 * d * Real.log Q + 2) with hσ
  have h_step_28002 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h_step_39690 : 0 ≤ d * Real.log Q := mul_nonneg aux_sym_6653 h_step_28002
  have hσ2 : σ ^ 2 = 2 * d * Real.log Q + 2 := Real.sq_sqrt (by nlinarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_step_41279 : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have h_step_18726 : 0 < z := by linarith
  have h_step_2756 : d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQz h_step_28002 hc0.le
  have h_step_22632 : σ ^ 2 ≤ 16 * c * z := by
    rw [hσ2]
    have : 2 ≤ 2 * c * z := by nlinarith
    nlinarith
  have h_step_11475 : Real.log z ≤ aux_sym_899 / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log h_step_18726 h_step_3067
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have h_step_47768 : Real.log c ≤ aux_sym_899 := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have h_step_36662 : Real.log σ ≤ 2 * aux_sym_899 := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * c * z) := Real.log_le_log (by positivity) h_step_22632
    have h3 : Real.log (16 * c * z) = Real.log 16 + Real.log c + Real.log z := by
      rw [Real.log_mul (by positivity) h_step_18726.ne', Real.log_mul (by norm_num) hc0.ne']
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have h_step_11387 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_step_49057 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_step_41279.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with h_step_53407
  have h_step_37854 : 0 ≤ A := by rw [h_step_53407, hA]; linarith
  have aux_sym_1810 : A ≤ 5 * aux_sym_899 := by rw [h_step_53407, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have h_step_22640 : 0 ≤ ρ := by positivity
  have h_step_29290 : 2 ≤ σ * aux_sym_899 := by
    have := mul_le_mul hσ1 hL2 (by norm_num) h_step_41279.le
    linarith
  have h_step_6880 : ρ ≤ 202 * σ * aux_sym_899 := by
    have : σ * A ≤ σ * (5 * aux_sym_899) := mul_le_mul_of_nonneg_left aux_sym_1810 h_step_41279.le
    rw [hρ]; linarith
  have h_step_18911 : ρ ^ 2 ≤ 652864 * c * z * aux_sym_899 ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * aux_sym_899) ^ 2 := pow_le_pow_left₀ h_step_22640 h_step_6880 2
    have h2 : (202 * σ * aux_sym_899) ^ 2 = 40804 * σ ^ 2 * aux_sym_899 ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * aux_sym_899 ^ 2 ≤ 40804 * (16 * c * z) * aux_sym_899 ^ 2 := by
      have := sq_nonneg aux_sym_899
      gcongr
    linarith
  have h_step_33477 : Real.log (2 * Y ^ 2) ≤ 3 * aux_sym_899 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  have h_step_37932 : 0 ≤ Real.log (2 * Y ^ 2) := Real.log_nonneg (by nlinarith)
  have h_step_41741 : 0 ≤ lam := le_trans (by positivity) aux_sym_6910
  have hcc : c * c ≤ aux_sym_899 ^ 2 := by nlinarith
  have hT : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ 7834368 * (lam * z * aux_sym_899 ^ 5) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * c * z * aux_sym_899 ^ 2) := mul_le_mul_of_nonneg_left h_step_18911 h_step_41741
    have h2 : lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ lam * (652864 * c * z * aux_sym_899 ^ 2) * (3 * aux_sym_899) :=
      mul_le_mul h1 h_step_33477 h_step_37932 (by positivity)
    have h3 : 4 * c * (lam * (652864 * c * z * aux_sym_899 ^ 2) * (3 * aux_sym_899)) =
        7834368 * (c * c) * (lam * z * aux_sym_899 ^ 3) := by ring
    have h4 : 7834368 * (c * c) * (lam * z * aux_sym_899 ^ 3) ≤ 7834368 * aux_sym_899 ^ 2 * (lam * z * aux_sym_899 ^ 3) := by
      have : 0 ≤ lam * z * aux_sym_899 ^ 3 := by positivity
      gcongr
    have h5 : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) = 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) := by ring
    have aux_sym_10106 : 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) ≤
        4 * c * (lam * (652864 * c * z * aux_sym_899 ^ 2) * (3 * aux_sym_899)) := by gcongr
    have h7 : 7834368 * aux_sym_899 ^ 2 * (lam * z * aux_sym_899 ^ 3) = 7834368 * (lam * z * aux_sym_899 ^ 5) := by ring
    linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_52864 : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) aux_sym_6910
  have aux_sym_3885 : 32 ≤ aux_sym_899 ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 5
    norm_num at this; linarith
  have h_step_45742 : 32 ≤ z * aux_sym_899 ^ 5 := by
    have := mul_le_mul aux_sym_10234 aux_sym_3885 (by norm_num) h_step_18726.le
    linarith
  have h_step_21241 : 8 * lam ≤ lam * z * aux_sym_899 ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left h_step_45742 h_step_41741
    have h2 : lam * (z * aux_sym_899 ^ 5) = lam * z * aux_sym_899 ^ 5 := by ring
    linarith
  have h_step_38920 := mul_le_mul_of_nonneg_left hT aux_sym_6804
  have h_step_44574 := mul_le_mul_of_nonneg_left h_step_52864 aux_sym_6804
  have h_step_22137 := mul_le_mul_of_nonneg_left h_step_21241 aux_sym_6804
  have aux_sym_6639 : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + 3 * S ^ 30 := by ring
  have hR : 10 ^ 7 * N * lam * z * aux_sym_899 ^ 5 = 10000000 * (N * (lam * z * aux_sym_899 ^ 5)) := by ring
  have h_step_2433 : N * (7834368 * (lam * z * aux_sym_899 ^ 5)) = 7834368 * (N * (lam * z * aux_sym_899 ^ 5)) := by ring
  have h_step_49090 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [h_step_2433] at h_step_38920
  rw [h_step_49090] at h_step_22137
  have hX : 0 ≤ N * (lam * z * aux_sym_899 ^ 5) := by positivity
  linarith

end aux_sym_9833.Field.AuxNs305.LogSqrtNs5
