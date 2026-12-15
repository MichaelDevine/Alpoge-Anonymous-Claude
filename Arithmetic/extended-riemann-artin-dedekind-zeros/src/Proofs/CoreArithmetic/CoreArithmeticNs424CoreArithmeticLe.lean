module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs750

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs66.CoreArithmeticNs424

theorem core_arithmetic_le_lem_2436 {T β a hi val_fld_6330 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ val_fld_6330) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (val_fld_6330 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (val_fld_6330 + T ^ (-8 : ℤ)) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with h_step_hyp_53260
  have h_step_hyp_61424 : 0 < X := zpow_pos val_fld_2864 _
  have h_le_hyp_1786 : T ^ (-8 : ℤ) = T * X := by
    rw [h_step_hyp_53260, ← zpow_one_add₀ val_fld_2864.ne']; norm_num
  have h_le_hyp_470 : T ^ 9 * X = 1 := by
    rw [h_step_hyp_53260, ← zpow_natCast, ← zpow_add₀ val_fld_2864.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_sum_hyp_338 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt val_fld_2864.le
    nlinarith
  rw [h_le_hyp_1786]
  have h1 : hi * a * val_fld_6330 ≤ a * (β * T ^ 2) * val_fld_6330 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_sum_hyp_338 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have h_le_hyp_11254 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have linear_recurrence_eq_lem_486 : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have linear_recurrence_eq_lem_500 : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [linear_recurrence_eq_lem_500, h_le_hyp_470, mul_one] at linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_320 : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

end ArtinDedekindLSeries.ArtinGaloisNs66.CoreArithmeticNs424
