module

public import Proofs.General.LogLe70
public import Proofs.Metric.DistLogNnreal8

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs4430.LogNs9

open aux_sym_9833

theorem aux_le_lem_4705 {v p T : ℝ} (aux_sym_10642 : 0 < v) (aux_sym_6589 : v ≤ 1 / 10) (h_step_52567 : T * v ^ 2 = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ 101 / 50 * v ^ 20) : aux_sym_2300 p (4 * T) ≤ 4 * v ^ 9 := by
  have h_step_38650 : 0 < v ^ 20 := pow_pos aux_sym_10642 20
  have hv1 : v ≤ 1 := by linarith
  have h_step_41701 : v ^ 20 ≤ v ^ 18 := pow_le_pow_of_le_one aux_sym_10642.le hv1 (by norm_num)
  have h_step_36220 : v ^ 18 ≤ 1 / 100 := by
    have h2 : v ^ 18 ≤ v ^ 2 := pow_le_pow_of_le_one aux_sym_10642.le hv1 (by norm_num)
    nlinarith
  set p₀ : ℝ := 101 / 50 * v ^ 20 with hp₀
  have h_step_10392 : 0 < p₀ := by positivity
  have h_step_50707 : p₀ ≤ 2⁻¹ := by rw [hp₀]; norm_num; nlinarith
  have hmono : Real.binEntropy p ≤ Real.binEntropy p₀ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans h_step_50707⟩ ⟨h_step_10392.le, h_step_50707⟩ hp
  have hb2 : (1 - p₀) * Real.log (1 - p₀)⁻¹ ≤ p₀ := aux_sym_9833.log_le_lem_357 (by linarith)
  have h_step_24100 : Real.binEntropy p₀ = p₀ * Real.log p₀⁻¹ + (1 - p₀) * Real.log (1 - p₀)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def, Real.log_inv]
    ring
  have h_step_9234 : Real.log v⁻¹ ≤ v⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 aux_sym_10642); linarith
  have aux_sym_5417 : Real.log p₀⁻¹ ≤ 20 * v⁻¹ := by
    have h1 : p₀⁻¹ ≤ (v ^ 20)⁻¹ := inv_anti₀ h_step_38650 (by rw [hp₀]; linarith)
    calc Real.log p₀⁻¹ ≤ Real.log (v ^ 20)⁻¹ := Real.log_le_log (inv_pos.2 h_step_10392) h1
      _ = 20 * Real.log v⁻¹ := by rw [← inv_pow, Real.log_pow]; norm_num
      _ ≤ 20 * v⁻¹ := by linarith
  have h_step_51869 : v ^ 20 * v⁻¹ = v ^ 19 := by
    rw [show v ^ 20 = v ^ 19 * v by ring, mul_assoc, mul_inv_cancel₀ aux_sym_10642.ne', mul_one]
  have h_step_9170 : v ^ 19 ≤ v ^ 18 / 10 := by
    rw [show v ^ 19 = v ^ 18 * v by ring]; have := pow_pos aux_sym_10642 18; nlinarith
  have h_step_12338 : p₀ * Real.log p₀⁻¹ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by
    calc p₀ * Real.log p₀⁻¹ ≤ p₀ * (20 * v⁻¹) := mul_le_mul_of_nonneg_left aux_sym_5417 h_step_10392.le
      _ = 101 / 50 * 20 * (v ^ 20 * v⁻¹) := by rw [hp₀]; ring
      _ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by rw [h_step_51869]; linarith
  have aux_sym_4786 : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith [pow_pos aux_sym_10642 2]
  have h_step_37996 : v ^ 20 * T = v ^ 18 := by
    rw [show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_comm (v ^ 2) T, h_step_52567, mul_one]
  have hpT : p * (4 * T) ≤ 101 / 50 * 4 * v ^ 18 := by
    calc p * (4 * T) ≤ p₀ * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 101 / 50 * 4 * (v ^ 20 * T) := by rw [hp₀]; ring
      _ = 101 / 50 * 4 * v ^ 18 := by rw [h_step_37996]
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (4 * v ^ 9) ^ 2 := by
    rw [show (4 * v ^ 9) ^ 2 = 16 * v ^ 18 by ring]
    have h_step_36919 : p₀ ≤ 101 / 50 * v ^ 18 := by rw [hp₀]; linarith
    linarith
  unfold aux_sym_2300
  calc √(Real.binEntropy p + p * (4 * T)) ≤ √((4 * v ^ 9) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 * v ^ 9 := Real.sqrt_sq (by positivity)

theorem aux_le_lem_5410 {T τ₀ τ e' o H : ℝ} (hT : 100 ≤ T) (h_step_36499 : 0 ≤ τ₀) (h_step_13602 : τ₀ ≤ (T ^ 10)⁻¹) (h_step_31128 : 0 ≤ τ)
    (hτ : τ ≤ (T ^ 12)⁻¹) (he'0 : 0 ≤ e') (aux_sym_7719 : e' ≤ ((4 * T) ^ 5)⁻¹) (ho : o ≤ (T ^ 5)⁻¹) (h_step_8519 : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * aux_sym_2300 (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * aux_sym_2300 (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (4 * T)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with h_step_46596
  have h_step_53037 : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have aux_sym_10642 : 0 < v := inv_pos.2 (by linarith)
  have aux_sym_6589 : v ≤ 1 / 10 := by rw [h_step_46596, one_div]; exact inv_anti₀ (by norm_num) h_step_53037
  have aux_sym_3543 : v ^ 2 = T⁻¹ := by rw [h_step_46596, inv_pow, Real.sq_sqrt (by linarith)]
  have h_step_52567 : T * v ^ 2 = 1 := by rw [aux_sym_3543]; exact mul_inv_cancel₀ (by linarith)
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, aux_sym_3543, inv_pow]
  have h_step_54686 : τ₀ ≤ v ^ 20 := h_step_13602.trans_eq (hTi 10)
  have h_step_28715 : τ ≤ v ^ 24 := hτ.trans_eq (hTi 12)
  have h_step_18509 : o ≤ v ^ 10 := ho.trans_eq (hTi 5)
  have h_step_49447 : e' ≤ v ^ 10 / 1000 := by
    have h5 : ((4 * T) ^ 5)⁻¹ = (T ^ 5)⁻¹ / 1024 := by rw [mul_pow, mul_inv]; ring
    have h_step_22884 : 0 ≤ v ^ 10 := by positivity
    rw [h5, hTi 5] at aux_sym_7719
    linarith
  have h4 : v ^ 4 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ aux_sym_10642.le aux_sym_6589 4; norm_num at this ⊢; linarith
  have hp : 2 * τ₀ + 2 * τ ≤ 101 / 50 * v ^ 20 := by
    have h_step_43846 : v ^ 24 = v ^ 20 * v ^ 4 := by ring
    have : v ^ 24 ≤ v ^ 20 / 10000 := by rw [h_step_43846]; have := pow_pos aux_sym_10642 20; nlinarith
    linarith
  have hf := aux_le_lem_4705 aux_sym_10642 aux_sym_6589 h_step_52567 (by positivity) hp
  have aux_sym_706 : 0 ≤ aux_sym_2300 (2 * τ₀ + 2 * τ) (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * aux_sym_2300 (2 * τ₀ + 2 * τ) (4 * T)) with hE
  have h_step_41109 : v ^ 10 ≤ v ^ 9 := pow_le_pow_of_le_one aux_sym_10642.le (by linarith) (by norm_num)
  have h_step_29637 : E ≤ 81 * v ^ 9 := by rw [hE]; linarith
  have h_step_53213 : √H ≤ 3 / 4 * v⁻¹ := by
    have h1 : H ≤ (3 / 4 * v⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, aux_sym_3543, inv_inv]; norm_num; linarith
    calc √H ≤ √((3 / 4 * v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 4 * v⁻¹ := Real.sqrt_sq (by positivity)
  have h_step_8954 : v ^ 9 * v⁻¹ = v ^ 8 := by
    rw [show v ^ 9 = v ^ 8 * v by ring, mul_assoc, mul_inv_cancel₀ aux_sym_10642.ne', mul_one]
  have h_step_15213 : E * √H ≤ 243 / 4 * v ^ 8 := by
    calc E * √H ≤ 81 * v ^ 9 * (3 / 4 * v⁻¹) := mul_le_mul h_step_29637 h_step_53213 (Real.sqrt_nonneg _) (by positivity)
      _ = 243 / 4 * (v ^ 9 * v⁻¹) := by ring
      _ = 243 / 4 * v ^ 8 := by rw [h_step_8954]
  have h_step_2021 : v ^ 2 ≤ 1 / 100 := by nlinarith
  have h_step_40403 : o ≤ v ^ 8 / 100 := by
    have : v ^ 10 = v ^ 8 * v ^ 2 := by ring
    have := pow_pos aux_sym_10642 8
    nlinarith
  have hX : 2 * o + 2 * E * √H ≤ (221 / 20 * v ^ 4) ^ 2 := by
    rw [show (221 / 20 * v ^ 4) ^ 2 = 48841 / 400 * v ^ 8 by ring]
    nlinarith
  have h_step_18188 : √(2 * o + 2 * E * √H) ≤ 221 / 20 * v ^ 4 :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have aux_sym_2708 : (4 * T)⁻¹ = v ^ 2 / 4 := by rw [mul_inv, ← aux_sym_3543]; ring
  rw [aux_sym_2708]
  have h42 : v ^ 4 ≤ v ^ 2 / 100 := by
    have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
    have := pow_pos aux_sym_10642 2
    nlinarith
  have h_step_33792 : v ^ 9 ≤ v ^ 2 / 10 ^ 6 := by
    have h7 : v ^ 7 ≤ (1 / 10) ^ 7 := pow_le_pow_left₀ aux_sym_10642.le aux_sym_6589 7
    have h_step_55089 : v ^ 9 = v ^ 2 * v ^ 7 := by ring
    have := pow_pos aux_sym_10642 2
    rw [h_step_55089]; norm_num at h7 ⊢; nlinarith
  linarith

theorem aux_le_lem_2497 {T τ₀ τ e' o H : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (h_step_36499 : 0 ≤ τ₀)
    (h_step_13602 : τ₀ ≤ (T ^ (8 * c₁ + 10))⁻¹) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ (T ^ (8 * c₁ + 10))⁻¹) (he'0 : 0 ≤ e')
    (aux_sym_7719 : e' ≤ ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹) (ho : o ≤ (T ^ (2 * c₁ + 2))⁻¹) (h_step_8519 : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * aux_sym_2300 (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * aux_sym_2300 (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (T ^ c₁)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with h_step_46596
  have h_step_53037 : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have aux_sym_10642 : 0 < v := inv_pos.2 (by linarith)
  have aux_sym_6589 : v ≤ 1 / 10 := by rw [h_step_46596, one_div]; exact inv_anti₀ (by norm_num) h_step_53037
  have hv1 : v ≤ 1 := by linarith
  have aux_sym_3543 : v ^ 2 = T⁻¹ := by rw [h_step_46596, inv_pow, Real.sq_sqrt (by linarith)]
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, aux_sym_3543, inv_pow]
  set A : ℝ := v ^ (2 * c₁) with hA
  have h_step_37854 : 0 < A := by positivity
  have hA1 : A ≤ 1 := pow_le_one₀ aux_sym_10642.le hv1
  have hj : (T ^ (8 * c₁ + 10))⁻¹ = A ^ 8 * v ^ 20 := by rw [hTi, hA]; ring
  have h_step_18509 : o ≤ A ^ 2 * v ^ 4 := ho.trans_eq (by rw [hTi, hA]; ring)
  have h_step_49447 : e' ≤ A ^ 2 * v ^ 6 := by
    have h1 : ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹ ≤ (T ^ (2 * c₁ + 2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    exact aux_sym_7719.trans (h1.trans_eq (by rw [hTi, hA]; ring))
  set p := 2 * τ₀ + 2 * τ with h_step_12248
  have hp0 : 0 ≤ p := by positivity
  have hp : p ≤ 4 * (A ^ 8 * v ^ 20) := by rw [h_step_12248]; linarith [h_step_13602.trans_eq hj, hτ.trans_eq hj]
  have h_step_28378 : v ^ 8 ≤ 1 / 10 ^ 8 := by
    have := pow_le_pow_left₀ aux_sym_10642.le aux_sym_6589 8; norm_num at this ⊢; linarith
  have h_step_22884 : v ^ 10 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ aux_sym_10642.le aux_sym_6589 10; norm_num at this ⊢; linarith
  have aux_sym_9466 : A ^ 4 ≤ 1 := pow_le_one₀ h_step_37854.le hA1
  have h_step_45589 : A ^ 8 ≤ A ^ 4 := pow_le_pow_of_le_one h_step_37854.le hA1 (by norm_num)
  have hX2 : A ^ 8 * v ^ 20 ≤ A ^ 4 * v ^ 10 / 10 ^ 10 := by
    calc A ^ 8 * v ^ 20 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 10) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 10)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul aux_sym_9466 h_step_22884 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 10 := by ring
  have hX1 : A ^ 8 * v ^ 18 ≤ A ^ 4 * v ^ 10 / 10 ^ 8 := by
    calc A ^ 8 * v ^ 18 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 8) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul aux_sym_9466 h_step_28378 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 8 := by ring
  have hAv : 0 ≤ A ^ 4 * v ^ 10 := by positivity
  have hp1 : p < 1 := by
    have : A ^ 4 * v ^ 10 ≤ 1 / 10 ^ 10 := by
      calc A ^ 4 * v ^ 10 ≤ 1 * (1 / 10 ^ 10) := mul_le_mul aux_sym_9466 h_step_22884 (by positivity) (by norm_num)
        _ = _ := one_mul _
    norm_num at this hX2 ⊢
    linarith
  have aux_sym_2720 : √p ≤ 2 * (A ^ 4 * v ^ 10) := by
    calc √p ≤ √((2 * (A ^ 4 * v ^ 10)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [show (2 * (A ^ 4 * v ^ 10)) ^ 2 = 4 * (A ^ 8 * v ^ 20) by ring]; exact hp)
      _ = 2 * (A ^ 4 * v ^ 10) := Real.sqrt_sq (by positivity)
  have h_step_24100 : Real.binEntropy p ≤ 2 * √p + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h1 := aux_sym_9833.log_le_lem_185 hp0
    have h2 := aux_sym_9833.log_le_lem_357 hp1
    rw [Real.log_inv] at h1 h2
    linarith
  have h_step_37996 : v ^ 20 * T = v ^ 18 := by
    have hT' : T = (v ^ 2)⁻¹ := by rw [aux_sym_3543, inv_inv]
    rw [hT', show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hpT : p * (4 * T) ≤ 16 * (A ^ 8 * v ^ 18) := by
    calc p * (4 * T) ≤ 4 * (A ^ 8 * v ^ 20) * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 16 * (A ^ 8 * (v ^ 20 * T)) := by ring
      _ = 16 * (A ^ 8 * v ^ 18) := by rw [h_step_37996]
  have h_step_26612 : aux_sym_2300 p (4 * T) ≤ 3 * (A ^ 2 * v ^ 5) := by
    unfold aux_sym_2300
    have hs : Real.binEntropy p + p * (4 * T) ≤ (3 * (A ^ 2 * v ^ 5)) ^ 2 := by
      rw [show (3 * (A ^ 2 * v ^ 5)) ^ 2 = 9 * (A ^ 4 * v ^ 10) by ring]
      linarith
    calc √(Real.binEntropy p + p * (4 * T)) ≤ √((3 * (A ^ 2 * v ^ 5)) ^ 2) := Real.sqrt_le_sqrt hs
      _ = 3 * (A ^ 2 * v ^ 5) := Real.sqrt_sq (by positivity)
  have aux_sym_706 : 0 ≤ aux_sym_2300 p (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * aux_sym_2300 p (4 * T)) with hE
  have h_step_4553 : A ^ 2 * v ^ 6 ≤ A ^ 2 * v ^ 5 / 10 := by
    calc A ^ 2 * v ^ 6 = (A ^ 2 * v ^ 5) * v := by ring
      _ ≤ (A ^ 2 * v ^ 5) * (1 / 10) := mul_le_mul_of_nonneg_left aux_sym_6589 (by positivity)
      _ = _ := by ring
  have h_step_29637 : E ≤ 67 * (A ^ 2 * v ^ 5) := by rw [hE]; linarith
  have h_step_53213 : √H ≤ v⁻¹ := by
    have h1 : H ≤ (v⁻¹) ^ 2 := by rw [inv_pow, aux_sym_3543, inv_inv]; linarith
    calc √H ≤ √((v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = v⁻¹ := Real.sqrt_sq (by positivity)
  have h_step_15213 : E * √H ≤ 67 * (A ^ 2 * v ^ 4) := by
    calc E * √H ≤ 67 * (A ^ 2 * v ^ 5) * v⁻¹ := mul_le_mul h_step_29637 h_step_53213 (Real.sqrt_nonneg _) (by positivity)
      _ = 67 * (A ^ 2 * (v ^ 5 * v⁻¹)) := by ring
      _ = 67 * (A ^ 2 * v ^ 4) := by
          rw [show v ^ 5 = v ^ 4 * v by ring, mul_assoc, mul_inv_cancel₀ aux_sym_10642.ne', mul_one]
  have hX : 2 * o + 2 * E * √H ≤ (12 * (A * v ^ 2)) ^ 2 := by
    rw [show (12 * (A * v ^ 2)) ^ 2 = 144 * (A ^ 2 * v ^ 4) by ring]
    have : 0 ≤ A ^ 2 * v ^ 4 := by positivity
    linarith
  have h_step_18188 : √(2 * o + 2 * E * √H) ≤ 12 * (A * v ^ 2) :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have h_step_13241 : (T ^ c₁)⁻¹ = A := by rw [hTi, hA]
  rw [h_step_13241]
  have hA2 : A ^ 2 ≤ A := pow_le_of_le_one h_step_37854.le hA1 (by norm_num)
  have h_step_27962 : v ^ 5 ≤ 1 / 10 ^ 5 := by
    have := pow_le_pow_left₀ aux_sym_10642.le aux_sym_6589 5; norm_num at this ⊢; linarith
  have h_step_2021 : v ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ aux_sym_10642.le aux_sym_6589 2; norm_num at this ⊢; linarith
  have hb1 : A ^ 2 * v ^ 5 ≤ A * (1 / 10 ^ 5) := mul_le_mul hA2 h_step_27962 (by positivity) h_step_37854.le
  have hb2 : A * v ^ 2 ≤ A * (1 / 100) := mul_le_mul_of_nonneg_left h_step_2021 h_step_37854.le
  norm_num at hb1 hb2
  linarith

end aux_sym_10207.AuxNs4430.LogNs9
